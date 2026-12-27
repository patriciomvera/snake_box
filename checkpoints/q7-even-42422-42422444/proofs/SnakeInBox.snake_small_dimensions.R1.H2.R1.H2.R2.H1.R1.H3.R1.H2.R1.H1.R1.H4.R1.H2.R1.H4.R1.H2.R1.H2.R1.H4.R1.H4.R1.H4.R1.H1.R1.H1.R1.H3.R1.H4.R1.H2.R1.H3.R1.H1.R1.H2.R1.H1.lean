import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s28828 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264979098121896673304) (lf 155653) (lf 155653)) (node (lf 10994520702001000833058) (lf 1103489670241091596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14564270277) (lf 909828290939273254) (lf 14564270277) (lf 14564270277)) (lf 62129856929871)) (node (node (lf 1302673) (lf 119858847760436) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 134701583253536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1712209) (lf 16577781943)) (node (node (lf 48930482233353) (lf 131953878499386) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107974297) (lf 1130534359763107882) (lf 101717107974297) (lf 101717107974297)) (lf 1117015867454570648) (lf 3178773)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (node (lf 864796144299327646) (lf 7969786148149640167432) (lf 864796144299327646) (lf 864796144299327646)) (lf 15772442787) (lf 3457353))) (node (node (node (lf 1409359877) (lf 1245208) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578930204834) (lf 1130500273425743892) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027399305) (lf 936853188446388286) (lf 14027399305) (lf 14027399305)) (lf 1076488969238724782)) (node (node (lf 5436088337) (lf 102266795671606) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 134706147213344) (lf 12953460881) (lf 12953460881)) (lf 15101206673) (lf 2056381)) (node (node (lf 10671579283) (lf 126456722931776) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184537) (lf 138001461477438) (lf 136902151184537) (lf 136902151184537)) (lf 1126021967331803290) (lf 3178785)) (node (node (lf 15369347237) (lf 1103458883646619656) (lf 15369347237) (lf 15369347237)) (node (lf 869299194305118384) (lf 7453151215494289850380) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577847527) (lf 3211615))) (node (node (node (lf 11074183301) (lf 102266124582956) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 138000520839190) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129207314768067) (lf 8781623061066245931070) (lf 129207314768067) (lf 129207314768067)) (lf 974947)) (node (node (lf 14161191059) (lf 1490998) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1130525563267301412) (lf 12550824083) (lf 12550824083)) (lf 14698569875) (lf 3187075)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 1130522266477199422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1008928926708973726) (lf 3309867)) (node (node (lf 12282290339) (lf 1130500272620437512) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 12348293142) (lf 14161633475) (lf 14161633475)) (lf 16175112393) (lf 3375473))) (node (node (node (lf 147335631970308) (lf 9150611975841031946284) (lf 147335631970308) (lf 147335631970308)) (node (lf 7449600047) (lf 1130493676758532122) (lf 7449600047) (lf 7449600047)) (lf 5436465227) (lf 1859795)) (node (node (lf 47832447000599) (lf 119859250413626) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 1130522264866586662) (lf 34638307581975) (lf 34638307581975)) (lf 48934106505241) (lf 3227913)) (node (node (lf 53330676293657) (lf 131956697071716) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356211759) (lf 1130525566220091472) (lf 35738356211759) (lf 35738356211759)) (lf 1153045214564909264) (lf 3522871)) (node (node (lf 12416589989) (lf 1103463281961631756) (lf 12416589989) (lf 12416589989)) (node (lf 15503909065) (lf 101166210138144) (lf 15503909065) (lf 15503909065)) (lf 9224444023324234498250) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (node (lf 96218878664867) (lf 1103512759985618956) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712329) (lf 1071957877524906022) (lf 1712329) (lf 1712329)) (lf 110620845065368920025317422)) (node (node (lf 1695903) (lf 128654940913716) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 16443179040) (lf 11879702701) (lf 11879702701)) (lf 12396644407632502259728) (lf 206716307161176)) (node (node (lf 101165338624136) (lf 119859653066816) (lf 101165338624136) (lf 101165338624136)) (node (lf 136902151184567) (lf 1130507971886301232) (lf 136902151184567) (lf 136902151184567)) (lf 1794139) (lf 3162391)) (node (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1071957875511640072) (lf 1581121) (lf 1581121)) (lf 195719848542276) (lf 3342667))) (node (node (node (lf 2483134469) (lf 123155503644696) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1130514567077117972) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979607107) (lf 936856486981271620) (lf 58829979607107) (lf 58829979607107)) (lf 202317723713584)) (node (node (lf 14026940557) (lf 105565330604086) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 1130496975964553252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 132505178546321) (lf 2007277)) (node (node (lf 14698111123) (lf 117661166649416) (lf 14698111123) (lf 14698111123)) (node (lf 34638576050203) (lf 134704134553680) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034775) (lf 3326241)) (node (node (lf 125906229502117) (lf 134699301388296) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 8781316788803793485836) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1892519) (lf 3391845))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 138001460477974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 13624713357) (lf 2023669)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 1103478676869480486) (lf 169328347856916) (lf 169328347856916)) (lf 12618104419557713788950) (lf 3252619)) (node (node (lf 6375612447) (lf 1753174) (lf 6375612447) (lf 6375612447)) (node (lf 12685107373) (lf 1103500669115629636) (lf 12685107373) (lf 12685107373)) (lf 1843297) (lf 3522861)) (node (node (lf 127005875298467) (lf 1130507969201946632) (lf 127005875298467) (lf 127005875298467)) (node (lf 1459221259480481796) (lf 972874282441244694) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2040049) (lf 3539313))) (node (node (node (lf 1187981) (lf 128654404042796) (lf 1187981) (lf 1187981)) (node (lf 16040468655) (lf 1130500273828397082) (lf 16040468655) (lf 16040468655)) (lf 7449731147) (lf 2040053)) (node (node (lf 10256777044239291973655) (lf 128655343566906) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 101717107957927) (lf 1130534359494672422) (lf 101717107957927) (lf 101717107957927)) (lf 66526963769369) (lf 3178765)) (node (node (lf 87046201075363972919787536) (lf 131956831289446) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96111964126363120197550110) (lf 1130534362850115672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 140752589619408) (lf 3473723)) (node (node (lf 1515685) (lf 1130488178260787212) (lf 1515685) (lf 1515685)) (node (lf 126457663258818) (lf 118759604551712) (lf 126457663258818) (lf 126457663258818)) (lf 16175177963) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 134700106776596) (lf 129204227498147) (lf 129204227498147)) (node (lf 1646729) (lf 1071957877793341482) (lf 1646729) (lf 1646729)) (lf 132507192090799)) (node (node (lf 1140957193) (lf 8634058110177997701172) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 138001863180320) (lf 16174686383) (lf 16174686383)) (lf 14027448521) (lf 16712130777)) (node (node (lf 118759605084296) (lf 128655746220096) (lf 118759605084296) (lf 118759605084296)) (node (lf 12953526453) (lf 1130517867491098672) (lf 12953526453) (lf 12953526453)) (lf 6107586587) (lf 3293463)) (node (node (lf 10773348923200854310916) (lf 128658162139236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047604256) (lf 666609712812425228) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15369543845) (lf 3260753))) (node (node (node (lf 4630814725) (lf 128653061865496) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458380) (lf 16441933846) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12175328519692063694914) (lf 999913478834339920) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16175194321)) (node (node (lf 936845489248239752) (lf 117659958689846) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282405043) (lf 138001058660388) (lf 12282405043) (lf 12282405043)) (lf 6107619411) (lf 17249018097)) (node (node (lf 10403094669) (lf 131954818023496) (lf 10403094669) (lf 10403094669)) (node (lf 1414162721943142426) (lf 134705074077790) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123710025195735) (lf 3211559)) (node (node (lf 1368103) (lf 137997836353544) (lf 1368103) (lf 1368103)) (node (lf 5570601027) (lf 7969849200743446724620) (lf 5570601027) (lf 5570601027)) (lf 16577781927) (lf 3457383))) (node (node (node (lf 1188989885655097348) (lf 125355869110316) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3288719399) (lf 138002668584982) (lf 3288719399) (lf 3288719399)) (lf 15906513037) (lf 2007219)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 1103486373450989606) (lf 99517816152213) (lf 99517816152213)) (lf 14967038163) (lf 3318163)) (node (node (lf 4228112407) (lf 1785946) (lf 4228112407) (lf 4228112407)) (node (lf 1581245) (lf 1130517869235929162) (lf 1581245) (lf 1581245)) (lf 53332689952801) (lf 3260721)) (node (node (lf 11208532105) (lf 1103496267042521096) (lf 11208532105) (lf 11208532105)) (node (lf 13490495621) (lf 118759604551702) (lf 13490495621) (lf 13490495621)) (lf 1925227) (lf 3252619))) (node (node (node (lf 11610988677) (lf 8633895980591412068404) (lf 11610988677) (lf 11610988677)) (node (lf 12819226791) (lf 1130517866014703642) (lf 12819226791) (lf 12819226791)) (lf 14966989007) (lf 8121147479)) (node (node (lf 13745439023113) (lf 8412697184591615311930) (lf 13745439023113) (lf 13745439023113)) (node (lf 855785096552530086) (lf 1130507971483648042) (lf 855785096552530086) (lf 855785096552530086)) (lf 136904298930391) (lf 3293453)) (node (node (lf 2885984291) (lf 136355146301546) (lf 2885984291) (lf 2885984291)) (node (lf 106115691405487) (lf 828743704423596040) (lf 106115691405487) (lf 106115691405487)) (lf 7181492323) (lf 3375425)) (node (node (lf 1450121) (lf 1130493675819008012) (lf 1450121) (lf 1450121)) (node (lf 1646665) (lf 936849888569327652) (lf 1646665) (lf 1646665)) (lf 16175177957) (lf 98966247473176)))) (node (node (node (node (lf 1597603) (lf 126454038577176) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 1103473178103300116) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502109321) (lf 1071957878195994672) (lf 119310502109321) (lf 119310502109321)) (lf 1080995317913796782)) (node (node (lf 2214731785) (lf 126455917625396) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 138002668584992) (lf 16174686381) (lf 16174686381)) (lf 15101206729) (lf 2056411)) (node (node (lf 1270046982769172498) (lf 8634058116775067467840) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 16711622837) (lf 1130525564072607792) (lf 16711622837) (lf 16711622837)) (lf 122610245001371) (lf 3244315)) (node (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744825) (lf 6493920523659648335884) (lf 141300197744825) (lf 141300197744825)) (lf 1612353545167495266) (lf 3277139))) (node (node (node (lf 13221568645) (lf 100067101294636) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 134701314785302) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 7969876249829001691198) (lf 14698504387) (lf 14698504387)) (lf 16175177937)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 1130514568150859812) (lf 12550856883) (lf 12550856883)) (lf 14698602707) (lf 17248952513)) (node (node (lf 12617728148) (lf 119860189937736) (lf 12617728148) (lf 12617728148)) (node (lf 105015911211163) (lf 1130511271360757822) (lf 105015911211163) (lf 105015911211163)) (lf 122610245099727) (lf 3162411)) (node (node (lf 1324114369164140578) (lf 1130494775062216712) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15235326147) (lf 972858889278324756) (lf 15235326147) (lf 15235326147)) (lf 1974503) (lf 3457387))) (node (node (node (lf 13490135177) (lf 136350985551916) (lf 13490135177) (lf 13490135177)) (node (lf 4228243499) (lf 138003608223766) (lf 4228243499) (lf 4228243499)) (lf 129756332376204) (lf 2023603)) (node (node (lf 99516071190661) (lf 8633941019886220738618) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 1130514568285077542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332287348809) (lf 3547567)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 1130525565817438282) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3424565)) (node (node (lf 1450151) (lf 1103503963624030216) (lf 1450151) (lf 1450151)) (node (lf 14430052547) (lf 828753601236353050) (lf 14430052547) (lf 14430052547)) (lf 1630361895557480490) (lf 3449251))) (node (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 134701180551200) (lf 1450033) (lf 1450033)) (lf 16040714443) (lf 7986667575)) (node (node (lf 48929945346057) (lf 125356808634426) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974287311014) (lf 1103500667370799146) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 123709622395033) (lf 3244303)) (node (node (lf 11208532131) (lf 2031736) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 972852292208476168) (lf 105015911309487) (lf 105015911309487)) (lf 15772475619) (lf 3522881)) (node (node (lf 32438747504683) (lf 1103478675124649996) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852041) (lf 828755801064947750) (lf 48933703852041) (lf 48933703852041)) (lf 15906676909) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 286725) (lf 102264782405656) (lf 286725) (lf 286725)) (node (lf 10994736874783114616866) (lf 1130517865075179532) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1646789) (lf 936849888703545382) (lf 1646789) (lf 1646789)) (lf 62129856929839)) (node (node (lf 1433745) (lf 123157382692916) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 138000118136864) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 62127843434569) (lf 16577650871)) (node (node (lf 119307280490633) (lf 136351925076026) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297269) (lf 134702523875376) (lf 136901614297269) (lf 136901614297269)) (lf 1117012018962432152) (lf 3195157)) (node (node (lf 12013887651) (lf 8855491117547673960538) (lf 12013887651) (lf 12013887651)) (node (lf 864796144299262110) (lf 855785093397463048) (lf 864796144299262110) (lf 864796144299262110)) (lf 8634112179769926238370) (lf 3162443))) (node (node (node (lf 2483101701) (lf 8265105198911463276568) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 134702523645972) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14564270217) (lf 972881985465417790) (lf 14564270217) (lf 14564270217)) (lf 1974385)) (node (node (lf 5436219409) (lf 8043618185729653817398) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 138004682096672) (lf 16174817457) (lf 16174817457)) (lf 16174948497) (lf 2105589)) (node (node (lf 12550660251) (lf 128655746220096) (lf 12550660251) (lf 12550660251)) (node (lf 16711622809) (lf 134703329247300) (lf 16711622809) (lf 16711622809)) (lf 1126020317460381850) (lf 3211553)) (node (node (lf 12148056197) (lf 1130480481410842632) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 7674512144379207122956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1958119) (lf 3277151))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 16443179030) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053962173398212802) (lf 8191291228506517274698) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 974899)) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 1103512761596231716) (lf 1482805) (lf 1482805)) (lf 981902380672499858) (lf 3195139)) (node (node (lf 2214846491) (lf 128657222615126) (lf 2214846491) (lf 2214846491)) (node (lf 9224218816401005428890) (lf 1130525565012131902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1008928926708908190) (lf 3326251)) (node (node (lf 15503515811) (lf 134702523547656) (lf 15503515811) (lf 15503515811)) (node (lf 15235375299) (lf 118753161642006) (lf 15235375299) (lf 15235375299)) (lf 1974501) (lf 3408241))) (node (node (node (lf 1206988890464952324) (lf 125355869110316) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11879702699) (lf 1103473178505953306) (lf 11879702699) (lf 11879702699)) (lf 6376005711) (lf 1859763)) (node (node (lf 10256632915856673923090) (lf 123157785346106) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11437512784544503578662) (lf 1103503965637296166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526426882073) (lf 3260681)) (node (node (lf 10625612834976808763408) (lf 136354743648356) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356211743) (lf 1130534362313244752) (lf 35738356211743) (lf 35738356211743)) (lf 123709958062288) (lf 3359035)) (node (node (lf 11879620745) (lf 1130484879725854732) (lf 11879620745) (lf 11879620745)) (node (lf 15503909059) (lf 936839987327189024) (lf 15503909059) (lf 15503909059)) (lf 9224444023324234498218) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 109961363914776) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 1130534357749841932) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399305) (lf 7969849215037097885734) (lf 14027399305) (lf 14027399305)) (lf 13503521126143666798638)) (node (node (lf 1695919) (lf 131953475846196) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 16845832224) (lf 106114751783085) (lf 106114751783085)) (lf 12396716465226540187664) (lf 25233924214)) (node (node (lf 118757524668552) (lf 123158187999296) (lf 118757524668552) (lf 118757524668552)) (node (lf 12416639129) (lf 1103489672657010736) (lf 12416639129) (lf 12416639129)) (lf 6376087627) (lf 3211543)) (node (node (lf 55528894275619) (lf 126458870415456) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356162593) (lf 7969849198544423469064) (lf 35738356162593) (lf 35738356162593)) (lf 195719848542244) (lf 3178833))) (node (node (node (lf 4630618117) (lf 9150611964845915668504) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1130525562193559572) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486237360290619458) (lf 972885284000301124) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 202317723467824)) (node (node (lf 11879456905) (lf 8633941017687197483062) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1103478676735262756) (lf 3691421747) (lf 3691421747)) (lf 132506252353681) (lf 2007229)) (node (node (lf 14698373275) (lf 123158724870216) (lf 14698373275) (lf 14698373275)) (node (lf 32439015923739) (lf 138002669437008) (lf 32439015923739) (lf 32439015923739)) (lf 105784551419033653416149022) (lf 3227941)) (node (node (lf 125905692565637) (lf 137997836271624) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620096901296) (lf 828753600296828940) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16040911075) (lf 3457381))) (node (node (node (lf 1188963496839159812) (lf 117659287601196) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 8707709976289488437388) (lf 134703328296982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15906463885) (lf 2056437)) (node (node (lf 10182836929063844724740) (lf 126456051843126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1387137825643986964) (lf 1130500274633703462) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14564384979) (lf 3260675)) (node (node (lf 2080595991) (lf 125358956118106) (lf 2080595991) (lf 2080595991)) (node (lf 1548475) (lf 1103503967650562116) (lf 1548475) (lf 1548475)) (lf 6510338081) (lf 3178801)) (node (node (lf 1035927981531652258) (lf 1103489669972656136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495683) (lf 104465953177622) (lf 13490495683) (lf 13490495683)) (lf 1974473) (lf 3359091))) (node (node (node (lf 11611021453) (lf 131952938975276) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 138001058578458) (lf 11745452199) (lf 11745452199)) (lf 7449862223) (lf 2007269)) (node (node (lf 10256777044239291965458) (lf 131953878499386) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015777091751) (lf 1130500274902138922) (lf 105015777091751) (lf 105015777091751)) (lf 66526426767385) (lf 3195149)) (node (node (lf 10625756967207516176400) (lf 136354877866086) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 11732417495893935505438) (lf 1103512765488545886) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1859683) (lf 3244351)) (node (node (lf 1351817) (lf 134699569905676) (lf 1351817) (lf 1351817)) (node (lf 126458200129730) (lf 130854232637472) (lf 126458200129730) (lf 126458200129730)) (lf 15906726117) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 119856968712216) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 137998641659924) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399365) (lf 7969849217236121141290) (lf 14027399365) (lf 14027399365)) (lf 131407411994831)) (node (node (lf 2214731789) (lf 119858847760436) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 134703730999328) (lf 132504104607919) (lf 132504104607919)) (lf 15101206735) (lf 16711884985)) (node (node (lf 972878684850651272) (lf 131954281152576) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703129) (lf 1103500667773452336) (lf 106115288703129) (lf 106115288703129)) (lf 6107521051) (lf 3326231)) (node (node (lf 11611185315) (lf 9150666049822886068324) (lf 11611185315) (lf 11611185315)) (node (lf 175926222913568) (lf 6051198665889813790732) (lf 175926222913568) (lf 175926222913568)) (lf 9003074083391570215076) (lf 3293521))) (node (node (node (lf 9463472261) (lf 136349643374616) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 16844587030) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198019) (lf 1071971072872398928) (lf 13893198019) (lf 13893198019)) (lf 16175194289)) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 1103486373316771876) (lf 12550840499) (lf 12550840499)) (lf 5839151171) (lf 17249018081)) (node (node (lf 12684845205) (lf 136352864600136) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559979) (lf 138003608961118) (lf 105016045559979) (lf 105016045559979)) (lf 123710025195727) (lf 3227943)) (node (node (lf 56628540203047) (lf 1103472077786349576) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 101165002047508) (lf 1614019) (lf 1614019)) (lf 15504023753) (lf 3359083))) (node (node (node (lf 1188989885655154697) (lf 126455380754476) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 4228259887) (lf 134704670638102) (lf 4228259887) (lf 4228259887)) (lf 15906414733) (lf 2056439)) (node (node (lf 12147925139) (lf 136351656640566) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 1130507971215212582) (lf 101716973625493) (lf 101716973625493)) (lf 16577716439) (lf 3350935)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 1103500669518282826) (lf 12685058221) (lf 12685058221)) (lf 6510288977) (lf 3309873)) (node (node (lf 1368229) (lf 1130517864806744072) (lf 1368229) (lf 1368229)) (node (lf 15369543813) (lf 122058139484182) (lf 15369543813) (lf 15369543813)) (lf 61030076604459) (lf 3375481))) (node (node (node (lf 1417357) (lf 100067638165556) (lf 1417357) (lf 1417357)) (node (lf 16040452263) (lf 1130522264061280282) (lf 16040452263) (lf 16040452263)) (lf 16040730831) (lf 8121147447)) (node (node (lf 48929945346069) (lf 8634058113476532584506) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 1130511270018580522) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709622509721) (lf 3326221)) (node (node (lf 2886000675) (lf 1917034) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405471) (lf 7969660047360073564168) (lf 106115691405471) (lf 106115691405471)) (lf 15772459235) (lf 3408193)) (node (node (lf 1515657) (lf 1103473177566429196) (lf 1515657) (lf 1515657)) (node (lf 48933703852101) (lf 972878685588357156) (lf 48933703852101) (lf 48933703852101)) (lf 1974509) (lf 7084369463003828371480)))) (node (node (node (node (lf 106663500726404) (lf 128653061865496) (lf 106663500726404) (lf 106663500726404)) (node (lf 837765199746654370) (lf 1130494775867523092) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13490495625) (lf 7969849220534656024624) (lf 13490495625) (lf 13490495625)) (lf 8855513644349823500462)) (node (node (lf 3288473609) (lf 128654940913716) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 138003205521440) (lf 106114751766673) (lf 106114751766673)) (lf 16174948553) (lf 2056379)) (node (node (lf 1270064574955216914) (lf 119859653066816) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 136901614280857) (lf 1103512762401538096) (lf 136901614280857) (lf 136901614280857)) (lf 120410684874907) (lf 3277083)) (node (node (lf 125906229436579) (lf 131957099724906) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744817) (lf 828743704692031500) (lf 141300197744817) (lf 141300197744817)) (lf 13208400242012121219110) (lf 3359063))) (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059301) (lf 137999849668630) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772246211) (lf 7969903271426765963326) (lf 15772246211) (lf 15772246211)) (lf 17248952529)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1103496268921569316) (lf 12282388643) (lf 12282388643)) (lf 14430134467) (lf 17248821441)) (node (node (lf 12617728140) (lf 126457259802696) (lf 12617728140) (lf 12617728140)) (node (lf 102816351084699) (lf 1130514569895690302) (lf 102816351084699) (lf 102816351084699)) (lf 122610245099679) (lf 3195179)) (node (node (lf 1324114369164197927) (lf 1103475376321282056) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1663171) (lf 828753600833699860) (lf 1663171) (lf 1663171)) (lf 2040039) (lf 3539307))) (node (node (node (lf 900803498022609028) (lf 1409068) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449468971) (lf 134706147213334) (lf 7449468971) (lf 7449468971)) (lf 129755929673868) (lf 2056419)) (node (node (lf 12147925125) (lf 105565599039546) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 1103496269055787046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 66526963769431) (lf 3383707)) (node (node (lf 14966841503) (lf 136354475212896) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 1103512764146368586) (lf 35738356244535) (lf 35738356244535)) (lf 123710025179345) (lf 3473717)) (node (node (lf 12416508041) (lf 1130525561388253192) (lf 12416508041) (lf 12416508041)) (node (lf 15503794371) (lf 855785094605422618) (lf 15503794371) (lf 15503794371)) (lf 131407411962059) (lf 3473785))) (node (node (node (lf 647199) (lf 109963242962996) (lf 647199) (lf 647199)) (node (lf 35737416622125) (lf 137999715434528) (lf 35737416622125) (lf 35737416622125)) (lf 1827023) (lf 16712130775)) (node (node (lf 18143619751945) (lf 126456320278586) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161190) (lf 1130522265135022122) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 136904298930329) (lf 3260687)) (node (node (lf 11476967587) (lf 126458199326806) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309471) (lf 101164196823048) (lf 105015911309471) (lf 105015911309471)) (lf 15504007363) (lf 3547567)) (node (node (lf 58827026571307) (lf 1130500272888872972) (lf 58827026571307) (lf 58827026571307)) (node (lf 1477229061658452036) (lf 828759099599880230) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 1941677) (lf 100065759117336))))) (node (node (node (node (node (lf 548869) (lf 105563317338136) (lf 548869) (lf 548869)) (node (lf 10994736881380318609451) (lf 1103500665357533196) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13490495625) (lf 972878685722574886) (lf 13490495625) (lf 13490495625)) (lf 62129856897103)) (node (node (lf 1695889) (lf 125356405981236) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 134701985955872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 62128917192783) (lf 1117028512710705334)) (node (node (lf 119309428007061) (lf 109964048269376) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526455) (lf 138001058758704) (lf 12953526455) (lf 12953526455)) (lf 9150593986187843141784) (lf 3227925)) (node (node (lf 15235113123) (lf 128657491050586) (lf 15235113123) (lf 15235113123)) (node (lf 864796144030826654) (lf 936849886690279432) (lf 864796144030826654) (lf 864796144030826654)) (lf 1876069) (lf 3195211))) (node (node (node (lf 4630585349) (lf 8634058094784834912280) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1103486372243030036) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 999903583229689918) (lf 1663051) (lf 1663051)) (lf 62129856716849)) (node (node (lf 9731940489) (lf 8633913996089433210934) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 1103473179177041956) (lf 16174686353) (lf 16174686353)) (lf 132506252353737) (lf 2105581)) (node (node (lf 14698143899) (lf 131954281152576) (lf 14698143899) (lf 14698143899)) (node (lf 9150449853405433594008) (lf 134703731900490) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 794715) (lf 3244321)) (node (node (lf 15369412773) (lf 1103463281693196296) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151800) (lf 7969660049559096819724) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911015) (lf 3318163))) (node (node (node (lf 13221798021) (lf 8043645201829859950636) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 16845832214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14027415749) (lf 811059)) (node (node (lf 14161240211) (lf 119858981978166) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 1130534359360454692) (lf 29140480991253) (lf 29140480991253)) (lf 1761367) (lf 3219847)) (node (node (lf 2214846487) (lf 131955757547606) (lf 2214846487) (lf 2214846487)) (node (lf 12953559227) (lf 1130534361105285182) (lf 12953559227) (lf 12953559227)) (lf 1008928926440472734) (lf 3391789)) (node (node (lf 12282355879) (lf 138001058430984) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 122052099178518) (lf 1613893) (lf 1613893)) (lf 2040037) (lf 3457393))) (node (node (node (lf 147337511043085) (lf 126455380754476) (lf 147337511043085) (lf 147337511043085)) (node (lf 11879702695) (lf 1130494776270176282) (lf 11879702695) (lf 11879702695)) (lf 7449747535) (lf 1728691)) (node (node (lf 10256777031044749778962) (lf 125356808634426) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11437512784544503578646) (lf 1130525563401519142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 66526963769417) (lf 3293449)) (node (node (lf 10625756950164884619280) (lf 1867876) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 34638576148527) (lf 1103503968992739416) (lf 34638576148527) (lf 34638576148527)) (lf 140752589668568) (lf 3391803)) (node (node (lf 1450149) (lf 134699569823756) (lf 1450149) (lf 1450149)) (node (lf 15503909071) (lf 972874282441244704) (lf 15503909071) (lf 15503909071)) (lf 9224444023324234301610) (lf 3383707)))) (node (node (node (node (lf 1161964990027153412) (lf 7896107267041817853976) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129204361732267) (lf 134700106694676) (lf 129204361732267) (lf 129204361732267)) (node (lf 1777865) (lf 936849888971980842) (lf 1777865) (lf 1777865)) (lf 13503521126143398363182)) (node (node (lf 113261375897744) (lf 136351522422836) (lf 113261375897744) (lf 113261375897744)) (node (lf 132503030849709) (lf 138001460477984) (lf 132503030849709) (lf 132503030849709)) (lf 12396716473473078771728) (lf 206716307161176)) (node (node (lf 118759605084308) (lf 125357211287616) (lf 118759605084308) (lf 118759605084308)) (node (lf 16711622839) (lf 1130514568956166192) (lf 16711622839) (lf 16711622839)) (lf 6376087579) (lf 3227927)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028272) (lf 666609712141336588) (lf 175926223028272) (lf 175926223028272)) (lf 1603336999258325028) (lf 3211601))) (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1130534358286712852) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486246156383641666) (lf 936859785516154954) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 16175194349)) (node (node (lf 14026940553) (lf 105565330604086) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 1130500274499485732) (lf 3959857203) (lf 3959857203)) (lf 8855446076609906933904) (lf 1941693)) (node (node (lf 120409073901723) (lf 125357748158536) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 134704671424600) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 12913153249393756454942) (lf 3260709)) (node (node (lf 125906229436549) (lf 1130488177992351752) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 936849886958714892) (lf 1597507) (lf 1597507)) (lf 15504007335) (lf 3539301))) (node (node (node (lf 9740205143287027277828) (lf 119858310889516) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433647) (lf 138002265882646) (lf 1433647) (lf 1433647)) (lf 15906513093) (lf 2007267)) (node (node (lf 1243006692703223812) (lf 128655075131446) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 169328347742228) (lf 134702523793446) (lf 169328347742228) (lf 169328347742228)) (lf 14967054551) (lf 3285391)) (node (node (lf 4228112411) (lf 128657491050586) (lf 4228112411) (lf 4228112411)) (node (lf 12953559221) (lf 1103512763743715396) (lf 12953559221) (lf 12953559221)) (lf 53332690018385) (lf 3211569)) (node (node (lf 11879637157) (lf 1103492968507588616) (lf 11879637157) (lf 11879637157)) (node (lf 15369543875) (lf 111063023042582) (lf 15369543875) (lf 15369543875)) (lf 2040009) (lf 3391859))) (node (node (node (lf 11610988677) (lf 136350985551916) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 1130507970409906202) (lf 12819226795) (lf 12819226795)) (lf 14027448523) (lf 2007221)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 134702523826218) (lf 135802102669479) (lf 135802102669479)) (lf 12691792317210438467608) (lf 3244301)) (node (node (lf 1335331) (lf 1884262) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 1130534363252768862) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6913040483) (lf 3309887)) (node (node (lf 12416589961) (lf 137998104789004) (lf 12416589961) (lf 12416589961)) (node (lf 126458200178888) (lf 828753601907441700) (lf 126458200178888) (lf 126458200178888)) (lf 1941739) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 1103472078591655956) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455598217) (lf 936849889374634032) (lf 114912455598217) (lf 114912455598217)) (lf 131407411994799)) (node (node (lf 3288473613) (lf 123157382692916) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 138002265882656) (lf 12953460909) (lf 12953460909)) (lf 16174948559) (lf 9445854497302812229816)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 1130522265537675312) (lf 136902151184565) (lf 136902151184565)) (lf 52232909840411) (lf 3162395)) (node (node (lf 12148056227) (lf 131956697071716) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421873) (lf 6124985642184786214924) (lf 106115691421873) (lf 106115691421873)) (lf 1892455) (lf 3342673))) (node (node (node (lf 10000343173) (lf 98967589650476) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510409228) (lf 134701180551190) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698537163) (lf 999917876880851032) (lf 14698537163) (lf 14698537163)) (lf 141303419363537)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 1130507971080994852) (lf 12148170915) (lf 12148170915)) (lf 5839151123) (lf 17249018049)) (node (node (lf 12684845197) (lf 1638472) (lf 12684845197) (lf 12684845197)) (node (lf 105015911276715) (lf 134706147819630) (lf 105015911276715) (lf 105015911276715)) (lf 123710025162959) (lf 3260711)) (node (node (lf 1324087980348203042) (lf 1130493675550572552) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 13624713411) (lf 972858889278242836) (lf 13624713411) (lf 13624713411)) (lf 1892581) (lf 3391851))) (node (node (node (lf 10268778629) (lf 128654404042796) (lf 10268778629) (lf 10268778629)) (node (lf 7449485359) (lf 138003205521430) (lf 7449485359) (lf 7449485359)) (lf 129756332376260) (lf 2023651)) (node (node (lf 10268876933) (lf 105565599039546) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424759972) (lf 1103489671985922086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108007568621101266) (lf 3449251)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (node (lf 1548469) (lf 1130522267282505802) (lf 1548469) (lf 1548469)) (lf 6510288929) (lf 3375413)) (node (node (lf 12416589991) (lf 1103500665089097736) (lf 12416589991) (lf 12416589991)) (node (lf 1026930679425286276) (lf 130854232637462) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1630363545429098570) (lf 3408249))) (node (node (node (lf 253969) (lf 102266661453876) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 1130525562596212762) (lf 16040583343) (lf 16040583343)) (lf 1695947) (lf 7986798679)) (node (node (lf 18143619768329) (lf 119859250413626) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974287311026) (lf 1130514568553513002) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 136903762043033) (lf 3162383)) (node (node (lf 3422871587) (lf 136355548954736) (lf 3422871587) (lf 3422871587)) (node (lf 106115691372719) (lf 792708304429301768) (lf 106115691372719) (lf 106115691372719)) (lf 15369789635) (lf 3440961)) (node (node (lf 828759099600830600) (lf 1130494775330652172) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 1071957877390688292) (lf 44535120437257) (lf 44535120437257)) (lf 16175177901) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438178) (lf 1130496974890811412) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14564335817) (lf 8781623053369664536624) (lf 14564335817) (lf 14564335817)) (lf 1080995317913600174)) (node (node (lf 5435957257) (lf 131953475846196) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 134705073340448) (lf 132504104607917) (lf 132504104607917)) (lf 14027399313) (lf 2105595)) (node (node (lf 1270064576834289691) (lf 9150611986836148224064) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12953526425) (lf 1130534360165761072) (lf 12953526425) (lf 12953526425)) (lf 1126021967331868874) (lf 3293467)) (node (node (lf 12148121765) (lf 136355146301546) (lf 12148121765) (lf 12148121765)) (node (lf 106115557171377) (lf 7010429357724455305228) (lf 106115557171377) (lf 106115557171377)) (lf 16040911075) (lf 3277145))) (node (node (node (lf 11074117765) (lf 7084387488397454164012) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 138000118136854) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772377291) (lf 7969930293024530235454) (lf 15772377291) (lf 15772377291)) (lf 16174948529)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1103500666968145956) (lf 12282388627) (lf 12282388627)) (lf 14430134419) (lf 1157561459784024256)) (node (node (lf 103364428988556) (lf 123159664394326) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227824150620029098) (lf 1130517868430622782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1008928926708973774) (lf 3244331)) (node (node (lf 10847144912193109418018) (lf 1130496974085505032) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1728707) (lf 855785094202769428) (lf 1728707) (lf 1728707)) (lf 1892553) (lf 3285391))) (node (node (node (lf 1155085) (lf 8634058105779951190060) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 138004682096662) (lf 4228243495) (lf 4228243495)) (lf 129756332327052) (lf 2056403)) (node (node (lf 810731505810817156) (lf 109963645616186) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 1130517866820010022) (lf 1499191) (lf 1499191)) (lf 53332287348761) (lf 3178761)) (node (node (lf 122058542669978) (lf 1835104) (lf 122058542669978) (lf 122058542669978)) (node (lf 35738356244527) (lf 1130534361910591562) (lf 35738356244527) (lf 35738356244527)) (lf 141302345490641) (lf 3522869)) (node (node (lf 1515687) (lf 1103512759717183496) (lf 1515687) (lf 1515687)) (node (lf 14430101705) (lf 936849887898239002) (lf 14430101705) (lf 14430101705)) (lf 131407411962027) (lf 3539321))) (node (node (node (lf 647215) (lf 109963242962996) (lf 647215) (lf 647215)) (node (lf 62126769446959) (lf 134701314785312) (lf 62126769446959) (lf 62126769446959)) (lf 1958095) (lf 16712130743)) (node (node (lf 48930482233365) (lf 8855491099955487916090) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288719541) (lf 1103503965905731626) (lf 106115288719541) (lf 106115288719541)) (lf 1117015867454570696) (lf 3293455)) (node (node (lf 12013838499) (lf 131955757547606) (lf 12013838499) (lf 12013838499)) (node (lf 7084410014100092207262) (lf 972852292208558088) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15504007331) (lf 3195205)) (node (node (lf 58827831877675) (lf 134702523580428) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101460473106039078920) (lf 855785095410728998) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1957999) (lf 7379535382582227583000))))) (node (node (node (node (node (lf 286739) (lf 8043645190834743672856) (lf 286739) (lf 286739)) (node (lf 10994736881380318601250) (lf 1103503963892465676) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14564335817) (lf 999900283486847014) (lf 14564335817) (lf 14564335817)) (lf 61030076833871)) (node (node (lf 1433759) (lf 126455917625396) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 138000520839200) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 62128917192777) (lf 2039929)) (node (node (lf 119309428007049) (lf 117660629778496) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 1103486374122078256) (lf 106115288719513) (lf 106115288719513)) (lf 1117015867454455960) (lf 3277077)) (node (node (lf 8338730055520019054755) (lf 131956025983066) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 860289795624386718) (lf 972878683709308936) (lf 860289795624386718) (lf 860289795624386718)) (lf 55531981545509) (lf 3244363))) (node (node (node (lf 1409392645) (lf 8634085116382599184408) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1130507970007253012) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 1071961177267748926) (lf 58829979639883) (lf 58829979639883)) (lf 202317723713616)) (node (node (lf 11879456909) (lf 102266795671606) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 1130494776941264932) (lf 132504104607889) (lf 132504104607889)) (lf 123709085524113) (lf 2105533)) (node (node (lf 12550627475) (lf 136352327729216) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 138002266783818) (lf 1531963) (lf 1531963)) (lf 1826911) (lf 3277089)) (node (node (lf 15369281669) (lf 1130484879457419272) (lf 15369281669) (lf 15369281669)) (node (lf 1153027620231151792) (lf 8191020978444014092300) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2023655) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 105564659515436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 134702925594646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027415693) (lf 1666396739890462770)) (node (node (lf 945853788618653843) (lf 8855464076158700388406) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 169328347856932) (lf 1130496976098770982) (lf 169328347856932) (lf 169328347856932)) (lf 52232775720983) (lf 3227907)) (node (node (lf 4228128799) (lf 136353804124246) (lf 4228128799) (lf 4228128799)) (node (lf 12685107381) (lf 1103496271069052996) (lf 12685107381) (lf 12685107381)) (lf 1004422578034032798) (lf 3440941)) (node (node (lf 15503646887) (lf 1103486371437723656) (lf 15503646887) (lf 15503646887)) (node (lf 1459205866317692932) (lf 101166210138134) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1876169) (lf 3482023))) (node (node (node (lf 11611021453) (lf 9150638997438796218412) (lf 11611021453) (lf 11611021453)) (node (lf 12819243183) (lf 1130496975293464602) (lf 12819243183) (lf 12819243183)) (lf 6375989323) (lf 9224480056518695862450)) (node (node (lf 10256777044238889312274) (lf 126456320278586) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11437512780695877238806) (lf 1103512761730449446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 53332287234073) (lf 3326217)) (node (node (lf 10625756967207516225552) (lf 128658296356966) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 34638576148511) (lf 1103512765085892696) (lf 34638576148511) (lf 34638576148511)) (lf 140752589668560) (lf 3440955)) (node (node (lf 12416491657) (lf 137998104707084) (lf 12416491657) (lf 12416491657)) (node (lf 117661570236610) (lf 114361557975072) (lf 117661570236610) (lf 117661570236610)) (lf 9224435015574619766954) (lf 6862963498122637312024)))) (node (node (node (node (lf 1204357) (lf 8265042148516679974936) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 137998641578004) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270217) (lf 972878685991010346) (lf 14564270217) (lf 14564270217)) (lf 132507192090831)) (node (node (lf 1187857) (lf 1474612) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 134703328296992) (lf 12953460911) (lf 12953460911)) (lf 101553901350691461298454544) (lf 25233924184)) (node (node (lf 972878684850651272) (lf 126456722931776) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 136901614297241) (lf 1103496269726875696) (lf 136901614297241) (lf 136901614297241)) (lf 6107586635) (lf 3277079)) (node (node (lf 10773132750418740527108) (lf 136354475212896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926223028256) (lf 5682263784414951669772) (lf 175926223028256) (lf 175926223028256)) (lf 195719848296484) (lf 3244369))) (node (node (node (lf 4630683653) (lf 8634112137980363456536) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458404) (lf 137999044263958) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1486246157188972619) (lf 972891881070067792) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 17248952559)) (node (node (lf 14027202705) (lf 109963377180726) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 134702523777060) (lf 3959873587) (lf 3959873587)) (lf 1728595) (lf 1153058959936815292)) (node (node (lf 981886983952621714) (lf 128656283091016) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414164371814629402) (lf 138003206307928) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 12913148743045081579550) (lf 3162407)) (node (node (lf 8412526040113556504708) (lf 134699301470216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 972878683977744396) (lf 5033730115) (lf 5033730115)) (lf 16040911015) (lf 3359079))) (node (node (node (lf 1188989885118226436) (lf 123156845821996) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3288719403) (lf 134704133701654) (lf 3288719403) (lf 3288719403)) (lf 14027366541) (lf 2007251)) (node (node (lf 10268876947) (lf 9150666024534118629430) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740181) (lf 138001058676774) (lf 101716973740181) (lf 101716973740181)) (lf 16577667287) (lf 3293443)) (node (node (lf 6375596059) (lf 131956025983066) (lf 6375596059) (lf 6375596059)) (node (lf 12953559213) (lf 1130534361507938372) (lf 12953559213) (lf 12953559213)) (lf 53332690018337) (lf 3244337)) (node (node (lf 12416508069) (lf 1130514566271811592) (lf 12416508069) (lf 12416508069)) (node (lf 15369576645) (lf 114361557975062) (lf 15369576645) (lf 15369576645)) (lf 1117024664420122824) (lf 3424627))) (node (node (node (lf 1155205) (lf 100067638165556) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 1130514567479771162) (lf 16040452267) (lf 16040452267)) (lf 1712335) (lf 8121147495)) (node (node (lf 18143619768341) (lf 1523770) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 138001058709546) (lf 105015642841255) (lf 105015642841255)) (lf 123709622509769) (lf 3260685)) (node (node (lf 2617548835) (lf 131957099724906) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405495) (lf 5460866824533992112136) (lf 106115691405495) (lf 106115691405495)) (lf 7181475939) (lf 3350935)) (node (node (lf 1515697) (lf 1103472078054785036) (lf 1515697) (lf 1515697)) (node (lf 126458200178882) (lf 7969786163542802956324) (lf 126458200178882) (lf 126458200178882)) (lf 15906726061) (lf 8633886957998994522136)))) (node (node (node (node (lf 1597587) (lf 125354526933016) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 1130493676355878932) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564270277) (lf 972878686393663536) (lf 14564270277) (lf 14564270277)) (lf 1080995317913796814)) (node (node (lf 5435957261) (lf 125356405981236) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 134704133701664) (lf 11879686289) (lf 11879686289)) (lf 123709085573321) (lf 2056427)) (node (node (lf 50031738740763) (lf 1572928) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 1103503966308384816) (lf 12416622745) (lf 12416622745)) (lf 12765570287405265141786) (lf 3195163)) (node (node (lf 15369281699) (lf 131956831289446) (lf 15369281699) (lf 15369281699)) (node (lf 106115691389105) (lf 6272559594774731063308) (lf 106115691389105) (lf 106115691389105)) (lf 65428391780391) (lf 3195219))) (node (node (node (lf 11074084997) (lf 98967589650476) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 137999715434518) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 1071975470918910040) (lf 15772278987) (lf 15772278987)) (lf 132507191877809)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 1103489671851704356) (lf 12148170899) (lf 12148170899)) (lf 12470404365078690807826) (lf 17248952545)) (node (node (lf 12684796045) (lf 8265105225299742343240) (lf 12684796045) (lf 12684796045)) (node (lf 105015911276699) (lf 138004682702958) (lf 105015911276699) (lf 105015911276699)) (lf 123710025162911) (lf 3309863)) (node (node (lf 1324114368627269666) (lf 1103473177297993736) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14161584323) (lf 101165002129428) (lf 14161584323) (lf 14161584323)) (lf 16712081639) (lf 3441003))) (node (node (node (lf 10268844169) (lf 131952938975276) (lf 10268844169) (lf 10268844169)) (node (lf 3154468903) (lf 134705073340438) (lf 3154468903) (lf 3154468903)) (lf 114362766885004) (lf 2023635)) (node (node (lf 12147957909) (lf 8043645209526441345082) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 1103492970520854566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1777753) (lf 3482023)) (node (node (lf 12819095707) (lf 128657893703776) (lf 12819095707) (lf 12819095707)) (node (lf 1548461) (lf 1103503968053215306) (lf 1548461) (lf 1548461)) (lf 6510223393) (lf 3391797)) (node (node (lf 11879637129) (lf 1130522262853320712) (lf 11879637129) (lf 11879637129)) (node (lf 13893181635) (lf 999883785980084250) (lf 13893181635) (lf 13893181635)) (lf 1630363545429098538) (lf 3424633))) (node (node (node (lf 385041) (lf 105565196386356) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 1130534358689366042) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966972619) (lf 7986798647)) (node (node (lf 48930482233367) (lf 8412724206189379584058) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986675685277862) (lf 1130517867088445482) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 136904298930377) (lf 3211535)) (node (node (lf 6644097059) (lf 1966192) (lf 6644097059) (lf 6644097059)) (node (lf 106115691372703) (lf 101164196741128) (lf 106115691372703) (lf 106115691372703)) (lf 15369789603) (lf 3473729)) (node (node (lf 1400875) (lf 1130496974353940492) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 7969849213937586257956) (lf 48933166948361) (lf 48933166948361)) (lf 1941733) (lf 8855256894083166552088)))) (node (node (node (node (lf 872488965) (lf 136349643374616) (lf 872488965) (lf 872488965)) (node (lf 1053944579064430763) (lf 1103478675661520916) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 119311039013001) (lf 909831590682116158) (lf 119311039013001) (lf 119311039013001)) (lf 1080995317645164718)) (node (node (lf 3288604689) (lf 7084387493895012302902) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 138003608223776) (lf 132503030833297) (lf 132503030833297)) (lf 16175079633) (lf 2056429)) (node (node (lf 10404369013426501148690) (lf 125357211287616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711688377) (lf 134702926594110) (lf 16711688377) (lf 16711688377)) (lf 1126021967331868826) (lf 3326235)) (node (node (lf 11611185285) (lf 136355548954736) (lf 11611185285) (lf 11611185285)) (node (lf 141300197695665) (lf 7231790286609372577804) (lf 141300197695665) (lf 141300197695665)) (lf 1892579) (lf 3359067))) (node (node (node (lf 13221601413) (lf 102266124582956) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 134701985955862) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 8191327250706466537534) (lf 129207314800843) (lf 129207314800843)) (lf 9445818464107209818288)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 1103503965503078436) (lf 12550824099) (lf 12550824099)) (lf 14698569923) (lf 3162371)) (node (node (lf 12617678988) (lf 125358687682646) (lf 12617678988) (lf 12617678988)) (node (lf 9224227824150620029082) (lf 1103500668712976446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8265145767599913156766) (lf 3260715)) (node (node (lf 11745419427) (lf 1103478674856214536) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 936849887495585812) (lf 1859779) (lf 1859779)) (lf 16712081637) (lf 3309935))) (node (node (node (lf 1206988890464952324) (lf 119858310889516) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 7449468967) (lf 137999044313114) (lf 7449468967) (lf 7449468967)) (lf 1695823) (lf 2056371)) (node (node (lf 30238650343447) (lf 117660227125306) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 1103500667102363686) (lf 30239992635415) (lf 30239992635415)) (lf 66526426882121) (lf 3211529)) (node (node (lf 53330676293663) (lf 128658162139236) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244511) (lf 1103500669920936016) (lf 35738356244511) (lf 35738356244511)) (lf 141302345441489) (lf 3359031)) (node (node (lf 1368201) (lf 1130534357481406472) (lf 1368201) (lf 1368201)) (node (lf 15503843529) (lf 972867685371379744) (lf 15503843529) (lf 15503843529)) (lf 131407411765419) (lf 3187075))) (node (node (node (lf 1216014783430770704) (lf 117659824472116) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 62126769446957) (lf 137999849668640) (lf 62126769446957) (lf 62126769446957)) (lf 16040845519) (lf 16577781975)) (node (node (lf 48929945329673) (lf 128655343566906) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 1130525563669954602) (lf 12416639157) (lf 12416639157)) (lf 1008925627905540248) (lf 3326223)) (node (node (lf 15235063971) (lf 136353804124246) (lf 15235063971) (lf 15235063971)) (node (lf 864796144299327662) (lf 828753600028393480) (lf 864796144299327662) (lf 864796144299327662)) (lf 15772442819) (lf 3227973)) (node (node (lf 58827831894059) (lf 1130507969470382092) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027399365) (lf 882806693175001126) (lf 14027399365) (lf 14027399365)) (lf 62129856929895) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p28828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c4da4cd1847e09c45058ce104b6056c0a08cd1150e290458c846b1a0e27040ed8b049a0f008c04c80f519f3012c65bc07f196e1b72668c23f04e2282c670817102ae056c0a086a10d3e090c11381dd19f2027c0518cd11532111c54a4cf984b633e43a586c10dea3416599846b00fd33e612d82830c4a2cac6688447164d33860ee8aee8e371ef438d4cd184b61a6434b84690ba62174101873b0d8a1bdc03f809f14be145454f4ccd84b62c3455c8a9516b2089c04f846b1975282e34d869719a108fe350869f0d361a5c670823f141609c4666824319a306041114ccd94162cdc65fc69b072e0bac1bf4a0b997e08fc5628ae902de282c67c8ce10d36333458e826704722c0412b8d0519a20e1c16e81b50e661f4437c808d08be01fa668cce1141608e458082570d36056c5b68cb100fe1be4364873319820b746684d05999a2c74551869b0132277c6828cd199a20dfa682c65f0ca607b417b4ccd847e2b14574816f19c20894350869f04f2090c6668381013e2a8a666c26d19f2117c658808d02b62db21c0c2510d3601fc65d86f907121b241bf873305ba06d211fca0b19c2089434d823d047e2c0458e824f199a05040ad8b6d154632c404f807f0df21b24399838115d232ec671ccc107120b741bf4381999a05045058ce1047a2c0411f8b1d049e056c5b68cb11546027c03f86f50d821d2c11282810d360e241c0837e99ab33543974cdf8296038a666caa3199a34144ef4ccd9416338411e8b01199a09c45748173047e2c74127869b19be0dfc1c48ce299bf282c670823f163a08f45808173049e0b7466f8a5c9a0b079c59b4d018fbe1cba666ca0b19c208fc65ec6a10d3a1a6c1c38ccd0705282e5058ce119fe2a8c04986a10d3e340458082491a0a056c0ab8b6d14ba29dc65e80f51a0d32f66588cbd19d601fc12b81cd15d134166708cff04ce1a6c6824d0783c6277a682ccd10705340e3f087169a03282c6708cff1546024c65e8267044a1a6c34c8697046e088c5628015003200a46728a7700be1ba436087151a020e0c044815b08862db452e8b5d0176145408d4d0199c2334467fc6a10d3e1a6c34b8247049609b467d4cf999c21a8434f869b0d2e02040418383053633e41238cfd849633ee0bd822299f301ac6704cf78fc21bda670cce1166d33d6390816499d702ec6754cf38e5e1f7c3904cf18d360e0c046838908be058c03f8cef996e1c82670cccb16021a6c5518ce1163a0e5c1bf82dd05d62974574817304ae07840f681b5158a277c3978023013203d4673c6c10dba012a670cccb1602216c1138ac519c22a8c0f389df013e32f41278ce702b6055c5b68a5d14ee32c407a8ced817601fc675c6f50dee1be436086c50d921c8438b870d19d3059408d852901c9339e127869b070e0e0c175838914ba2ba407a81730d9933960ab87ae99c3216c6658b010d360934138826715d22c740b98227158a33841bf83891546338c0f389de99c71b3407a8a5c8d9b027c65e81630e421c9439386c10d921b3437a872f0dc21d4403f81b700a6012c1438595090600945b18c65169d33866658b0110b6099c58e8227158a09c45748173049a0b7452e81e713be2a8c66fc1b50e5e1b0436e809b197a337c07a80010095337e07a80e319bb06d466dc70f0f7a1cd266cc0e30096335e3848cd58fbe1b72669c7230fc21c0a668c397166d333e350869d070e333618283aa99971a6c34b8cc299931c440b981b5198f1b4439b47b58fc61ed2662c73700fe1b4437e4cc384da087a660c173036932fe5518cbd828a297265dc281197301fc3a58cb78fbe1bd265ac6990d2e028c140874b0d821bd403f8461195d32ce0f283aa99631a6434b8467195f320c5ae47c581060e1a36bc6d70f8932b61d583829957069464047af8d361a6409746db8fa61b6c3d7859887030bac59b437f8702021c1bf47618d361a5c13a862101120e0a36cc6d90ec1325e64b876299530d446484ca780d21172652c3c508b9324e649876299470b24650c7d5193f1f8c3ab46d58fae1b543ba838c993b0d543574c9b8cfa19a435a83090d291dc636d877086370d2c06b831a99331b6c3b8838e8ebf1f943af431b8cd20acc18d82d6992f1f943aa4c9585560b223e7c7cf0c8d1e7e3f2879e99271f943e9479b8fca1e6a3acc69b067e0d0415f821c854f1f643ac4293854e0a4c046462d8c5a1aba648c0690275323e32d864d18b13236136821a991709ac10e4c898bda10f422a4c87867e31f40bd8c8584da087211dc17b0476086a641c4750776110a640c66d06220d3416a4c7f8e5e1f7c3a543438d360d241a14c7d8d360d0a63dc3e90cfe0f9a63cc7bd0e1d31de1f4859f0b4e199a0bfc34705660b520bec17d02fe199a63ac47507cd31ce23f808c98e303042614c6f8caa198426a4c6d88c21232635c471095923fe34b869b11fd31a63ef878a8abb15743574c67939e14544ed4c6588de0ffc2a0c3b307d114f62a080890a79318e056841500b531860d6819b0035317e2fd865d0c9e31761ab86ae98b719743278c5986a21aba62bc18104353156345858b18a71f543d4c7e30f51129e0e382f6818b03040628138892f125c253808c98a3256426d8944989f19cc3464c4d8c02180c03f4c4b84fe18aa624c2af06b60cb2623c18104d6072a622c27f045d) (q (ReplayFast.packedGroup 6 0xab416340cb9b0621c43b187e50eaa089416e82af0fde36246c28af103f2032a6c6cb21039e075455a82271611032e16e8d89044a36145788a491642032c113822b161227fc0f689c91b1a05040ac8b43151a341c6c8c4671b1f34fc59d4d8d814e292434c86970d3604bc00b8a8d028a341c22f808d088609a46c5cb3b08d22d126c2c6970d363612065cb21044a1a5c34d8ab5058e079c0f089c91612032c4ff822915e205ec11040cb813635f45248131144e02d40788d3d0e06032a6c4c69b1af6361e0ab83868fdf0abc16e8d8310e21d8c3f28755044a1a5c34d8a6d19960dfc5338a2f14be29ac2cb8311072e35fc53489ad044e03d416387ee9b0b088410f8015010e1eba438c8711b070d6434b8d8506b6248c6c386a10d3a360a6c3c6a10d3a0e926c2c3591b01360e0f783a69b03197c3298697119a0bd40ee82fa90e31a84325865f0ca61a5c19782af055a233444d82ff05ae0b544388d6b9ace0bd2438c65f0ca629b443882f71ad607343a94d7f83da079c534822714c1032e09880cb144d35f600f802113fe04c451348718d2e29ac182831110e135ee13a826705bd33360ab86a10d3a333413a86c9075532b60ab86a10d3a1a6c13c82df04ea1b246564d7981ea03c45094d778d2e09d42398d6d8c621872381c7030fc21b7a6b1ca670ba629ba633cc67135934166b182790d421a7434d8d051ac635b432f865305ed35d634b8d649ae711cc0464d71849e09445634d6f88fe150a6b6c27905be1a8434e83ab1ad71a6c1bf81c70ec135a62338ce29acf02f46724a17942e03bc51b4d639ac609d434b86c90112359631085b90c391b2634d86c89ac709e416f4d57952a05145264d439a8628bc0a18a3293ef2a0c0a28a3c8e731f7c39c49f19aae27c44fb4d618d321a5c6418af4870309b434d8697043e088c112816d0701357e00f80609abb1f443994d5b947a28744de8d5981e2038a6abc22d04522aa26aac7251aa71f443704d5181ea058a6a0c6990d2e11a46714d2580fe344407546c1816602ec6a042df8d821d4c16f8d3f15b11b063a98d2503d21b026a7c7e50ec51b261c186c5860a0e1a360c6c505be08fc66682550d321a5c0f98c83149a2ae44e7816f0136008c6a886c9050617fc36046c98e9e1b243708d4e9aa308941138ccb15e91b060db872f0d821b746a7c04b01ea2a526a3c3b508b9351611680629a83339453246c58ea6194c66682df0d3635041bf865f05ee1b1411f869b0d2e34fc57a8ad904da087c1118383044a05b454a814102b6027c6a24d4185be1d4c34d86990d2e35046a38a4d1a9e28f26a3cd4105be33343a9823f0d321a5c6418d469a9f09b411180191a4a110c1828d4d81120e1a6a3c69b0d2e2bd456c826d043e088c112816d1a4a2a54182809f028a0e1c0ad8d45870211ac5ac4d418ea61b146924d3f8d321a5c64146c585be1d4c34c86970d8a338e6418ad88d8b33340f986ff03d20b7c11f82550d321a5c3628227154f320c55c42df999a34fc6a2823f1a8e174c6a08d3f154e11a4666825505be0514362822719c5352e34b892299c707a453d46c582e61a6c10187390e761b04362874b0e62338c14045978d360c74185837e85bf05cc12a869b0d2e0e0403f82270df21b243998d291982165c16e82df06fe0c7c188889b133a0b1c6a4cca10d15351e6a08d3f047e11a466682551a8e332c5418d4903e626f26a4c1451a0e07a45544d479a7e1a8434f8d4703d2090a6a3c2251a8234fc553823f08d2333434d869704da088c00a816d19ca350c1c08d45813e026c0f989b09a8705140a58a5e9a8334fc553823f08d2333434d86971a8228f4136821f0446089400a816d1466339404f8a2f02860e026a0c6a10d3e1a5c0fb85d303d228dc121822710d11d363a682829a7f1d4c69249f1844e27c2553c753154e2b3a69ec02100952a9e3a98aa714fd328e651868a954f08fc3a98ccd147611a412a814503e607a44dc8d07154d34ee3f086ea997332e41414d3985ba330269bc00b085534d60b98d2904061cc4699c7e10e75343e68787329a63050c03f80611a5f1bd43ef86e88dff027c04d89b08da701fc36986fe9a5b1be403f4d2b82da088a694c173036d349e04c8a869a4b1a8434e869b0cbe194c17b8d0587560dfa666c753159608fc6668d049a47172c1f44d0b802a088a682ccff04be2c140f481f31a4533fe34c869708d2333e6418b0c999b29040a28a868ea71a6c13887530282333c1c14753847e33fc3a982710d421a7434d8ccd07560dfc1c182dd02b6055c5828a4503be3412666c25b04e21a6c0e782eb03b60dfc1c3838902b633346918d0b13da279c4f88d071345348e5438aad1382341c5204d0b845202546854ccd8d321a5c2348c83199933fe3a98cff19963382690c70d01c5347e6418a6e9a3b012c00080e29a37017c1408d198dd61d363f0874c9a2f11b40464d159a2201fa668ccd100fd344e3e8870c9a231c34687c7d10df134164e2825501362a2c5358d0501ea02ec668c6fb18f2038a3a9c1d319a11b4636887529a1b343453a8153145d34360a5814f14b1342e12a8cba99a309c4350869d0d3633441c1838705d60eaa684cab1044e2bba676c7df0e1133461388a0b047e05040ad815719c2096c6688aad146e298453d8ac1013e11ac67680f51562) (ReplayFast.packedGroup 6 0xfc43e887e10e1a1bdc074807f098a096412d8b450b5e0fb21b0cd811bd205640ab814116862a7c57f809904b20d8403f86f50fbe1c846af838b1666075458c436182b21a6434b836082f337a4507815902ae050434c869702f22b945a18a9f1b022bfc5998259039e2b04683836186c237d66418b5886c30224043869708d2368c5b641799bd2283c0ab8141010e05e46da8ad314fe03d46b48df11be62b1c6c2822506c21f84375805f13ea36fc565838b04a632ea1b0c6f70e4601fc1b081629be7283c6f88d691bd229fc07a815715a636d40a0825919f137c600f802113ea04c450d4d698d321a5c6b4417982f232c62358de5196137be1308b009bdb07545434b378ba623fc5514aa787160a1a0bcc179166e074c34c8697154d2cde0ab81791b1e360459b8ce09bd7320c59d4b379bd2050412c8d0703ba2a2a0bccd811bd204540658157028205e42e98af11506098457781cf1a0e2aa20bcc2dd1bd605e42d78ac5039e2cda0bcc089010e1a5c0e5862102f22b126f5cd811bd2055c0a08089010e1a5c6d18b4515462c0412c8d069bd3283c08a80cb1476360451e8d3f149a174c6f28a5c9bcf15442474de58112021c6edc6971b4716943104a0f82b2055c0a08a0f1b4628cc5248a59013209746e6807f0df21f443998d2b810e1a5c34d8cc1036a34ac51e4da38092376c6d18dd981321bfc5434da3941e05640a08dd904ba336407a8a9f1bc61cdc3d28da29bc7021c34b869b198206d46f0cd2b1505336668e87a50e6e06d4003800319b1376e50781590282021c34b869b1bb209746f08ddb153e03d468e87a50e6e33040da8d2b15fd347637287111a3937866ec825d141e05040438099012227b40988dbf14262a0c07880b51982336c0714ddb9bb2097450781410112021c34b8ddb0f7a1bec39a81bb0b2a01fc3108ddf88d632c26edcdd904ba283c0ab865f0ca606c417d81150196050404480870d2e376c6e48ddf053218744688aa30bfe3134687cd0f0375377e34d88a71b0a20ec0fe8a829bbb36ec5514ddb941e055c32f865303620bec6eb4dd9941e055c32f865303620bec0ac86991afa2a345a1809901ea012c37187bd1b9223126ebc699118937566418a949b931c9c387814101ea03a429481649abf05046a84a0f9b92283a677c07f19de05a2507c15914b237340ab8a4904ba28cc04c814100fe1bd43ef86e9141e357c4f34dd394a223fc52e4ce799ce1bd2507c15914b237340ab8a4904ba28cc04c814100fe1bd43ef86dd0262283c0108dd181f6012a6e7cdbf13cd373634c869708ce320c5264dc982ae021c1708d7d151a026407a804b0dba1b7c3ef87e10dea1bac6e4825104ae2c245788d851b7e372e112805f13fd37260ab8a8d013205645a181410d321a5c6418b3b08ce01fa6e3cb0905c229026e2c69b1b87099c6c34cf7801a01fc67b86c28e831e943a04cfb8d2e1a6c5568cfb15d537066e08a769b5f05ec6d74dc186522c023bfc7d10efd36fe34b869b0472087a6dec2691b7718cc30e4db99a5e01fa6dbc6f700fd31a603f848918d21bd26dac09914fd36ce05a8a3a9b632bac1948b089b5f1a5c34d8237044136760788d9c9b5b35540b14a0b94aa282a6d5c09100be01346a986ec9b5302ec0714da7865208026d2c69b02ae099c1c14d818d2e1a6c6c04d6b8cbe194c6b581089b471bf403f84671a7e2a523b2c7e30ec9368604c814502c6038c6cfcd130e4935e63d780bd1af2283c6cec0fb1465366e3ca876f0de536663a087a50de1365e3eb87748da71b4c3ca4d81830209ac1114c998e82003454dc7a50d9d295652a8a33020226aa52ac0f901ee26c2505ca55153603d44eb48ff8c6e1872434c69b072e0dfa3b1cc990ec51f5e3ec87d68e9b1bf403f46c981de0b2213bc2ad0591032e34c86970d36032c43486c91b0223fc5848a49151a051413b8087011205645a1874d15e2088c505801902f62b4c2218ab504a22cec2338d071642364e0f989c88e9b1a5c127874d168a18842ca8d350b5e2b4a3a6c46b1b2d09de47f8a49151a051458486a10d321a5c34d812f002e02f409f8d9315e209dc3a68b451b2e117c23484431675365e127809f00fe1bdc59087e10e760774101817315a51d3623e8d7484ef2c24578824f013e1a5c045827704e62b4c69a81730b2a080c30b873b0c461d3213bc2771b2b07745904d9380e636126bfc1cf164133361118af091ff1a8434e88ff1b261a8432f86530d3e0bec17a81c51416073c1218ccc91ff1a8432f86530d3e333446682fb05ea07145058d7e919b0e2446688fe9b270e9c6c4c6970d36233446c4d8190d21b24350869d074e36026c1c0730495360652f86c910d229a453686970716248a364c8690d9234145344d7f839e090a434c0cb10d132b61cb8a6a90d332b432f86530d2e1a6c434829506fe07bc0ec82f6999b1a5c43448cd8d2e23341ad8922919b1a5c4664cad83de32b23b8c38d0ee21d8a656c697195a0a544344cad8d2e248c32f865305ea23fc34b8b2106b62332065c0cb11fd21c665082c690630e9c46c47ef893e18fa364cd7b02ae32b43648b048197197c329869b019635ec3f788311b12055c65682f707060764666483194d61fbe0658d7b044a332c34b86c90b2e055c52f8a2f14ce35fc4d680f51061032e0658d8083f3))) (q (q (ReplayFast.packedGroup 6 0x174c103436986ca28cc04c8a4902821a8434e8279074e36245978a5d0c0e31fa1b2c0870d2e1a6c0b68173044628f20dcc15d02b629240bc8a2f147628cc04c81b904ba197c32982fb0282022404386a10d3a1a5c39b872f0f4a1f7c37e874b06ca371c1d382871b12188c626861d14b90d960ae8179145e28ec0ad8a4904ba050439b87a50e661f443b586f1053a28f4194836a853b28cc04c80870d2e1a6c10f8dbf044a2b144f341b984ba050404480870d321a5c34d8d2b0e6e1cbc39987a50fbe1f4437e874b0ed601fc1b48329147a088c10f8019044a110c1408a4d148211a42308dd282bb0504043865f0ca606e43608ab1053a0d6412e82e105f637246ea809102ba1b346f189ed0e6636fc3e88a830ed60d920aec35902f205726eac35902f205740a082e104ba022404386970d9a378c39b87a50dfa01fc6ee88ab8d321a5c2348dd48d9b0b846e483590d421a7434b83a703c21b344554dc982f2297a14ec29d03722a326d0c0890d2e021c6dd4c7f84be026c03f86f50df21f7c3e8874b0e660a1c0db85ff1a952cbe1288089010e1a5c310861d0b2a188c0db8c7f050d0a7604381b91b422a7c55886c102f2022434b8a5f165e3724128825704be2a1c5418aa319960a7430e4dc98112021c34b869b15160e5c543809b1a2a2a8c310861d0b2a188c143874f0fa21ccc0db8d291bc136ce1118a829a2b17f416f4ab1837205e45588da11a2a297a6d0c15b151934560dc8ab1153e0e245978a8c99f70fa41f8804e8f9b1f8c3e68646965f1b040dc8089010e1a5c34d837f05ba2cbc128825704be2a1c5418aa319960a6430e4b2f817634fc54a85150282378c39b87a50e3a046a558c6c1037205e432f865306b20b8417d8dd7119a297c0ae86cd85c209740a080490d9a282c6d4870f0f7a1cd46f146cd82821a6434b8c83099a2a5429e84270ab62a6404e807f0df21f443998de28d8306e453f43618d321a6c6eb835b11e9078634c891a83730d840f081b90d9a1b0416e8869159d1b061b081e103721b043a8c0f51b411b360f08089010e1a5c6b282de837303d404c81b915622cbc39287270fa21ef4370870d0e661bec3a8804b01ea050400080e5098a03d404c8089010e014c1f886cd19f6095c6948ceb8b2a0fb2366c0030132050404480870d2e0944143807f036e188c302861d0d992cbe07a80990282058a558c0f5013205046d68b36837306e416e815b01ea02640bc8141011221a45358b33017633ac558802302de2cdc36e86e10fbe1f4435f87090e4a00340728169075a13142638551165e2cac20383e699d705e453580f5013205046d78aef19d6095c03f84671a7e2c9a0f0c36101ea05e40f08d1519c629b268ac14103c2345407a809904ba336268ac1e102f20d8407a8a6519c702ec6d0436586520da20f0c17902ba0d840f0836515a527d66a9874e86cb338c4fa817914ca0d8407a80990282021c34b869b02c61b1c393836506521ef45638751043e36fc11282811595338e0bc8a6506c203d404c8141010e1a5c34d81630d8e1c9c19487bd158e1bbc666c21f044a2b12363c0bb1a2a04620f0c17901ea02640a080890d421a741708a6d1642333405d8db302c60e9c39287d10d8e1b8438680e5098a0784026800d07e20eb41f341e18046078455a436187120d846d98ce2999b021c34b869b02da05cc6664db382f21a6c16e837f05c229b405d815d01ea02640a080890d3236cc0b287250fa21b843868d9d01ca0fc4262853d1bb22cf42ad8b4107ee37226ecc3f101120fd46e4cb391b6b0ecc1f34db38d4205e409d869b05ba0dfc1708a6d0176057407a81410d32152429e84c501ca1c243ef86dd1b3a36cc2668b409b67156459e83f7089e2ce26cec0f51a4302640294d158d321c6438b87d10fc21c3439180e502ca13142a4853c99c70e2434d836105ba0dfc569835b11dd2cde011804a958b007c02f4a0f81ea02641288cd88dd72c046d78ac486c30d840dcc6a102f204ec07a81410dd636a438487df0dba1c3c3de873501ea02640a08089010e1a5c66c804b04a2095c12f8003004633ec0dc8dbf0b2a188458046eb81ea02640bc8141010e3364128825714d236fc533436182f203d404c81410d321a5c53280bb1b521c3c38687bd0fa21bec38c81190236338c0a0865f0ca61454572815b05f62b4c466835d084e01fa0bcc141010e197c329815702b2283c6f4817906c20bec6da8ad315ca29fc6f88df3158e361411286eb0716375c5658dc91b7e1ef44fa86ef00bd1bae07a8df11b6a058c6d087271b661ef450d86ef0262017c4fa436186c232c46c081791bd2055c0a086eb15e22a0c04c80f51a2a01fc37c8b370fa200046904d159b020224043869704c2368c5804b379bd2360454180f50132339a375cde902ae050459b86eb1b3a03d45458a8d1abe096400f807f0dea1f7c374805f045237b2375cb3702f237a40ab81410dd600046be80e304b2345259bc04901321bfc0488b37150d1bae02486eb1bb2055c3758dab1bef050467c4dab84b2093c58446eb82ae050404480870d2e1bac59b8ce700fe096412d8da31689357e4f6813114252cde08a80cb0112021c34b8099013a2a644f68447166e2a52375c1150196050404886eb03f633e2375c09102f237a40ab81410112017c6d586ed0dd6) (ReplayFast.packedGroup 6 0x1a6434b8443076a1a7c1328db31b820232102cb5d06520534286815d0d3237e422f8547098a08142668a4d16aa02ec07c80e50e331c343e88719023108162868b5d1bf21a640ae845f0a8615242a3832904b2053402486970d3611a42308427106237cc6f78b63099a1c24387849f09421f7c3de8aa3141623f404687210e7e09940b4820504fe2c72418c6970d36117c1ac865f0ca620c46de8a5d15d20b8417d88a490630d64350865f0ca61a7434b869b05f6233441848d9871623626fec0531bf735540b44df996ba09640a6850d02ba1a6403f86f90fa21c34289847b149a151c05d84c5099a039407c8b549be71a5c6f04def8d32057423d8547098a297426680bb01ca03e45b44dcd829a37326f6c62509153796002804e99c311c423f8b6296bb1a6434b8c83029a14340ae8ddd16ba37942348ce11b02347c6a082e1152a283c58682631bd137965ae8261029a14340ae869900fe1be43e8870d1bca360423d8a3d0a8e02ec26284cd01ca03e457d4de596ba09840a6807f0df21f44386850d02ba1a64570851308f637945264ae182ba1a6423d8a3b0a8e02ec26284cd01ca03e45704b159b8e2c5452080f901d137a634c869d08f6151c2a1808d099a02bc2b44b5d8a1a37741ac865f0ca62c045ae8d8115d237a421382fb14ba233405d82e10ea22a8a6f4cb011b022ba41ac86cd029a057434c847b14ba37962a380bb05c2131469246eb8df21f443998b011b022ba41ac86cd0dd605bc0da82e114b9377634b847f1bba37861398da29bbb1a640ae847f0a8e05346e78dd5099a374c5638afb147a376607c8dd785c233626eac25304ba2b2a6e9c69704de35926e7c47f1b7b1a5c6de4dcd81760b846924dbf84c636fa6e4c3b51b83029c22e4db388da363e057808c968b08fc5a24d8d81322a521b4c6970d3636041118ad9003205b40bd825f157201fc01186f50c0e1f7c2ca83688a1b1a6434b8c830a191cf66a9873c8a1b14342898b5895631a8434f86970d36087c111808d02f62ac264cc623050d2cbe6dc805e956302a412546c78b2a181a0bcc4730d2e09bc6b6415d8d2e021c04481790d8e026c048809d02ba29a44f48a71088e23fc5974a918b520fb20aec6c7013602640ae8a87152232fc5454a918d8e026404889ed013a2a642238a9515620ebc2278a9095631b1c04c809113da027454c8447152a05746c08a8315622a8c2e9809b150e01dc5468329146602ec64c81cd14f5326601181711932081a6c4c009086135fe2158d609a97320c59d8d2b8ba610ba68fca5d08d2293267dccfb04b2096c6ed8b4499f736045788ddb156933866b08469160132d655a8cb4995f1a6434b8cae998b358428a8afe996b2bc412d8b44996301fc37a87df0dba013a599c0f501c91b1e0ae81d90d8d2cbe0ae8d8102f22b060658d6314ed10c62e98430956b09646f749238fbe1e2c24548db9aa61e3a004c25906520024005811f0852081a363c6c702ba077458246c782ba379436348418652236a363c17902ba1b1c3a98d81151a2a0c52f83290d8e05746c086a10d3e1a6c54581cf14f6090c1138840907b144c47946c782ba022404386970d8e18743a9883d0716365241ec6c702ba022434b80870c3a1d4c34e86a1074e2ad45608d81189a05e40a086990d3e1a6c597892314ee2c046e0883d11ae23641238cbb196a109c5b1844716b9248e0a08922965f05045a2892399761a5c3008922958309fc6a5827f0d36236c0ae8d8103fa338255ac69d0d4205740448697010e1b1c30e8753074e2ad44928d81071636345784ab582ba36040448697010e1b1c30e8753189a1a7435083a7124a0e2c5a28ab508d2363a55ac14119711b1e0ae8d810d421a7434f8b2f15621d4c1d38c4d0d8e074c12146e181ea36a2363c15d1b021b1c07a8a49147a2ad41138b328d8f188c0ae8d810dc21b1a55ac38b108d1b86011804b0dc21f443a78283154e089c57846c782ba36040bc8141158232c451b8ab514c22aa419486c69963074c0ae4c7f8dea01fa599cc7f02b92b0656081cf166531fe07a8a37039e291241ec38b065220f2597c15d1962188c0ae8d8102822ac43a98c4d00fe2cbc37a87df0e962a9c6bf4c4d9b56094c5784b2f80fe32e437a87df0e962a9c578822715692ac66f2815c92371a6434b84671a3d1dae04386970d3605b40b98db28d9b1b3412f826115a51b36574825d16890dae1c5891a86d31b7467d43658c7a12b20dcc5d311e505760dc815d0282021c34b869b147629641b28dcd06d228f4111801906d6297412f86cd0c0e026c0488dcf14811b3604486530cba1654360c3ef07d2103426a436b82ba06e452c80890d2e1a6c0438369147a28ec10f8dcd06ca0504310861d0b2a0dac303825105322902303ccc5036d0da60ae81b914b2373451d836502820224043869704ae0da452e86210c3a16540db87370f4a1bf403f836b81360274520863714a10da60ae8a3b04ae06e452c8dcd02f228bc0a08d3f149a14542e98a33013201fc37b87e10e2e1e14218800902350a7634b8dba837305740ad8a49146606e4522838b03de29020dcc15d14760d940bc8a2f02b6292412e8a330132197c32982fb0282022404386990d2e06e40db859506d218845208a5d19062934234807f0dea1bdc3ef87e10dd21cec14e8a3d0652)) (q (ReplayFast.packedGroup 6 0x32fe5a288318c4a20c25b4c07f0df21f4439986f70fc21c5c37a87df0e961b741028697158e2bc46e5804f0b2a00040018617023e06d4311835b050d2d8e59d85d313052bbe34c869b153336c447a4a458c4a261a418c699130d1b866668b08853b35c412b8aca801705740058d8104ca0a7422f86e11bb629145a284691b1e20c2522cddf16d120c64188b508dc3117c23284611be632ba14ecdff053a002c1328d8102ba1a6c5b18383070e0e2416e8a451bb608fc54c825b00fe1be43e8870d1b1e1b8254cca83147a03d46714a45948a2bbc12d807f0df21f44386846f0dc32a643708a5096c70a7400582651b0208140ae86eb197e33345b14cbf9b1e2cf25b1cd8f15ed1bae5228ccd0dd52bbe23e846f16c529162378af6853b37fc14e800b02ba099434d838705ba0e0c65f835915de360434b8a45168a33ee149861c853b2bbc005826502ba0a746f98cfb1bd22d0a67dc2651b022da6102815d1bd206e257dc4c5099a28f457d80bb01f203920dcc6990d2e1a6c57f8b6d19060ca40dc8b58853b2bbc005826519f601fc37b87e10f0a360410286990d2e0a746f086fb0f7a1e8c0058d81040a34aa14ec00b04ca0a74577c00b04ca36040ae869b16d20e1c65f8dff05ba11f411f8a4595de096c03f86f90fa21c345228da901ea2a2a6f2cd9f02d137865788d4b9a962d126a0cd811a571a6434d88f50a5a0ca42a88a829a3f05340a78b4296d32da40058d8115de2c84687c205199b1a6434d8e0096d30754005c15d0cbe194c34d8e0900152d860ae82670d360e0c1cb8a8a94ab343c03f436584ae3302005c6990d2e002c1b28b3d14aa117c47f8d8a94ab002c1b28b3d02ba1a6452a8b43151a11c40a188ff0a8e1b34262807f0df21f44524870d1c3129560058365167a02bc102815d0d321a5c0a78a5511fe1b345a2807f0dee1f843c28c83167602341318d2a91ff1a5c13488fe94ab002c1b286eb88de2cf21b2c20502ba1a6432f86530d2e05341b2845f0dd6151c2a18dbd0a92320c26682fb1a3e0d8452a8d4105c2231252ac0491bde2da43848a5515461f7c70d46eb8d321a5c3758ddf16da11a46fa46eb88be36f21b2c14d06ca11ec6de86cd00fe1be43e8870d15c20d94005847b029a05741028dbd0d9a01fc37a87df0e421a642a185490a8e1314024865f0ca63734528855b05f628cc505836102d10da6080816486cb05340058ccd1b7a1b3403f86fb0f7a1e8c37b87e10f0a1bd43ef86dd040a1a6434d86eb1c021a5c34c8c83029a05745b083651ac2098c1b44b6196c22bfc0578d7e86cb0534102815d0a5a15246f0808d04c62bdc6f283f106c9379610283de9bc3045435080a702751bae0a6807f0dee1f843c2873b0e2e08143758009195d33360a6800b040a1a6434b869b011611f4366807f0dea1f7c374846f11ea0ca457b8ccd14050026004842a8a1b1a5c28649398fc21e12005c00b0902057434c869d1272151c70685429aff098c046493988f6002a1efcde50855002e10286990d2e0f7c5a0893916862b4c0a78c83167636f4366807f0dea1bdc3ef87e10dba1e1421583ad001637941f88de096831a6434b846308c237d249cc14d07be08146de86cd00fe1bec3de87a312721a5c34c8c83029a01fc102869b1afe385470086f70fc21e141028b409c2b0fc40a683ad0016378636383e89aff1bdc3f08717029a08146f08d7f1c1f0ca408e4d7f8d2e1a6464186f70fc21e140a682050dd635fc131842b06d1372e03f86f50fbe1b7402780030c0d0a7e14f808c87bf081434c86970116117c1ef8b43029e320c23e8b3b0d9a2d1403f86f50dee1f7c3f086e90f0a10ac0028dcb1a5734ac5784dcb8d2e1a6c6df8dcb043d0f7e22f82050d321a5c34d814d08fa1b3403f86f70fc21e1464183df1682380619488f49683120434f842b168235821efc20508fa117c0a686cd00fe1bec3de87a31c020f7c1f886f90fa21ccc1d6800b1c1e13141f58595036d383e0a6845f1b9a14bc52c4e01829a117c49ccae50a5a154453f43df8d2e1a641028de11c02261449c83df130217fc2e589869c031bdc3f0878508be08142158cae9bc31bd43ef86dd1bc92d066df84588a1b16543198618840b057428682051682023c04c809b013a2a34543826715323456238808c96831a5c6f08b411a2a38041388da30ea534565a086990a1a05746f085430a8e383c0578b5c968338545a08e171a29386e39081689c3302ec5994e179682382e0ae8e0a968338542fe82050d321a5c5a08d8b9906362a70acde1040a2d146de8e011c232d1465ec27502ba32f2700c50d040a378434c815d0a8e150c7088549098a01247008a8d14aa050c52480bb1666384e38487df19e938466f0850d0d3205742a385430902383e34e8e0d899a15a25a0c6cd1681382e32f86530d3638261338383070e381e1cb82f69683143434c815d1bc2151c2628205099a29245a080bb029603e4702c07f1a220392701c6971acb09d46b24e01967a156c5a04dff822a350a6fcc6990d2e110a6f0c47b0a190816286815d0cbe194c34b869b06b2081404780990136024454389ed065211ec5ae8d3f152a29fc6de82fb14662a8c6e0c2e10ba622925aec265011927b65418dbf13d9280e5018dbf15ed081669f820496ab1a5c2328de1195d23361fa84889063) (ReplayFast.packedGroup 6 0xa44147885d130624641c887790ef61f2462541b98f921dec3bc839282f308146668077800a026c6938005012202644f640758d321a6c5888b3d1c02280a005c00b08e623fc002809b02ba023c34d8699040a02740bc8b09065202341398acb00ea371c451407582ba002c23988ff000a027404d817916120ca4102808f011a09cc565807500ee1bda005c0050013027404d8b1103de2caa002c00b00120b7c00280090d2e117c6b24009840a1a6434d81b91c0200221b0c38b11ad002600280090d321a5c6c54009800a117c6f980090372001403d807d08be0574024869906c236445698b430a8e2a3426684c51492282c05d8b330e121c3c3ef87bd0dba1cd40258d29004a16541b5436180160d8237bc2dd19821cdc3d2871d023900260dc800508be002410286990cbe194c34d8b3d1be60ca456e8a5105c20bec4514361840a1a8432f86530d3a0e9c17d81e186c207820dcc0050016081435086990d3a1a5c0dc83df0dd611a41d388ab19061b8459d46eb8d421a745a283a715461b861c581e08a5f0c2c17943df99fe2c720dcc00503722bc46b084671bba2bfa0dcc45f1ba505e65888aeb04de2ac2002c00b000a0b7c002800b197900160bc800b040a1a6434b8af3000a3604626807f0dee1f8438b878507be06e46a58af31c1d06e61ef800915e605e400580051b02313403f86fb0f7a1e8c37c87d10e1a08145788af70dd606e4296c409152106e610284c515f614bc0dc443186c20e9c0f043df80122bcc0bc800b000a3604626807f0dee1f8438b869704e610c458a83df167910c61398d810d2e2bdc1efc4731b4500160048af3040a1a6434b86e10d9a01fc37b86f90fc21f443c28733000a343c59e8ad3168a320c59d8d29086216541d7836b98ca2ce2002c00915e61b84366807f0dee1f843c282050d321a5c0028b3d15a6320c59d836b18ca2ce41d7842a86d701fc37b87e10f0a2a62002c00915e61b84366807f0dfa1e943df86fb0f7a1e8c37c87d10e1a002c102815d000a2ba45638ae115ba11bc5728ab10a5e14b404184c50a922912002caf30dc21b340bc82050d321a5c34d836b07be2bbc0458595000a26142ff89871972172c11283e900320882002c07f0dea1f7c36e8caf000a013c1f88ce307d90dae0bc800b040a1a8434c869d074e0dac5414aef80fe1bd43ef874b0d2e1a6c52a860705ba05b41b08221044a0a021efc1790d2e1a6c1ef473b8442089465c43df84460f7c10f46e195e6002c34b847d0dc236ac5778b1915a605cc363873a963301fc37b87e10e2e2c561028e0e95df0024579800b0dc236ac03f86f90fa21ccc37a87df0e9611f40bc82050d2e2b7459e817319821b1c16e861706c23262370c47d0dc2374c57846e18dc22bcc23e817904a6374c6b08ac70c6201fc37b87e10f0a11f410286970c2e2a6669b86c68e7718c430b46e182f2002434b869b15ba2bdc59e825d04de088c10f814d07bf05b41128b6882f3002c0bc82df02f200240058d77162105e6004800b16220814584814d02f22c74130807f0dee1be437d86fd0fc21f443de87a50e2e1cec3c2870d0f461efc1ef86e11b02362457546e188de2c2458e8261029a08140ae8acb162a2c64370852f15d613142968ab10a92020c522ca450c4618342048cea948b11bc20484ac82f3002c0048b110d2e11cc0bc82731ad905e60058b09029a375403f86f70fc21c5c0058b09029a0024588820502f236c408e4009840a1a6432f86530d2e1a6c004845f08ca11845a08caf16aa380c6418b3b15b2377417d8a4d10630ca417088a287bf1a6434b8cce8013002c54c82df0902002c34e869f153218fc10283df10622a645228d81196a0814240800b0d3a1a7c31f83df16c6053403f86f70fc21e1439d8717001129165798a9907be1204005869d0d3e18fc1028cbf15320f7c240800b0d3a1a7c31f82050d32291454c86cd00fe1bd43ef86dd15de32bc5748005009e0fc41fa8b4f07660f9c671c4c51b9a2972002c07f0dee1f843c28205000a10aa577c3df0902002c34e869f153218fc1028aef1b0232d45b1814d19c52d8e34c8697168a2bc43128c8316c5338e03f86fb0f7a1e8c6c08a99040a11ec6a081b895df11ec68f86970d32081454c848100161a7434f863f07be320c366808b0d362bbc5a28b3b0c4a260c65c85d3044a087c5784aef840a2a64240800b0d3a1a7c31f808b0d2e1a6c5778223043e05b41128b6910622ba25b4c07f0df21f443998205197606d416e836095df01fc37b87e10f0a1cec38b848100161a7434f8a990c7e08144188009995e002458043df8902002c34e869f153218fc10286990d2e2c2458e8aef029a320c1308d81161a01fc56586f90fa21c346718b1516322da41ef4b1582ba1a642a384c5099a2c521efc14d04c201fc37e87a50f7e1bec3de87a30dee1f843c286f50fbe1b74102852d0c1a121c1ef4ce3801636045658261029a081434c86970d36022c111816d0c0e2da64c285ff130d2a6654c847d1c052a6654c847d1be52a6654c8af3829a052c5244a99953211f410286990d2e2bcc5698c831ba6094459d8af100fe05cc37b86c70fc2185c38b87850c4632e421781fd02392bce10286990d36380454c825308fa374c5b485a307e20fd41f483b315e52a6600582050d321a6c23e8dd31531)))) (q (q (q (ReplayFast.packedGroup 6 0xe041d5815d00c6359c13881791af2021422f8cf100fe284c0108ce68703018c11e815d0d3609c41c382eb000a29aa11ec0630cbe194c11e829d10ba0dae6d28e071b890a7604c800514bd08f6031815d0d32197c32986970d3608f41268383070e0e2416e836b025e0bdc00a80b3072e088c14e892286d71a6c031815d049a0e0c0028a6504a232b4534423d80ea018c16f823d08be380c031423d80c608f46bd86990d36057409780b300c60e0c1c3838905ba35e403f86f50df21f7c3e887210e1a058c0718a32847b01d40318359000a29a45378a65047a11a4708423d800a018c0ae869b00fe0e0437c898314ce1f4413a87331a720e1a03ace0b00c71a6434b80631bd600140318a4914da1a6434d815d025e02f451380f100ea21746be80cb047a2b4c6c08af10dee174c5a2836b19f2054c5a183df88fe37ca1b5c45f1be508f60318a49047a0514546423d80ea018c5848005149229b434c869b02ba04bc05e8a2701e2217469e86dd0fbe1c2437a8251016601fc072845f08ce13142a38b42840b11e46f940638d2e1a646418005019610c40318d810f9210c40318d8113061a6434d815d025e02f403a885d000a032c3638ab500921a8434e8205195e2934514802101e2339c03f845f1bbe2d642a383a7115613341c5810b1011081621880631b02260c34c869b02ba04bc05e807510ba001406586c7156a0124350869d0f46081403f845f08ce11a42138a2d16da03c42a384cd074e2a8c085838b100d081600280cb1b021e8c37a87df0dba08142e9836b1439081637a87df0dba0dac516406391ae01d421886cd0d821a6434d815d025e02f442e8a4508621b3403a86c1000a032c39d806307be11a421386ea80c7361434c869b02ba04bc05e80b310ba01fc37a86f90fbe1f4436e870d11fe1e140318df11476081450d406380fe1be43e887330dea1f7c3a586e9044a001406582830bfe181c0dd800302de0b840318a37047a279a3c2ca4114421e14565473b8d321a6c0ae812f017a02cc5018a0a8d83001453b898314d229bc53284690d82026c00280cb0d2e1a6c03f86f90fa21ccc51782e114aa06d42ff816d0e7523d61c581628f471e8c52e46c7961a2bac2e98b1c8d83051c52f443188fa37cc46b807508fa23d40ae885d0d321a6c09780bd016637543608547098a1b1c51d8a1b15b203c4072870f0f7a1bec218807e8d8f11f434c815d00ea23d434d812f002e1a5c3638d230c2d1b1e23e869902ba1b042a384c500ea23d442e869b025e02f46ba826f016637542ca891b1a5205cc39b86c70f4a1c442188a4d05c203aa218c65f0ca60bec03a800501961a8434e842708611b0603a847d11ea057442e86990d3604bc05e8dd50d8237c451d8a1b15ca03c46b48cf88d8301d423e88f502ba217434c869b025e02f46ba826f002e375448d86c1130a27fa360c6530cba1b024c2c1730b2a1b1c69484670e6e296451587a505c203c468e491b943a261451e48f59baa00140ae869914d229bc532809b11ea151c2668a2f14e605446ec48f5800a374c5338173019629a404d86990d2e1a6c0058a7512361b1c30b8623197207f428588f4948b2b644ffca4d1452261617080f119b1235e0a881471465217604c809b150d1bde6d58c4d15d501d600280cb0d321a5c37b885d168a01d42e98dea80eb217403a826315e1217637b815d0d321a7c34b885d130a3604132817911ae260c24084431b922d724c2c6990d2e320c37b86cd10ba0014065815d0d32197c329869b13fe04bc0bc82fb016602f413189850a8e13145058a450ba62b645268a2905c2008407880e70e121f7c38080cc94a3100c1f44a4595ea28f40a88a02941729745808ae902a20b8466488fe930b098c34c869b02ba04bc05e80b3000a032c00589851406358456c8a4d145205cc17080f1114e038c0fe870f10761ef4146873511a217fc0de4a038d321a6c0ae812f017a02cc00280cb08d2174c5638a1d147a03c417080e30e1e1ef437d807f01322a0a4c2c00b0d321a6c0ae812f017a02cc5b688ff1bbe1c3c3de86fb130a01fa4ffc15d0d2e1a6c4c18263043e27b614b808c930b026455141798d421a6434d817893070014560485d83b22172491ca3d0ea22a0a46bc005019605745388a771b66358a42ec00510ba248c005808b0dee057434c86970d361b344c1812f002a02cc05e82231906235c2378008930711bc538492381160014065815d0d321a5c34d847119c211dc5388b51025e174c00a822315ed21760ec847b00161bdc366809d0116057434c86970d3621740978015016602f41118c8311af117c00280cb11ae01fc37c87d10e1a23fc2e98ad9149a1e1451448ff94ba28b43c28ae891af117c0248ac7147a0b8403f8d111ab5217604e845f0116001406586990d2e1a6c53b8c831ac636bc6df821f14c227a4112807f004634bc03147c982a2297452687a38ba628f23c2c2e11ab11c5e12e8ac682f304bc05e817901191bde23e8dbc872301fc49186f486d70084102c0f1009505e6053813e80ef11cc47f4075800a057434c86970d3629b45788d0b025d002e0a8815514b10016002809901362a1c005800501322d82005c00501360264543807702ba0814002809b0122027400580750132023c34c869702f227fc5a284471676174c237808d0512) (ReplayFast.packedGroup 6 0xe0c0ad827906b2001434c86971362319c4de891911e60cac1c687730fc61d5c2cb82ff104a1b24448407580ee002434d8267072e0e0c0ad8d4300ea07466d78dbf199608940f68005135a26c463389b5134602ec014809300be046c374807f8fbe1c5203acd4303da00144dc89bd04ae174c03a89de80ef00140f689aa801301fc0048b26801711cc22c400980fe2c84005800900fe07ec08a865f0ca60bd4065869d0d420e8c0f0842700ee36040e886f70dc21bdc5828a8b02a2027c1c58d09197501de005807f001207ec0f5807683b70254116802900bd01fe005800900fe00144e781db15b2079c55c816f1676375452682e1036a1cbc3ef874b0cbe194c17d8b0d022a032c350869d0d360e9c54a809f0716227c14081fd044a361457a407f83e6142a03bc69d0d420e9c32f865305f604540658dd503c2109c21486e102a21be40438077150e29fc53d82e10ed6378c39b87a50dfa1b3c03f80951abe02d4360407782a2375403b81310de901de1ef86c700ee0e2c4f88cba80ef27ec5568aeb045601da37ccdd50dc21a6434d812f016602f437c8a7f14f6284c170816f005a1bee0da800d15361cda37cc6990d3604bc05e81511baa1bd637c809f071601fc65d86f5044a1f7c6c2872102c603bc50b822714391be65658a21155a371c0b78cdd03ad1b865198a41146e051c04f838b197608941138d851479142e08a80cb000a1a8434e89c9138226ac1298151074e1bfc4d8850b071636141128cbb084e1b82285c00513821bfc4d589b102a20e2c28589a7016a03bc37d815913b6119c03f86f50df21f7c3e887210e1a05a407180e505ba14a40f046fb800a26ac34c81630e4a1c9c3e887bd0e1a1bec072807f098a117c233854713b5142e00289bd13821a8434c869f026202f44d182470f5e08a442281590a16276a0ebc0b501de038a004c005001207540eb89c48e1305640bc46c1805a0032286c1f103f700144e24009800a002400581f1022a032c00289b9139e26c44d5825d028e0b8403a89df08d2174c4de8d851b5e36fc11289b51346024c03bc029165d01d600286970d3609a403b89d300ea118403f86f90fa21ccc0fd81bd02da05cc11189bc83f709a4286400b800a002c0fd89ad03b629aa0fdc1fb1b2a002a0fdc69d0d421b041d3800b1b021a6c0fd8b0d152a2bd41c5884088630ecc1ea43df813e024c4fd41fb80161b0434e86a1074e077c6c08005138207ec1ef84308d83002c002870f0016001438486c10016075c6c080050d321a5c34d89df137a174c194883c8d83002c13286970d8211fc6dd46c180160014360870f83ae2722384c1d7139d1b0600581d70d81002e0058a6b000a07cc4d647078072318a005c00b0d9a2c82375c26f0c411b360028d928017002c350865f0ca61a741d386cd15b22c3454a838b05f6293417088ac8d9b002c32f865305f61a7435083a70a260782363c6a10d3e1a5c34d8cfd043d10c600286970d36277c4de89b10ba60ca446c43618df601fa0fdc0050d321a6c4de89c11362319c194836080c713cc277805a80171a5c34d800b010e05040318a6d14de299412e8da1158229dc6d78dbf043e11a453089e9044a00a4597809314bd018e0fd8063000a273c0f68b2680c710c436680631b5e36fc0f8800513be26c44da89a308d200a40498d3080c7197c32982fb0862018a360c0050d42319c66689bd1b7e04ea218cda100150e061708a54853b13e42b441fb800a0022031c1f1000a26f419481fa8017002c1318dbf00c608fe057846f011905e60578d1480c71a7c22c400b80c6002c5798ac0801705e45368dcf001505e66e78d1e80c700140bc8ac100c6002432f865305f61a6c194823f15b2293417088a6847f0ca432f865305f61a6434b869b047e144c47987a30ba60b84574423f86521a6434b869b1146229428a87a30ba602ec5b6847b0a8e131438c80ea83f7001434b869b137226ac6e089de80c705e4560865f0ca60bec03180050d3226f45788ac7147a02ec17081fb08f6151c26280eb0e1e1ef439a81e3155207fe0b781b483f71a6466288c482f3001413481fb02f226b20fdc26903f611f46f4826903fe0816055808c83ff197c32982fb000a1a6434d89b913562724633883083f709a400289bd02f302ac23e808c82bb0a3c0464075800a26c405089d280c7018c12c825715a5018e38b8af0801307c44e440058d360574031800900ea09c41c1838707120b7400281fb1a8607fc23b817883f7001403a81fb00c50016031807502ba1a6c138838705d60e0c350869d07560814031807502ba1a6c138838705ba0e0c1c48d8102f200140ff847f047d081603a8d81001234341ef898280eb01d4031820505bd08f63de8706800b002400280cb13ee174c6ab420580c601d465e41ff8d321a6c0ae812f016600240ff875102a62a7a0ffca33029229620fdc2050ea5002669f8063000a032c0ae86990d3608f46c0827107060e1c1c482dd03f600246c6829d025e217405980771246174c11f41fb80c608f40ae869b04e20e1c1758d8107021a6434d843102ba04bc05980631ace0e1c16e83830712001406580490d4235e46b58923027e07fc0fd80730fcd10c634d806302ba0e0c00286971306299c1278a6908fa33ea1c0c063047a057434d8271070e0bac1c186a10d3a)) (q (ReplayFast.packedGroup 6 0x116263fc5ff0ae2175263ac3570bf601cc1234c7397f230042e98c0898cf15bc2c58a6794ce1eb2631c19d05b531361a682d4985713c45a04c1f8faa327c13b4bcd8ce631525b6c58b0df21d6a5b4c5d30c512d8e0fe85d68b3b1674333432386462d02386c1fd0662175c38687688db30b9436c868a96c315bc2c546d98db21f72522c66d14892d6625c852296ab0d4409d4b5186a20e925a7c6ad02752d163368c9c968712642b44b418cf6165a53bc34f14ed2cf633d84f50d6a165a59dc183030a199a59cc667030a31f2599c24f0e9929461d98a50964f02ec7024b2188ce1c9a0c7c16f031d2c7661583f5185d2c6623e83ec962b05ec10d4b11806e016a586c58f1613314c34544d38976134c1df8666960b12e45164b01808a217257fc9ff0bad2bee3148af78dae1f6a57acba501f22e32579c51508552bc6114805f1b320802577c5af03952bae133838495d3174c2164ae58766115a554c0970c4a00a45544ae1805e033256ec26d01192b662f685e295a7026c025470387ee1c0c0264337866e0dfa565c0b501762e3a381c70301992b1e061812e9583012c36f8d3b15892ae6022801a956b15ec340866695630214041861c955b093c0b8822704052aa61168aa780be34641414aa38c4a0a1a54fc4cd153711ec1f64a6b88ea29aa54cc2b106aa0b5a1bec157067209b41be4a9586723232548c67d0606165a546c36f05720cf2545c073027d2a1e133838695070eac53fc8ad0ad129ee2b6858a94ef0a541d54a7581ae0b5a539c19d05a929c635a86ae94df09b41c248ab8cd21ac44554a6d8bd21aba535c3bb07d129a635886ae94cf1c541634a658cc6164a530c43d1381297e322858894bb0acc16c4a5986260b6a526c6b70d5d292602c8112894b1adc2528568948b0d343574a41825628f621e85229477084c1a14a3780d61162519c5730bc128be21e851c945b04ac28f4a2b8d720a8c1d54a2984da0e0a513c6b90d5d28861e28588853f15dc2ba801a851b0a3414f4a1d86921aba50dcd97071d285e13f82309427084c2f14a0f84260cf2505c2ad0661280e0bd821c93ff1f5c3db49fb852a0e8a255c471095602324fbc56f0bb127c613683391b0d27a6234872693cf0ecc20083e693bf351c22149db8af217824ebc53913a712e428e49cf8bf6116a4e4c4f90ac521a602f886902c927160a882e101c5270625c85310a3920f62f5883c937b01cc09d49b98046013a195c581065526d613382a893630efc1de8666935b0d5416a40cb8196307a4d5c46f07d1269e20383ec934705bc59b8cd50369261615882d49307103c02d492388f60fba48dc4630e4d0e761ce86ae9233007c1fa88ff8eda0132479c6f5091d23662f685e68b1b15b42c648d78122007c02548cd8652096403f8739119a001c10348cd8652053408c48ad84ce056c0bc48ab8be61aba453c15b1081229630f861d0af2179a307c60f0119228e2ca83e8913f0594448c06110d334ec391485d8f020f52422c47f0f7d210613a8c72907b15cc2f347058e0a1bb2418c8db091116462c8879c904b01fc08d48078e0a03323c1c09f004e1e0a3f3c2ad06591e0e11487828fcb11bc1f347e38ab205923f0c0e518f21b0a31cc63b0c721aba3efc5230a8d1f66041808107051f4637187cf8d9605923e5c54f098e05946cf80e48f9300540d747c78e4e33d23dfc2750c3d1ef606687b9847a1b0a3d9c09b04522b123d8c4c50b2a0fba0bec17d035d1ebe23e85408f5719b433483248f4b191c3aa47a38bde090a122c02700bd090612286ad04811e761d9840307a91e662f686ae8f2f0c9c1c4837c8f2b000c3c4cd5300951e162f782468e7b1cf4027478384061d04378805e8f030ee41db86668efb09d41c2477b812a00a41168d1a8ef30b4c3b7c04101b91db636f8d3b00c11a5604a8251005205bc11681b50e6234ec02f42f981ea1a52178c2f10cb20be23b5c1451a0d1d7604e88cc8eaf118c6f3475384a62a9a3a4c69b190d075e0a281d68e8b0514599473b828a283a39bc2571a691cce3ec87ce8e5f1f8c3a2472b8fa21caa382c7d10e091c9e3ef8c7e8d7f1f7c35f47198fbe1e0a38bc77b0ef11c563bd875c8e1f1dec3a4470d8f8e1ee237fc7c70f611bf63e387808df31f1c3d546478fca191a37bc7e50f651bd63b787948dc31e943df44b78f7a12da367c7bd0f391b2e3de87268d8f1f8436346c18fc21b02364c7e10ef9191e3e58646896f1e6425b46c78f2e12da006c6cf00191b0e365800c8d831b0c00646bf8d7e00321d0c09907411a5605d8cde8a5b11bc29642d98cda0b622f1c6970bc50cfe34d833e8a3f1a6428f45e78d2e179a290c6990a41148e34c85228a3b1a6428e45938cd6164a2f2c6970bc9178634b85e085af19b416b42db8cda0b6a16ac66d05a9165e334869486831a6c1a0433d8d360cf203ac42500e905fe336817e8a1b0eec63a4005800a275a285c005139d10a600289c0884f00144e443df88a21aba1d4c5f70d5d0e866d6804a86d715641fc8dfc865715fc00d42f584a6027c1c5828083cf150c2a284b90a4507863d2876c83a30ea435383a0819730041708bcc80eb002432f865306d6002403a88690a1901de3b7878880eb07c40fd800904ce1a6c1cb83831a86056c03b81d103da0b7403a80cb00ee002434d8267072e) (ReplayFast.packedGroup 6 0xcfa406c4e909b61394406493786960b0400d8823824e3212407c80f09c613ac49b480f901e137c411453f810a14fa160c2bf0582006a5efcbdf07162fba221c44308b5388622d80a90959387e13f838c9c3b05643ac4e1b819a334c0b24e198cd61a6c15f85770ccd14be340852e9bd32a341b78da904c607426b4c47d07cd1d66043815b0eb11dd633585f719c51d1e33e82b906960cf40c082fa84630d2c3a38775071a0d6419e813f03ee0174118494d92ae14944a64d098d36006c15f8d68859b37a41664b0d831a2c346848a678c86299a70bc5f5143915f6340857d0ccd22560c0833c9127224c2928894990b31f4642833e9c2b314c3444e118cfe199a707c09f1a1d36a66d4821c868b0d14046821d06e60cf2459c8b30a4a22d2706c6d50d1536f61c2833c8e6736f43998e099c122542705cb09193937566ea89089c1314944ae494b929614944a94da98aee36a26dec49f1b79191e15586468e6717cc399430985722a341b7867d0612060417946db86f62b72346c4df0db61a325b6cb6d1b1d37c60c68ccf8ada19bc62a47339b5a380439986b11be11cce4b98425111e10d41a5812b160a333c28f81f7095e199419f826d192202341bd896512f22524460856f13ee19c43994e078faa327c163864518a9380e15183a29c030d2c095851f0cc219943a48593089204ea6ffc68105ed37f60c6887190e2313a6f8c69b069604ac6f849ff93ee27fc627452f838e14ba6fac66f0d1537ce0c68d8f85560b1a667c34b1b1d0f061e08cce9be3147c32786ae9bdf0d1415c836f067d37ae13c824287870f0c2c14871855621c250ec69b143911b623684ac9b4f0d3c6d34de999421a3a221c44308da11726f3c0890709378e18282f09bc30d3c5384ddf802a005c111808b0885372604380891b91377608a8a0a9bb7005c00980dc9bb300540974dd58a4a242a165c2ab0595374e24e808c9b9f19a435986ae9b9b12ec00d47c18dee1f026e4c2230032110a6e3ccdd0885371626d84e512511cae39583929b83006c1608dbf897a199a58ecb1d170d29a63348a689b7b1adc2b34dbb8c921aba6d8c29b049536be6bf83a694e319a45384c979416325c0fc4dad80e60d5c095813a9b5717fc4b64da982f6164a6d3c29504953696022845c9a5734ac62747b787a606ac2c9473385561ccc3db4da387a611726d0c0590215367e5bb881f1b33136c4084d97852e092a6cac26f0c3921ce33988728233094c08c4ce38d36338a434c09310d11f2e0a487ca86d702741b5489f8126227a551c0a315450da604c83688f07093c3c14d618bde3582670c14f19c1025e04b80609233025c48c475781421d5a3a9c09f0ea534560ac8d1494eb0d5453a4d9384e62bba3bec15b0ef92b160488ac49b030acc6c04a338bd628ca11dc26d047530ae3598c2a8603035c1804b3d86422cf262bc26b18ad00f601e81ae9a4716e46914d91825614826c7c12b0a3e199463e4d8d88fe362e137808c9b1311ec26689e6846706341194d8785720bca6c0c347067935f6007801707a935ee07a8d1e95ef18ac57b868e9af30acc1a3833e85eb089c17a4d7788f209bc2ef861a8a8711fc0ad8542999b05cc6664d7597662e1a6b8c6750ce226625bbcbb316ee2ecc07b8b7a9adb1a0c17b4ac1803e2b02420c0a5108135ae66d80e89ad3199c3c08d658afa006a6b1c3b30fc9322e2d1871c830306046454ac181222b0268ac4771a2934d62f6857f08761782569c3570d6e34d230cc02115a5185e30b808b0c313586109824289bb1374271895a883700e420d805a997719bc2b68cbb0d15357e353813e913f009c44f43338daa1a3a11dc333047535160a2809f1c091dee2af86ae8e57365c347422d8b861af20c7c22d02de09443bd8d4507121bb43958d5d031e06d416182dd064929761a58a5c9a6f094404d8d369ab709fc1c94d5982a2347a6abc34b02710e860a283a08a33146422c4d4b828a1f423c4c7890e49351e013809300c11c1601380930e090f7e2af83de8fa302643e84d4385c21cea3e8c0f50fa10e7e3ed868e873b0e7c1ce46d38da612326a0c1fd189134f635d85649a7305cc30347d18fa2012a694c2571a5134de0a88dd69a6b17d43574d318ce6142e6a48c9480eb01d42854d2f82560ae419f4d2b8faa327c64a4d278b6a0f52323c6890c8e1f4a68fc25d1bad347635c8cb49a37007c67c4d19887a178268ac5190a8534462fd807308b9343e0b78cea9a1b0d2c1c14b2782962c9a685c56d0b11307e60f868e9a1306342c7470580c21c140664d07966e1b740d987268f4b1e941634cff94ce29ea67ec9f5050533ee36483c699eb2e1c07b8b76976f03bc5bb4bb3976e03d407d8bb2976f2edc0788bc095170d5c5454cf1869604ac09c4a6594ca0b52675c2510c0d339e0b7825f036d2bc601980a500b51c7623e83e882330ca4114871d023200040038af08e3b1c7438d87410dde369c001805e99c70d2c3574ce18a2a047a578c24f15e1337e0a9874c99bb12ec667c3c30ccd333612b81bc999705440754cc9886a275a662c357027604fc05e812e99831bdc3aa4a8d868a2a3265fc6b7197b127c2b44cbb8faa1ea42c44cb58d360d143574caf8d06199a656c67d061a165a64ec56f0b110c061808a98993310f422d4a5f94be0b22643c6a5086e))) (q (q (ReplayFast.packedGroup 6 0x1a8c6e38458868b208c1a580c50d36373c35984f1099232cc59e8e310aca15a409185350942114409f80dd00220d141b88daf0679132606286b30cf613c434d834b1156373c3348517067e0cf40918e2f0aca15a429a8481094208cc2288d7f042a04fc26484bb126e010442d84d3122e39745ef4517818a1acc278834b0d3622ac1ac85690902216c269c9770eee245a264c66709a6167c4d544c3818a0c6461544b185fe0b52184c30912f10c6e1a58e1c8613031418d83091c9e25cc4a8885b1292230425886790f4a31c4447431b9c9225cc062834b0d36373c71e86b3115619a448b885b129225dc13f84b10636230433e874706f20dec2618233022a159c2938e5d16c21e9c3d687a90f3e1c3c3e1851716d2311218dc34b0cf21e94447831b1042038472d8b610f4e1e6c2644e5b8312396a724c0c506961a6c6e789511c7b0d2c0958e49067e0de41bd88c49c630314359834b0d36373c718813b1c7a114427d85689cbb06240c6888f1cb70c6416a4e2f8d6613dc5a14c718d660d2c6384e03810a151a462c34b018a04ac648808d086a14cc6c8487189320a72119c4a109260232062c233018912be26d893e84672574717812b095e199429182331c0621c427488c51041396635c8293075521c615c885b031a21c44604e03895e0acc4474a6794ce162a6e2c67f0cce35962bd8d64960b15f400d45398ce614e2257c4af12b90e7e1cf858a945b1ae470147a5831a15bc3d249ff89b6212a42fc1950346006a257c4af1c5d14e67268189190112be4b9856f10be08cc1a5812b1bde31f43a48c851182060429c8a2d129212bc26d86471902223a42fce2f04660d2c0958c7d190a06140c0833f0e9227fc460837b1922217a4ffc973069604ac63e81f705ba29bc3ac8b050a42252421284db13fd14e61a5812b18fa061419f8373160a14e46548dc49caf0c745154a8d951a0bf40c08e28846708cc4bc4e558c86319a729c7190dd10e7e37c839e9c7f38fc34746478ce6191a728c18d0ce23152726c6891c7f314c5b04e2b8be6338a6c3c42513ed225615c88951b0d1e9615587a490470d2c00a88229b47074c17b4233846625724c0c06f027d2316095834b08723934160485f9c7e37121a0ce2b131908ce71782330682217c062c0c512c9217e6d1823306123944292885f118a06341558cff0b762602728c233145a1994727c34b025631f419f837319522b7471fc43508f636426d1c88f04660d2c718812b1c5d0d0635a834b02562c1429c853b195202341b883411afe0c7c1d14cb38d6a0d2c1598c71862a32cc16a47c980821f22191c4f506452ce613f8da2909b14944264233846638ba3ddc56f0bad08ce0958669069608cc33d84b90a4610e43dd82c100de04ea3ddc69b16723212119c12b069628b432b866518fa060463882330eb229bc18782f684670d2c0958a2d0cca31c418d8c7d03ee031409d805d12e625940958521084a27dc3dd870f111e08cc42d4c71869604ac5168665190a00443a484c11c7e31c2726c0d500de04f2724c12b06963922516c12b0696148c51684350eb21512725c12b06960acc724ca6f0eb21484225813a9c8f0aac722c18d18cd06e60dc862a8eef09fc62587770719390e008801501b9374e2488dd289871a6c6428c7d002a130a720c9b107dd130e00c84c3167538fe18c817e9c630acc18a8e309c7b04e409d8e3b8076037271cc0850a8938de27389328eef1b5c3bb4cab85660c4e18b8a74845b0c4c53a40c58b8a03141598cab045938d625d86669c6704c416c422d8b8a08b2718c74905a938be292895094df31f4537833e9c5b09fc3144e2b8bfe262a713c2630679389608a81389c030c740894da382c20e4a68ec27f1c192bfe1e68592857f2bfc34540c58b8e08b47008ca90cd617dc68e80c51c122c1425c8cc90a76148c25684391b460afc1b8808c9b4717dc0378da29c3317dc009806f07a6110a700c12b1c1137a64ae84e5126936a60f281d09103220448542bf86960cfc15f893698e303746ab488d911a220c272887a9103139448240c5818a22041a5812b0eb211ec2a248818bee38046c8477588ee15121ccc525110103161cc83cd0eea03146388da8929f14944a74da987a60f3471240c587321dd40624d0985820cf2062c34b07a60f3409c80c5024e36a42d38d089b8b061c10a808c9a1319ac6844da98d0a386449b44d989b2203440f882989ba251a3bac22d0e672a340c083051c5115d626c8dc512f1136649e895b09be24aa116c22d0ee90e662e3853d0e6637a44148399101a251c26c8932873314f43998de90732005c2fb85750b26004c0f481eb01ba389a6cfc6730cde232a1ccc8290a7a1ccc6f487750d7a17dc1a5844300de2bc46d489370582005419e80dd0732367c2fb844300de14f439989371b520d2c16087750d7a0cf41cc8de9002a03745788e27905213f46ba8525102520a629e87331bd217dc7138017002615d406e859303d207ac4144e2986de0bc2414c4fd1052203c4ad48299aea20a2713c5f7088601bc49b8577032e164a6d4cda9042a24da6f4c4fd0bee37a42ba859303d207ac0884de98eea1af41a580c50bee110c6f4806f1c4b24dc70c85b50d09031606284c28e6717dc1a5866b0d361ccc31c84549c4715c42ff85d69bd30c1c6f44bef8582) (ReplayFast.packedGroup 6 0x11d41dd83ee9c0f17ac73146bf95e207d2171cced05c612cc35f4a679c0e19045334e079c0e1a2a67ec09b19fa013a72bc3511cad39de230848a9ceb01140d742e7856e006c06882d685c70b8c173815101c929a634c8a689ce7199432c84d49ce31fa455ac4e9109d1e863368ab48a5714ac08d8d030f4139be34b85ed14e139b61bb81d09ccf0d347334e6b88821472734c30703a1399e17e8984842f01145dc420b842e082c0624ded814637b210fc0b70286046a0c2c21f043606142f04e658a9e05241b4470380421c0a6cac5df1b29398e2b985e29cc330141708c229cbf026c027435d86ba0e3272ec18d14f5355604c81631aaa013272dc2af06b60b8a507c349141d284e2f78a12954709545514e5581de39524e7c073139d1b6e1aa86da8b330d342cc4e3d8d76159a3dbc5fb0f6d21060ad88409ac30d246b04c998bda3262122c093048936fe1a38dbe861f19f4359830f1c79063e048818e900f03cc4034e55828a2df2728c3f5004a0132727c7350dc6012c00181b69c970a6c145808c9c93140c5964e47806a016a539c35314e538f627d859698bb17ec62e4a1b94361a2a497c92f09ca255a6d8c0671b6138de46289c89c6b0d445154119812a04626b8c1c1030d33061a8813e93af147429189d702b202323b7c13f027602f43b74cb380860372493ccb3124d2fbe00d812717dd2f7e15c8d6c976f1a0c71a431b9ae20c6a0d6c1ad17bd2d8e2b88b62956b0ac455a4bb38c2237e431f422f83fa08ba5b8cbb316f62edc5b845d79982175a719c69b06962932718c227071937666ec821a9c5f303c60b8229175d34160ad833e995f1a644628cae885310a468280089c3b2d642908e0388e215121bdc12906f537f6131821e995f12e46574df984c609a42f14dc784c6086a04bc02b012d36fe15982d699cb055c0974bc3827604fc67280bd1ace010c0048bb9876a006a5dacb4311c52dce5bc8bb916e603d45da4b7d816a03925bccb7d16f203ec5e14b7d81de03c45be4daf84da088a672c019002a1a640978ce5011237e40044d9b8102380a5efc35517bd1dd63ba85229b0f04c4089462184ea1882548c47b07d121b6548886c9967240c1ad88d2995b10e422a4c71824a147a630cbd1170e305c602873b17d12f7e63082b717bd311634088c50ccd2f7e06982d696d302d40a28e04901f0ecc15b480d901a203a5a1c4e511b92c3660d8bf7044e304a548c99d03fa240a4e4c6831b7d25ee2f38611043524ae069801a856f0ad415b801a918b0aec15e801a912b202c274892a9113207c71b895a910304a429145178a2e2452438c683097a0af433348559bd225e240dc8ef03f2223a401c07308b11f5e5c38ac1175d1b6e06b82da89a7220448a44c99846305c1c58be889870d6c40140bf817e03043334477817a04ea1bdc4c10a3d0c6e337897a842b08c410a80c509ae1aec2b2831b0ad20d2c1bd83a7051e08fa1bdc371046508564b984c308ee08c436d885b09ae08542b7888f031a395462a42158d0608541a582b9018a1a6c17f837a88ef08c426b84c3042a0314264889510aa134c4b8881b0fae126443889c90d4a0c6c2a3847708aa0f145868888912b08c426184c90db6216c2b7888f1ca2252236dc4d312f1085615c80c5069604ac10a8c9118fa0cfc24986da89930c04264879b9042138c4a44517920e138c4024215869604ac63e8c850a2e085446244d38462135c3cd84c28993135c06284d312f10dee16a82d7112a1d241bd837902621322269c6b31521130e42d84c309a52a363f684eb10f51e9642484eb0fd1130e15984c304621e941898a03926a250e27588208f4b031411884c30f4a0acc1a584d70932158c277831b0d4a29bc4b988c1093219cc2b78c551c1606241e282d9026211723d2c0c50566135c3d28499062624de49b8935102313ac408493789be24d2455c84b09c61fa240dc94309c6206a411c84b09be21223ebc92f09be250a3acc90509be241a28bc0c506961d642b144c390b6130c269c4d312e5130e11887d709860acc26b85170626138228bc0c50f4a124c159866d06961a6c6e786b31c96145c2b281230a8d13864a3881f09c224ca3ebc23109ae031424c87a50987130c4bc47a5856603141a585690ac61a9418d8a6f0256151c04584770f4a38cc22c47a5870a280c6c045d983ee1762264c23309911e7e31286d28f3703143598cac8bb310942ec4733810602041c24517818a0d2c34d8a6f0eb2145a2eac1c105ed14e61d983ea861315bc2ea423192e608c415c82b30f360c22118c2310a720c24399879b90b623046fe888e8b330c44515453984620c245468539118108c6184823105660ae42cc879a8cf303845e8459984620c241598678846325cc118874710b61664184479b911221546fe88ba8e8f031436ac6b70cda38aa118c309046225cc33cc85b0b3315bc447818d073d08c611883088963217c16a423192e6216c2b7834b04620e7c0c484b08463245c4bb88c104fe0d2c3398c4f0b32382c57b87d50fae0d641e284810f6a08c419f833d026207dc6c384568b331b5462745178b3204ea252c4f909490c2628b830889df13bc5a145998d5e149e22885668a2f25cc15c82b309a6216a278c5ff0b31134e4478e4711810d166cd848c86130c241a289788993158c2b485350d4a)) (q (ReplayFast.packedGroup 6 0x2bd46eb49ab839e2e6a4b5c1dd173516860f98b9a8b3b16842ce495b8806322a44ac35700ce04fa444c889112a13ac27288148beb13a44a945878bea0a642c34809924223ec1ad88ca899f232448f835b11f1132e26784cb0ccd130e3fd84c31011255e5f48b7b01f22f024aac0991aa10d0e1a48342928f39c442c472d81ea03a211ec23d0e59250673b85d30f1a24e4216471b829631e438d86cb19d124ce01f8eb086870d0c0ab833c925f02b47234929918223bc1ad8916915f09fc3b848ab989e324c62448198af22362405c5fb14391fa60788bbc8f771ae45224773927210aa367ca6b13561162363c19d0db5191670a8c9c8c3310d4299851c8b0f0d4c0ce82428a2f1a8c279856889db19a44ba44e78cd619a40e385ce872702d40a980e4858f027404d8b0e82eb05bc0ba82c685c719cc0bbcd491b1d044e32282c681e704ac6f7401d8cda223c08980f3003a19ac35586690d520b8c40b881f09ca202c2de88191d4e333c0bb87e885c703cc07e80ff09d22a24334866b12c6044c35586a903e607a44d9818d1b062162089c0f3003a19ac33486a904f2044c17180fd09ce13a4499896312ea16f44b5856d09da216414a8915072606e43b984810f5216240398ca489db063453d87a90f86154c31542e3803a03cc089866b0cd2205c40f881d09ca202c2de881904f23a9c6fa87e90fb61f7414a86d70e2e201431585590725044e33586690532044c40b881f1d4e1fa2089c66909ce13a42e5893281e70074335866901e620544ad895301fa13ac44a85bd12aa044c13c8df50faa1f743d487170726242c14a8e5d1ce1044e079801d0cd2256c40a84eb112a16f44aa866b12a637d475387d5156a03243d4866b12a61aac354807318ea04f412581f7022a062464b8b6111c6084c4ab40f3803a044c410801d019203cc07e80ff05c62bc44d742e38cd219b466084ed05ba0b8a276c4ed03e626a2276c9c313fa07c40f581df16062abc34a8acc85c70c9452141778312360a089c01d104203f40898177058b16f44a04177803a19a44a3866b127e3a9c4558df50fba1c5c0bb8279052a0e4c28b41778cd624fc3348947199e062400e8ea711561aac3548d828227135c2e5866b0cd216f44bb896512da3abc4bc8ccf1d4e062442d866f0d561aa4144824303ee083415f897280a3063467f401d803a0c7435586a300a207c41d5405189ae0324700401d803a3afc02a8eb1003a07cc3348ebf197a0074028866b0b9e07ac0ef81f1155e00b42ca8b2307e62ca45668b0302de09440db8731198e34ec0ed89fd088e2c941d7800d016a290a028c01d00a207cc5914051803a3afc65e80ed0cd61944334866d125224cc43d892d14ce062c2c382c503e6173c0ef81f10b2a2b346b68b03115e094433981b70d161cc439a87d50d9e1f34276852501720ec4363401d81da3b0c65e8ebf003a044c76281770c32014437186cf0dba3404185866b0d5619a4354866d0b9e07740f481ef0b2a2d1c499887b120a24b445784ed0ce60aac2a4868b14ce3a9c3ea87d30fba062c2c388490eca1ed43af8717048637ac0fb8b431ac224bc3dd87cd19ce02e41714b478b2a2b5455b85a31d9a39f230cc3f707f22d1a0bbcebf1d86044c7628cbd01da19ac334817707ee173c2d485a303d207bc2ca8ad5169a2adc5858ce719aa18620bbc0ed1d8632f475f801d00a21b8c36786dd1a0211bc089866b0d5619a435485cf0b52168c0f481ef0b2a05dc5648931120a13b413f85491d5505de33586691d9a06dc0dd817702de24cc5e6892c9d9b097c1288b1a9d9705bc764c251036d3b1e69d8d469d8b03243558eb1007e04fa089c0c909ae044a761cebf1d823b0c4e189cb136632f433586690b9e165400e80ed03ba07bc4db89bf04a205bc0db87310e6a34ec3678ec507e6274476381db13413b1e22389cd075e1b0405a89a89d8b19ac33485cf0b4627744df86ab0d5219b44988929126621ec49684ed0c4a0f94753854913a23aae4248eab09593b0e76089b3197a3afc33586690b9e16544e181dd03de26dc4df825102de06dc3988d3b03b6268401f879c9d8307a44e1401d8cd60074010802f0f3a272a75fc05909ae03240854ebd839607d275dc15116f93ae604e8e508a6f1a8c29b85649d6b1a8c0ad8564997b3ad426b86a319793ad62e58eb4943719cc50d4eb7821607cc0864eb58cd22152759c03908613ac633584309d5f1a8c2b285690a6e125a756c68105f50afe2b885ff057d27ee18f89fa9bd70d6c624838d03ee37aa755c06704953aa6266850c9d4f06345334ea581362cda71bce3700353a8e21e8d909a0b05646824bc58296050c0a78bc49d4315440b34e9f803200441a58d0893eb27d459b4e9d8d321aba70dc0b5028a386a74dc6331aed37b62328dec9d331cc469d81da9d2f0bfc4c24e95893e1152749c25d03753a46048804e99eb11bc1f6477198920d6c3b84bc984ea18725c0ccf5020203d45e84b7596ea040407a8bc896eb2dd407b8b809d1f02ec0724e8d8176046a3c4cb3b043505ae3c4816a9aab051407a8d5493eb27d41404e8b87fe358a744c01f00993a1e157832e9d0b340c3914e838be617b45584de5828a37940714e8181de2e6a73fc5951cfb05bc0db4e7b86ae17bc6e74e798d6615a23f1c0a10fc5037601a80dc9cc7) (ReplayFast.packedGroup 6 0xfa41f884c5171a02cc0deccd701c903ae00b80e10b61039e17c8b8d02a6118c00b80e107de13145c6828d0166381400b80e1152a0fa2070cb8d051a02cc007808508be11ec2378ba71746054c17c80e11c0a03b454a805b01c739c45b740e188de2e8c17c8b8d08be11ec5d38153051a1c9c36e80c3002e131407084c707d62e94200840f173e39445b740c3971a0a3405980170186117c23d846f174e2e8c0a982f91a4a13142638ba501c610341f540e3818611ec5d38b8d08be054c2378ba305f20a343a68cc70b2a16a40dd8b948187360c0de8b99002e038c1f384bd098a0fa45c680b301ce13345d3815301d631e47388dd70b2a2e3414689e313c2393c5ca85ad0b5e030c5d48b8f08d62c9a073c1bd1732375c00b80e307d216541f384bd18f60a3426a8af501ce081663c8e4f03db16a45ca41bd837a2e8c00b80e307d20f9c0838205015e08fc0f68d7f0a6106f600b80e307d216541f3828d05f21ec45d384cd174a16845b78ae501ce2bd41fc8b990e2231e41328cc70dc62e54026800303792b9600b80e307ce1ec45d384cd174a039c63c8af507f21b8c14d47b185f2005c07183e7098a2e3414680b302a6118c69240e387e2038c63c86e30b422dbc5728b9504ca2e643d8829b9bae014a132c10713c62784102826516ba08fc38d829b17452b962d08b6f01c631e43718711198e0fc41468aef15ca2e6403c820495cb0fc41468ae5009d2bbe72f8ae5800606d2071ca4501c52b2e2048ba281cf2e3405984c5099a2bd407340e3971a02cc0718a958b422dbc3d8c40d15e908165c6828d0166005c102826504ce098c5ca8b9d172e05443d88d2d05f22e8c20483e707d213142ca8ccb19b63332102cb8d051a02cc083808d040a023c5b78b9101ea05146684a45971a176e0a28b90853711845d48ba10b5e176c14d47b19a26357407587b11999272623d8475174e14545d047df85c206d22d8c41107d116b62d685b10ccd0a3612689c9175200541468aef051a07545cc82531489176e00b80151b2616bc2ed82bd0fbd272666a828c8fbf272467f47cb8bda276a14dc2a50c350a361268015020e2e5412f825104ae2ea45cc8b970f96023414d821d051a2ac214dcb9504ae2e5c12e8b9d05360ce400b800f05821f2c12f8ba9020e2a545d387df097a031a3efc7df0982151a54acb9504ae2e5c12f8ba90bbe2e842e8825d173a0a6c19c8b8f064e01f4059851519c21c7c03b842e85372e541288b99020e09343e5825d173a023412b8b97002a323414d8a288f972e5412f847d17511c6e2328469174636cc5d0438188ca098469641ed84d235ca0d9c09902020132083cd83020e0fc470a8ba305f225ac5ca808907f20fd45d28b9f14a2279c6c485950b4613145d38ba9171a39dc4fa825f19722c9c5ce8157171d041e70a8ba305f2041c2318ba7036637bc5b741b39c2a2e8c08384611742118c5d381b3174a103c75441b392d62e5470a8ba3020e118c5d3815b173a2e341708b9102b22b2c17c855901ee2b946f241079c2a2e8c17c81b317221c6c5b78381173a055c0ad8b8d15962e9c0f681070f962e92083c71b16de041c38d8b6f081e38545d182f9036625ac5ca814101022c445c98d0f152907b670a8ba305f225ac5ca8141010203b407b8e81174a103c58881ed1726343c5cc43819c2a2e8c17c81b307022e326fbc01300b52b961c58a94870325ac5ca8e1517460be40a0825d07011c6e5c88e1517460be40d9896b172a05046f78dcb174e09745ce815713ea2e345c78acb00a61c6c37142f9813a360a0d9c59503662dbc2088e1501120fa45358ae4836716540a08089036637dc1f483b31cba2e7a0d9c96b172a09740d98b9d13ea335c17c4df78b2a02242068df714a22e7a6fbc0251bed39760128cb080c7018c2564e159b0625ac5ca81411cba2e740ab815b13ea2e445c68acb174e02642048e771c2a31e43a28b9b098a07bc6b18b99173e09440128cf89c2b39745ce815b174e27d45c88099081239dc0a086e3166e2e4c70a83609cef11ac2338ba91cee2e8270ac96b172a094470a4e778776322a72ecb8d1cba39c607a8b909cbb25ac5ca82e104ba2e4404c8d4313462e4c70ac1e51731380631b84ac99af335c0294df795ea37da6facb3b044537be4b58b950282056c5c68b9d1af735ec5c84dd78136360a17cc15717220be45c64a45948a2e726c1c5a116dd27d64fa8b909aa307745ca4d4988d611942348ba717462e842038ea899ab095466a42f985f22e3a0eac1d5173533fe23e83ee99d311841d7842c99ab07645cc4cbd973218360f78b9a84d72ea431284650146165412684c5171a054465c8b9504d62e5c59986e10c1932e60a882e11a5a34946ae8007037916de0b98cea8a632ea4041846508d611a45d18ba7174213345d285310af22b62298c3e1190614c463585b710a932961cb877c93eb03d45c64797849e089c4fa87970401325e08080528fbf056c2ef87de990b2e6c0e78b92979b001c0db4bc19aee3a6c31880b0977b11842328ba11752168c7314b7b88121f925a3c1b519aa014a55cc78115712d0e00381b4956b02740274a95973207b45cd4a4585d62e6a083c10717351cde113873684770944303874d1a1e32e40b681730dc22e4c1128b970c1208ec54a8c8d0ba20cd46424a1d971a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133457a411f971a001c2d08b6f174602bc5c8873b1731045e16e807b171a001c04785a116de26ac5c9810b17462e4407a8b370dba33b407484c50a59042e2d08b6f08c611945d38ba90b5e073a070cba901c22e9a061c0c300f1039e0b8879681872e342d08b6f022e1b8c36580c307122e44071c14512a9030e2d08b6f020e042c5c9816f000e023c04180e7022e1b7468081b505ba038c39c80c317321e5c5cb81b7171a0df4683814b171d045e0858b930b422dbc0118b8d000e023c738804a821707a45cd40c3971a001c5c88145015e2e8c04780850b422dbc3938cf90dba000401280c31c0a2e7c5d284c513cd03ae2d08b6f004a001c04785a116de27d402540e780f22e345ce8151000e023c2d08d7b16dd038e5c685a101c5030e1fc8c96801f136c4834007948a003c5d180c3197a25ac5ca82510b422dbc6eb8007173e00941fa8cb0800f030c65e896b172a09446eb83b31a5a03ac5cb800f174632f408380e7000e0fa456e808d07ce2e74137826a800f357465e8dd7018625ac5ca825108ea2e846db8d0308f62e9c590874b001e2e8c23e8ba90c4a0a1c1c4808b01d62e5c083810b173a0e1451482dd064e0ce40da8b8f000e272408f410b997a25ac5ca82511bae11d45d0847b174e2c843a5800f174611f45d486250ea62e42075c00f1746030c65e896b172a09442d08b6f1bae34e45998d2d0b2a1b846a980df173e0ecc0738a6b0e3a2e845d485d30c4a182a073c5a116de32f40078ba31aa6037c5cf83f108020a3206fc02507ea2ad2007c0eb08de16845b78cbd12d62e546eb810701ce08fc56e8b97001e16546328b9f004a042c3c38d531aba012c06f836482171024237800f0b2a0fa41d6823b17422ea408380e7047e2b745cb85d3018610b2007c23b17422ea4237810701ce08fc56e8b970ba625ac5ca8173018632f4128800f1a521cc46998939040e0c9c2178509022e042a073c46f018632f44b58b9504a2375c08382e91a720a6c07342e9997a25ac5ca82511bae16845b780c30b2a31945cf802513ea33e214dc0c3197a25ac5ca82511bae0a6c52a423f85d22e7211dc23b0b2a102411f8b9d0a1a030c65e8dd712d62e5412884c519722e3211fc46f018616845b78cbd12d62e546eb810715ba2e5c2048a6b0b2a111469485b7173e340401286dd1cbe0fdc5d28ea9171a054c5d340c381862e8c17682f9175211a45d0823b881229aa061c23f174e32f44b58b9504a2375c2d08b6f018608ec5ce8465114e2ea217cc10705da2ea42348ba11a2e117c65e896b172a09446eb85a116de030c11d8b9d15ba14c4204850c85db08fc5d38cbd12d62e541288dd70b422dbc061823b114e2e7211fccbd12d62e541288dd70b422dbc061823b173a041c231846b08ce2e8c5d48ba104ea345a061cb8d197a16845b781071a922ea411f8ba708c6119c5d18ba11a2e030c5c8423f9a922ea46c484cd173e08fc5d1840705d7168c58c423f8b422dbc012807b197a25ac5ca846107ea2ad45d086dd047e398a06fc0df17190a6e1708b8c83ab095469641cf83aa0bac5d283f908f6041c5cc8b8d15ea0a6c6a982ed039e0232176c2f904e209cc5ce8ba902a20e02175c40d153d073e1cb84d717322e6c57a81cf17190ba60a38b90839f1b7439c82eb173a073c5c986e50da233b404289e313c205441f782dd05da0ba407484c51c810fbe6238b9705ea2e42175c083039e2e4c047810705d6072c623816d0f2e2e5a1cbcc850046023c027428d9bae354c57a8052847f09446eb872708ca168c5d4423b971a054450e42058ae6164a075c4730c6218345cc8dd717362e4411f8083015a2dbc0ee8b9504a207a45c9828d174a040410285a300a6186c36e86e30ba21ce43658aad04762e5c5ce8bc1108a2e840758ba6851b020c3188473083a1a4c132c5a314a2322c30d85cf077e17ac2c9423f973635443068b9917362e446eb8631020e09440f981e916de2e4c0b78265174a04044d18b3705ba1b7437187391a021b2c0db823f047616545ce88450f2e2e9c5cb80eb1aee2e82132c023172218c4239841d095a15242ad8ba702921f445c6423b820208ea11fcdd704ea2e7411dc147071615540b4420587ee2e7c2d18a5083db0ecc4ad41798bde092a085c12f171d03ae0a48b2081cb0e2c0b440e1820e0384134817881c32e445b78b990186117c083808d01c22e5407284ab0b4a187a072cb9116de030c22f81070a8a16bc266861f174a042c25485c91111038639d8d4305ba2e74660877c818709cc13a8b951a862e7203cc96b1729003e07081ed171a176c5c680c305c22e7414680e10b2a01e407582dd020e2e6c0078b99072e0e12007cb8d0b422dbc03c80e10b2a0a3405980171bae003c23e8b9101ea393c63c80e5098a0f9c1f88dca801f0a346eb807901c216545c680c305c22e740758ba9047603842d3859f1752030c16e8017001e005408389e313c218945d18b7b1b820e1a075c26704da2e645cb8dd71a7101e66c18b8d1ce203ac03c807b08be03842ca8b8d051a02cc00b805307e20f9c262820501c903ae03d8b8d01661b7467680e5098a03ac5de8ba281d7005c22f80b300f62e3436e8ced01ca131420483e681cf2e7456e8b9681c3005c07083e915962e342ed801701c20fbc0738ba7099a03ac5b78af505f2) (ReplayFast.packedGroup 6 0xeaa3ddc5f30f752e762ff8e2c97370d2c6974b999a021b7472f4b9783d22e560f78b7697270d6c7188c48971f19bc5c74b9185322dda5c7c5ff0fb12e362fe8e2c97131f5464f8b81808232525bdc27916ef0d5c03985fb04952dbe0828a8a96bb39845e84b518a5a198451747898cce0cec3c449e184da27825a1c08b070d120e30084830c4d27fe4ff884e8e1f1a8c35583aa845f1c3c1174b3388ca11ac2348c42918719c44614365976e38da14dc36505352c9e26084bf00352c160a28bc502a62f5a247c4650c4a123a57dc573145b28b436242bf8cde0afa12bc66f0fb1080e628897482e705cc12b8202880310045354af58bde160410885e2837b03e40de47e98fd22e0a579c34904261e12577c35318c51d2e078874a95d3315c66182f2818f13040634ae582a20b846b587de9597020404484ac956b2a446374a6f86fe0b045374aa7879632b254cc0210132374254ac0af09592a0e17f8a9894db08442c08d70830f08440c34a59887a1f2a52aca0b19261a22522c673055e328a516c61513b516460228590944f064c0cf801a943b1d9419849fb86b63a1a4fac2ad18cd27b605a870484b3097412c8bf893c70a244f649e18cb2194432f86651be9230e33988c292fb050c4be4829854a20a23efc25d0fbd1cb60a2872c93af0d3c4fd46a186a236c20a6c69b0d4104660a681189237193448d471b815e1c6a083c103020d03ae05780ea8d8f0c5c36349c98be63a524e2c6971cf514de27985369357024474449a3803e3a4223cc4791b290c6e343831a897b107c25e4807816a201a4cfc34b17dd267625c89d685ef0af417b497b8bd225ea350c6a117850dae080836a926f17a45d944e1926e13822bec2bb0af926162868d6308b1179e2f085e708fa362a4bec09302c925ae0a58e8e92b715a44abc6a508a925566898d5d1686271244ac1510e990ce619c8081010633946ec80bd112924f60ab8adc87370e541cd86ae812b0254553491b8caa198c32d85ac89571ad425548a584f2120431548299016031240ac3510a85204635d835115060a32401c49908a91f6657d868a8fa3032471247b1838e378a33cc76f0495138e271867887f7121c1fd47a19332267c2ff899c8f2f2fac5ea80f517111e1e2fb8439079a116a3a5c0911a351c6e2398e008a7714ec63846c58bce1784316c26f0c3d188626f88108b2f010c1ea45198432061a28bcbe1178e03d45bf430386062612255c34d062a0b5432c8596854b17b467142058bd60812089c18d0f52327c089858a8527075c3308a3c839313d45a040b188fe09d40ad871b03920d4409f80bd114e0a9433686a30a2e0a4c72c8519095615a4058810501b9146623f827502b61c6c0e483510a2e39646b7812b0d89145e15286a30d5219b4453827502b61c6c0e48351027e02f423f85190a2e3454452845b08b227c465980af060e0eaa28bc66b0d461aa4336823309de145c381845c8a33056c1038d9b046614622a1c2a107550a9613a815b0e3607241a8813f1ace0a9435c862c854b168c42241c984ea056c38d83830256150c23f8547069604fc09381c9108a188435b84ab07de17a43368517196611720e4c8a71d0609d40ad871b070604ac2a1877d08fe151c1a5813f0672049c15c82a50af2179c119845d00862ee40e4818717be0c2c3bc4739828a0592152c27502b61c6c1c1812b0a861a6c1a588a708fe151c09f812717922934255866d0a2e037415280b08e3704ec5aa8d0c874303d41d040e188d20382388c3551b9d1c0e0218ddb07a91ab64d883e68d27036c0698d648c6f00fc42e461b8d7632d207ec0fd0fc6334c570460f816e1c0a306c46715e5182e1288cf8838307046b645db83fa388a060c0c11b9916de18581c506ea0bc22d8c2b10f422c122d7c29f035208ea2d6c9b107d5168635b83ee806f19fc0e382f705e22f7c332865f0ca2198c26a87d908f6056c1f1808d188a099c02a803703e914c62f38449049114b62f68d1889bb006410d822104de34d225ec103125d12a618b86da88eb17bc1098349049110be2f98a4c87df1a5c53643978c22183a1c0c353056e0b62087c34d14b101060648a8a806f010401b810e86fb0d4c0ce8e9686cb137441484e912790be635286ad07450bd624c845c85db14a44be429b8536207a174cb771ae90a6e6cc8814851b1aec5a8426b945a173a134c2571a7108fe5c08956847717e42c9420782b615120ebc43d11b107562f685fb0189073e2fd8802823f0d445134117813e0752085c2e103ae336c7494107806a260a075c2690c6e0aa2073c0a1123503861d78ae88187185c30f84790bcd01e621b87ca800f01e45cd800704a207bc5cc4007818616840858007016203845d08b91171a2dbc0738b9501d61b746768d010812143453584c50b2a2f343a240e1971a1684234846701c103ae5c880e7172a2e342d08b6f01ea042c00380b1011e012c075840900022e7c6328d630b2a13147278c790e89039e6428b8d0b422dbc07a810b1732045c003808f0106041c59b86dd0dca1ce4368811f172e0bd40738b9c823f045c2d48c468217045c061807b171a001c04780830b422dbc08380af0e362e8c5c88ba908c6042c07a8ba7172a2e6c6528d1f1739045e06182dd022e2e5408f8463174e01ec5c68007011e16845b78bbd19b2)) (q (ReplayFast.packedGroup 6 0x3c1d888af06622432457c90d0ce61a243ea87b5193e243c10047cd8192035c69588768f7319cc198c6890faa1ea419843b1876225ca287c0c90a150ec646088210a1e13ac49a85c70a1e0ec448b88af11de08544b240b98ce61a2c3ea8c9f192a0b8c15580b88763208428784eb0762171c49a43b192ca19cc42f40b9805a1a2c3ea856f1c16062c3e680b907621ee4570485f8d161f543da885e915f19cc34587d30ebe0abc1ad82e501ee286a42fc56f1c16217c62a436386c61f1a452c12717aa29ba44ccd111772073a425c8a516ed1d061e280c914bd143e28788c08b370314474450f92e6143c33987410d121f6c36b89170b36030444c884b0e8225da44cc1a506aa19cc34487dd0e2e1f543b285f91bd625dc45786bf11f5166e48b87410a1e166c2da86730d121f6c36b89771097216c5ce896c8b371a1c19286730e821a243ed86ff0faa327c28781a10b6a171c5c08673113a166c44c4843876606b23a0c5c30a1d176646a81fd1085143e4b2850f189e1f543b282e68a23214c6a088e68a1f21244b244b78bb23272184c3d9056d00366f9800c840324344218df310ed0036018856f192a062c32383b1017200343618741096e143c288830913ee27ec12d8200909319cc46148399d4e20e2346c9770ae315c45ce85ff10921a3442542e784620b9a487ce4d0ade217c32244f1921e13c448949418cda2932461c8c30d1117661e285d88d7f0afc5de8b8e8b3715c415f85ff171e07dc2cd8279048206c435f49098d321e62247c0a3091d19d60508674920b1ad44eb4335866a2782305c4611281063e00f818e8b63026c305452b8cda16c2132c47d04c905ae04c816a829f053c29548078042201a307c0ff0c1d039e0a480e691ef097465c467582923a82278c67509e106b60d68d0c91871f543da87a90ade32745b0885f878a06242eccba70bb2273a310c6b71c2d0d261a48620900b20142758904856b049c42f40c18182067415a88af972a05fa42bc5fb00d6365a310c3431b790ad6060819d172a067453982b5101909261258621049120365d38b770c430a2411140c18b6a16e406044e387a2011e0378046894f031462884a6895307945cf40c1818225da253c913117a25bc42b8cd911d5043e275881c818f043c49a40c181820ac434082ff094d03062de89350182031c461810f0d121f543d4896512e60cc65e084a8821f137c4a440c7818216f4063810f126a1884289410f8d0e24d42818621170623da063c0c10b7a1a1c4068505018a23dc18888c11292138c41040c1818e0304477897310b623040fe88af122e0d3408783e30029031e06385bd126a0cc44a1851384622592198c943118219cc34487d50eca1ed44b2897311de216c15781fd13ee0cc421285131382254247bc8c10ce61a24471c7d50eca0b9a063c0c70d270c5c2bdc0d717d612a2063c0c706220f8c68340c7818a0d542de8687111219fc47184b9018e0ad41f1892b13020ada063c69906aa19b4333857b0d260b64063885e91e3068c02182da91c73464459884d0ce61a243ea87dd0eca1ed438b88f1129a242446a87ff1672238a478c90d115623dc29288f09a2b0164622c0d71a2924261578d4103fa0cc462289089a3321344a681fd11c3238429288e29a2f014c2308830802b0c5c15b80149983330405e8b549a2b0c740844a49862e2922173c97311de245c6a0885a802b0b9c00a84b097070c44408410f8346036408748b5916a136c4584991979603e45c1461d88e6187240bc25119f9082e6bc8d810246082c046412d825a205c29086651a09205e09685228beb264446445f18bea205a08fc5f10cd6047a683cd0d034606546834d0d86aa26b416d80db056d341e1aa892b056e0b5a67fc1a116ed33e66cd856699c706942544ce182b2151266dc44f029a316249fc4df127d0c4e336831306aa197c2174991923e264443188f919b307f445540c1862e19b434d82b302fe36fc0ca81a301a235940604b7d89d6205a427cc7916f92136426884e98b31aec62c41a7964e14720cbc1a7032e006a66bcc6714ff0e9453f856489cb13944ac4a4d86aa293266ac92b150521c633586970ae621c2669c30706ee0bc2251c95d09b62522007c00f121512562518495011914ee25c853a830b06142f24953810238e2257c4af12a533461d98d68999b01a40464ccb979e03d45c2463788aa18dc22c4cbd88de1ab265ac15b011900de1858036818f04a40634b9b86b22e6a652c85f1ccd325e1888dbf056632040ca81a30cda1a6c34980c18182384225dc4bb1b89324e18e8506990b03bc70d4b7b83122dea637c0d7062e0432633c6bb075520464088d3c98c706745ca46158c2618540464c578046352a622c51313ed2f960978b54914b229468847c183fa17fc71187c11c592dd65ba8be4988738fc44d4ba786ae2e9a5f7c0ab00b52fae0f5810897bf2bc409f4bd782ae159c2288b4e97ab055c09c4bcd8e0604fa0aec2a102b92f260c48b90978b079431f4bc38876165a405c80b054a08521f7c66d06aa0fba5e0c18916c12ef60fb827918e92ede0c48da697670d447374ba98bf63782117c22f16c12e9e2fd8073049108be11787ac83cf11fc0f34ba5964e39ac00d406780ce2bca495c0db125513c62b884f09747105c11f4ba18d7615a25cfc6bb06a2) (ReplayFast.packedGroup 6 0x64621d88d88247333c4b640c1848206544958191024603041688311071a0b5403a866d03a217341b8869b0d0a1e041e081d51ba611520c8c38d0482065449580c105aa0b440d183110cda382434c8b2703a212cc0c88685078214721c6c241032a24ac1ec807486e71dd428f4339932e29ec4ca42d583ca0902091c12305a90bb67268a7b105d0b561b98d788543263c4c4852912fd090603a8311189a19941a682db0b7a090473184030812115c09885231c110906188807507b23432060c5bd00eb030403a834d0622120a116cb1100b600d416d40c1862203020e6c241049617bc6fa40c180ea03040f58e66818301d406081eb0db503066838013002e166403a80c1069a2bc402d808301020a841d581d10d4a0ee41c3813b033a031464b812b06720cac25a407586220d341168b9f05da197c16a81cd1a7e01d2176c22d06220a3435d866d18b20c54188822d173e0a3413380c1069a0bb40468535046638f2116c3110bea197c116834d0b3e0e3416a459f8a0e167a2fac3110bea06b41a681a5070117d63dd85f48c0319b42e784bb1a0d17d630083110182341c25985f48c03079430046038fd22f2a300c3110182343414782a10776267470445f587c6173a2ecc5a903e916be5e78c2105c2300a2cfc88900090fbe1f780c48ae330f41fa8c388997167c265454389a2158a287c5730bd6179a0cdc7a510b10306060819b03e212ca0cdc3110182066c4088b9f03c61b6c281419b862203041a684fd0a1e035c06980db125e2bc402d808301020a841d581d10d4a117422c819b0771143e18880c1069a0b6c0f183ab1abe136e0868af08773399c0bf8386862b056c5eb40c181820ee4622831509fe12a418a828d173e1ad4733817f135a197c3888dc316aa11442dd84ab953e159a1dcc0c1188a140a060c0c109560e360f284b281830304188884306220d3406088f10f3908f61dc83b7002e00643368d3509b6167415984dc8183030418885f7069a069453240c18b3208f435280c10a1a1152060c5cf06220d8c68386bb0aea2b2c28781d3033a150c06280c1071a2d7445f45438d4a10ec69a845b00d21852287c6bb06221a941a6817f0a1e116c034851188de12b2287cacb002e10e4223812f027508f65c18c4509c216641888935163a0c441a6823c8a17339c0db8251183913c62868b1914650d8e0e3836289cb07f415f423d88de08f207cc0f9178d136e5dc88d8896b030c2f1426f84de086a259c34d062a1ad41d544af812633ba115cbed175608ac5fc44a7984a2f4c1708c06890707c463343b18b4e1ab21c6c1a915961f1425643818bee0f3453240c18d0e03042e7436788de2a521b1c2b11bfd085e2d389b10035066e10b83b503360f52198c021003e001a0b4c09902d10bb635d854285cf05bc74c8ec8840f081c4c6423d952a0eaa103c2ed130d06a60458d4c8323056c5a182068317139449840d9887204a400d40d196ee31d468881cf02f601141da8217133e0dec6ef400d801a230200ac18914cd00364b980d107620054006891701da15244bb818b10b5034600a80c503210056068835707620054339868b0faa327c5c0888e801b170c1d8800d01a203640c8c67311c61a2a06cc191018903461d886730d161f5464f8b8110be1b1c44240158352036406885af079a00520d4c1a90bf60b6411e866315fd08f60d482d90702198c3db419189e632fa006c3b1001a064426b8c6e832300341d88ce3001a0ec406b8a8b19561ee42fa40cd933e229400d400d801a223a05cc87b09be21fa05bc8dd09be237a006c673016e1a2c3ea8c9f192a032405c800d076203b40668b81047a15241b38190847b1a1c2e38574832306440c588228323251426f8930817302e42a4800d0ce602dc34587dd0e2e1f6c36b83b101da08f42e185c70322227441b887d1ab638b413f8c4b0906180c1c680a106c50646006823d0b86064211ec0cd076202e4339868b0faa327c64a80c906ce00342a485b50ce602dc34587d5193e2e043ed86d7076203b411e85710316214a11ec68b0fb61b5c3468968831719cc34587dd0e2e1f6c36b8d5b1c5a09fc62580a10c0618041b18e0c8173033400680b701720644062818a8323222c35f85b5110d02e600680cd0b0a19cc05b868b0faa1d9464f83b101da2e0406284a7017216d428840b98ce61a2c3ed86d7173a02e2066c5c3001902e641f82e30ce61a2c3ea8c9f192a00b415587d30ebe1d9466c835b13f622ac17280bb02e2064411e80cc801b0ec400680b9111d080643f84db110502e6339868b0faa327c07680b9192a12bc0648367127e24b2006c00d112e19cc34587d50eca2124173400d876202dc076800d12c9062e43a8cd9106900363398e4d0c8a00c434587d50f6a15bc3b28c9f192a062c323800d096612d43de40b7876202dc1008ce3120e19cc19885c30eb21a243ed86ff0b6a13c2198c67306ce143c43b4201816e0ec4339833104020d5409c81150a162a2c486875904621a2446a85d90faa0abc50e450b89f22922100c3b1016e0cc41b387590ce60cc454586890faa327c100436789f23682198c6730192035c2858876816f242c19883b1001e19cc34487d50f9a1d9464f80ed016e338c43b40b79b1e32540168a8b018a176446a87e714160d9c05b80cd0a4a209438043318ce6))) (q (q (ReplayFast.packedGroup 6 0x32ea0dfc92111f637ac46541a3878a212a0c3c009063225e4002818500ea367c34587d50fba1ea43b28717030e06fc49481a2837f0ce44358901124a2e4c46841a38eca068c66788ef10b623045c989168347247c70f8862830f248443289971012387a0bfc2b3068e002403a82d301b6034c495832b030d0016336807500120c64002817f05660d1c002807500120c6433682d301b6034c195818712560a8435e82a483370acc03a819d042635841448348830f146410c81bf02ad06162de800482ff0d5452e819503460a9406682a10d79055e19e8385067a055c63e400580120c6400285ce82f329ac3d785e0821f022c0e54005801207cc002404786a605e2002c005033a2e540044005800a0d540048317063201d40f781e9008e0b641aa8981101d011e33682cf01b6034c2cb83b7076a10a425d823d0b3a140c270800d008e0dfc26e892707ae2c344334047801a0854023882a800b0024631800481af15e40e18186818302bc4da8e27055100160048075000a0c641ed404784622dd44c9891d04fe2182002c005001207a41aa82d9008e0302002c20b00120b3c1698075063224d434b8005062e19b40f781dd030a035c2d38cbc81af1a5c2bc867f0cce0dfc24085950b46132c26885650d4a276c494817f01ae043c40287770335082e00482cf000a19b410585a30a1a1f2a105c6970af219fc33384cb0a85061606980db0af21a5c3368519042d05fe42c89750eee245206bcc0b18362fdc128816f036e3a645d8844708920d32002c00903e6002418c8075062e07bc0f481dd0cda0ef44448507000a1af4336837f126a0d545a283b9001a249c6058c1b17ee2e2c0c78bb108a2114c1a640cb94d6061400c831080130d54004401788da116a004c20b002e1b541058017062600242e48cbf0b96140a004c0170b9601d4105866d002e16840068c2b124e0dfc18986b70be610bc24f8e9d0012109c683843315e2277a00bc20b0cda08fc00b869b056605fc6df8d0714e6032c2e680d70d0a0f043c0822d0e9204c416a422d9a0e082c15080ca81af032c1ec8d06819708fc00b817f0416069433685cf0d66202c4b240179a0e01d4184800d002e1734493837f047e0dc200bc23f04160d8c6158017097e15c454d851c802f0d8c105801701ae13ec086401784160d8c615801700ea0dfc11f822d05b60b5c09f865f15e2373c0e9892908960fb454d8089025e180c3fd8bdb0196129c28a8812845b01d41bf820b06c630ac359822d047e0b4449484270cda2a6c4d88cf50d221582168c20b06c630ac359822d002e006411f830900ea0b442938483025e3244174808b07d90d8e11f83090c2e01d4006837f07190c261058697061217b46e7422d845a24bc67c4309861208fc1b18d070d0a1a5c3368781078214f21b1cd0704160a8418489ad03460b5c0698697034a1802184cd0700260c24683801304160d8c4e280c086c7341c1c0820b047e341c15085ce8613067406042b7925e15a2150c3cb0bda10ec401423f85420adc1598a7502fe16ec2de81eb0a0608fc41042b780ea0dfc15b8a75054226b40f281eb03a616ec2de84e10a060c2215bc57b1a0e0a842de85bb00ea0dfc15b8aef05b607ac0e98441001a13842818b5d06c5110600980c0856f0a8403a85bb0b7a0dfc2708503056e34d40068456856f16ec15085bd0a06138403a837f0b4a2d7415b800d1562249c3fc822d09510ade2d285bd0b760a8403a837f0a0613845ae82d10026196432f866501820adc11f87fa8543341c2d18075041630ac2fa420b85420acc6838a73018a082c69a43ef825612fc2208522867f022c6f34309847e0c22105c2a107de17241598a73018a36fc03a866d0b761324322833f041604c42398c87105119163df82751bcd0fbe15082b314e601d433683bd0c5e0fba1dec6bd10510a8668383bd054201d42e485f59a6a0f6e0068978877b0a8469a83bd07b601d41bf84b3184d149e0ce880c87b701d449443bd80ea0a8469a800d06fe16ec2de89270ae20ecc1f189cf0aea13f426e83d712e10a8603a837f0ae2002468383b30a7a0a842f98b450c6a1152150c075001a0ef41bf861707b60f8c2dd89270a4e0a822ccc1a5040915c61dd8d068a7b273c29acd07032315fc26e81908a4f147428fc52308fe3382264c083010a187a188c57f062112ce4bb8dab12e50a8627e85750a7a0a8461f426f8bda236413785e086e3185c1b844a99322308a241c08701020ba222bc92718450f5e61d8c130ba631021dcc6970f310e3649383718f42309a1a6c57117150ade336822d15e202ac04181cc81830acc15b84dd018106161f4871d14d6022c0c243118bd225ec2f0430989922d743f942ed810e020415442e985523af2060c66303220ada03ac0c11a2a01d2120c21b0969030618880c10952090216ac49908ad0906060834d062219b46408e9702fe197c35d828d173e3164543815702b6149c09d40c180ea0c441a680c105ae1734120819d03460adc3318dbf034a065418482d5191a16f40c8829b0a0206240f582e905da207a1b1c2e90ff10c261a6831101820b5c12081a3061201d216ac3111b520902060c2410182034c1c6831106c601d416a837706ea32941e58dd31cc60f5c666845685db0c6c34487d50f520bb441642d5862236a20eac1d305e5) (ReplayFast.packedGroup 6 0x344405cc07306ae2a2c188813a816f03541a6800d042a01cc1ab800506b6135c2c282df151604ec06480cf0656065424c893509be0df405b8a61198a05647398431139e10ec5358a2701ae006a05bc0b91162291405b439f8f4a3a9c546436384222e9a1adc35b042a001406a8549069a1a1c1b1832500e60d5c545813b0ede2fa405e80dd17e62e1c62b8bd086c70d6c10a807306ae089406a8549069a00342f6869701da0b7c545813b017a0cac0ca84810932124c250893506fa0d8c2ae868f05b21f6c09786fd02822e5c5d78be910d22b0401583fc832b0d5c2f68d11032a22621adc21500e60d5c00280d5069a00342f686970d0e1614545813b017a0d6c192876f01ba32cc23a8d11193233943bd8b1f1512290c4e180f509850d6e0398357044a17b434b80ed09f22dbc1ad838d0ef627f456089c280f3185403c438d8bda116422e8bc3027d0e065e6845c86e317b422c85e111b201a46c6436587de064216bc32b025228f210ac00505ad05860b085e081ab001406a41d58876006a06ac0d5069a0b5c0398687001a085421e8c99039e07542098364842b0b5c10a837086cb0c9434b8507165a1af462e40d586ca03540eac34d0d0e003410a868b06e2075421e8cc90a762d644f1812916ee21541ec8a2686fb2bcc0f2847486e31a2c4598b89112507563ea8c9f04022e0445a40d586ca37a402c85bd069a0ad41a983090faa327c1b8800d087a2d640948b091bd207540c2818901aa0caa1b8c201116a37cc4ff436581da0d3400686970d0e1af416b822500e631741b18b6f13fa2b041ad89c286c72cb450281f315822752096c34b1482198409640d581aa138a1adc10315150d4e4268ea711250d3600282fe86930dec5d2434780e617b46d383510edd0d0e09380cf02710ce61a8813f16aa033c67243198bda10dc2398454862f14ec664815c862b113466d41858bda0612189c0a301362e12188c0bd19650c2610a868a85ff0b5c0398b5505fe27c414a8c7485ff0b5c03985fb05fd0c0e6ed8cb308850c06008824885ff0d4414a8da703a20c743b742e98ca636ea170cd3515b2086400d42df81aa260216dc687128e3a9c0f3c7ed09d2220a096c697087a14b4751812b025a079a16cc5ed087a14b416c86150d890b6621e81250a410b5e4478ea710b50b561a8831d07550b3e167899e8247048c0468bd51bb60fa20cac19303290ace35d8cd682e71ae41a782b2808f19cc34587d30ebe1f543b28d3106b6396c6248047143638340b980ef013e1cfc168c6cb0e710b3e10c8d08856b19cc41c8872856717ec21e89090c9e193428e85230a5a05643088397092a28da038c07107a23262158c8791d4e211a091c5e9010e09b409142a589f20442118c5eb046108b6170822c82fb00140be42a188322f7a149cd850f1108fe1d7860a847b1a9418a423181162bea116c25d12a9085e08987d4842b19cc46042138bde084c50983430c2a12d2105c2550f3d075653d896c834f2ee40d341cb87c6006a0c0ccc3030208840c18eac83870dbc6d741bf99822f920d2c3050211068e26b8889060e04420cec29505bd066e20b84fc832b0844298417f964e14aa06dc0810a7d011e33982af0db10016023831906aa0014158867d1b460c0a069c23308b1011e023897880eb141c4448b72808f011c1be8004808f011c0d28194808f036c2dc804701b600140bf80d30d0617cc15880750d6e127c4d68941178a1d840ea40d3800a05fc34180db0be60ac402386870cda0c04541835501a626b425885cb033a2d1431d819a833b07ac2cf419b99ba18da0bfc0db0d0e05fc26b8cbf0b9615d20bfc19b000a011c15889ad0312259418d817e8337036c0cd80470cda38ac683862f1a69048e1cb85e281b700141588047030e011c06d86930f36048c5be8d0707b224b2091c0050562011c4d681890245066e0238534832b001415880471359036e00282b1008e036c0c3c1c71bfd036e00282b1008e26b40ca81891506036c069835500ea19b40c38cd50a261a1c34d832b06ca0c6c34487d50fb61b5c0cd8961121a21445c68d3483371ea42c783c5077210ec2f686bd08aa124c3624187800a0ac402389ad031214d44b2817f0c820e7a0bfc6891c9a1f543d48a7b12cd058623f86c4819b27ec0c38c48808f0bfc0024009929e2562002c07502fe0334002804700120c640b0892682ff0024066804700ea0dfc00285f30d9a25020b0c00d0d2e17a44a0404780ea002418c80cd008e00344938005062e05fc4c7816103ee161c436417f80ea002418c8047001a24520b0c9031066234c0b087631891011e0bf800505320674039804682ff00142e5817e830f07dc08a829282ff001406681798b7217a406540cd80120c64066819b00ea0f6a066c0050e8e01d41a38005056605e40c3861102ae08642ef80050bd20d1c03a849b08aa0f441e5817f019905e60c38075068e0acc002861102ae177c33685e902f238ac31a87af08a9061e69a817f14ba0ad46ab41798b72001603a8005001a002418c8978800b00142e385b50b3215cc2f58178830b332421e86c4800b01d4004831907b6002418c8979030e17bc1a9819d000a061403a8d9f0d161f543ed87dd0f521d9436b8717037e070c48b81a31bd6232442583c51a15070e48089251bd623420d1c8f90346)) (q (ReplayFast.packedGroup 6 0xf4c097869d15160d5c4de80bd060601cc33580d303320f343c389cf07820cec6e48ac681a7170c5458357137a02f41818b7701a6386414f823b079a07c400d820f0221034e5bb826306ae26f454580bd025e1a7418180730bf20894335812b024a088c6fa838d0972146c1e781f101a607bc00285c50492066c2ba80ed0fad04be1ab89bd0cae0f4c0d08b7704c604bc0928343086a278a1a1c1cf0e121472097c5c307a60d5c4de8a8b017a19543db81a104760f3400d820f16ee07c41818111825e02040448dc9000a07bc0e783d50492157c0884303860615cc3db819906c6006a181c3cd068509265458357137a02f403985f901720c0c1c6812b04910f560e789cf079e12b21e9c1a1174d0f466e981ce86f319ac1bc43bd860a29da1dbc0990f8d0ed633585930d3e199a1d5c927008e133a139c61704e6311c25a43a588e232d2058c84101610dbe2e8842c848310347544191919e0bfc463417f837e171c00281d102fe07044388191060a00140bf81c110e21a0c008801906dd05fe0bf85b509e105fe2f58573060a07442e185b702fe16d4120436f803623142ea428f860a0a3a0e8c30506de074418283a483cf079c2f88ea7128d0e960ec8e28840b0e941e982051c310e962fb829f15fe267a0d5c2ad03561f4438641ab83fa175c13b41998356066400d43318662012a1cbc25103fd085e10b813e872b299c6214381869a00321bbc4d118ed08c641e823116290c661e785730b8216cc2fb86c5063228ca1a9c18d0b190bc61ac82f882ef19cc0c4817685c311843ae40ff81fe235a15ec025009a3ae404c8be284d70fb41f580851bed09a616e8af103e207ac5d78c170d2a2fca123caf1042f11dc06e41c1812a171c04a85f70b6a0e020dfc29519fd025618280950b9a091c35d82691c52085c1788e3503822e7c1ad881506ea06fc24b828f1c7638f417088a703e220842598796842f091c10b81f104d5085e18280950b9a0af414a83a516e216f4419831b0d12085c3f542bd84d6091a134c269048d0a6e62b8a4284d30c140ec8b9e848f025420880950b9a0c141c482dd053614045c38bd1072e2fa204ac305012a1aec123826b072a09a453f426b860a2e7a10bc82d042e1fc2123c247060a074415187b10b9d09a61238502812b091c182850509b20d44135837706de0d4c2e785950d02071c04a826915e237fc15e80dd027d09a61828be9076a30145c383ab01320a546e3815d181e117c13443b5828a2f421d5c2dd18c10d4e1a88305145509ae18287b104d5091e1828353048d0e9626b88110535069e28f81a6873f0d5c33c43978ea200041d0434f888a3872124c5f9040a0922035c34f1cda07440e1837500d50e362fc85770332164a17bc68305ed0e067318cf50a7211521bcc6970bd631621a0c5fd06e212ca0cbc439068106460c8801b032e0f4c10243718ae614b21a0c4bf195a380c28e42b9878a3262035c06b0119084e1a0882680cf0ae45078a3b06f20dc4109829700cd0dc62bf81270656289c036847481b331d40398b77139e05ec09e819f01b10aee2e6824789fe326a0e1c247049605ec0e142b185760ac21a9c6bb173e0d6c0ae849308f638f20e0c6bb03810b5e1a88005195201a4094813f0ede03740fa428f8bda1aec5cf835b191e0a3c0ae8233086e0dc471e41c1973e20441ad828f03820572150c35305ae0a82037c3d100de32621bfc19106a201bc1be8c9886b70d441bb83a486a70b5c0c243438876273a170c2bd030d0b7e1a882de81970a540e3868305ee05fc59e80cb16ed0b6e286898508b50b3e2bf8ab4856b0ed41be42b1832629b2150ca2f0a5a075c51e895302b2363210cc5ed145e10f40b041c18c3214cc25c8e3d092e140a0cac687111a0f8444340d78a76035a0bfc2bb038105e634c817e82af08441a44123893a0f52089c65f0ca2317206bc3dd011900de27980368197173c0cf81ca816f0dd4046409585761752023c04700e60d5c11280b7069a003434b829916ee2bcc1bf80cb0c4618c431c81e903d62cd458189c313fa2c7c130801f0129032e02380b7069a00340e784370876348a023c34d001a02dc02383090faa1ea4065843d0d2e18c429686610ad619342918639026a288464c40cb800a02dc023849f06a5011e1a68005008e1a1c00680b701960c942e58585073e1adc2f685b901ae0d2c71986510c9a2cb449b8157188e086408980131bb634d421d81af0c66272415081f482270d2c2f6811300de0e02089c5ed1c660d2c32683d5059e329c19f812281af0d3400680b70b9605e2023c0cb016e0d340068585008e1adc2b384a50bda0d2c719834305be0e34328864d05c201a41ad4047819602dc65f84d7069a001400682b50d121f542a485d1111e044c41f82b1008e20ea06ac32b0a59032e06a800505b60d3405b800d0bda035c2dc80cb069a1a1c00280d5064a035c2838b2d016e00342c283b90c5e34d40ca837d87aa165c4c0435b9a0a0e5a188cd3507d5032e1a580ca832b00140ca40d581ae0d3400680050bda1614188834b032206541ea806f01a90c4616f80050b0a10c40cac34d001a32241a940d78b9602da06ac459087a0d4a067c06f1b4902de10a8073044a00141ad80d50a920d3400685d1016e033c24c8935100a2a3427587f506fa011c3ff40cf800a) (ReplayFast.packedGroup 6 0x1c600b891080df17242e1800500d700244bc89651d4e223a00bc06b0b7201bc03580d1002e0b747048595001208940368687000a0c140e380b7094602540768cd30b7a13f46028be9019e021421a807908f601c4290818103d607946c38e2e819f15140ae8c35182e152c0a48251013e059467981ba816f0344704853b19920c5c05b86a3019d02de1828351102a02dc1d140cf80d603442de8e09062e332425c853b038e0c14002806f0d02005c00482250d0e1a642be80d503ce141c16b8c05011a12b4134837503ea0be4067817c81ab0c140e382f705be072a068c017069a01ac2da896480df16d4035ce0900de1ae41a885f31d3a005c34c87bb023e002411286871cae172c0f38507165a0c14035406f9c120024112806d002e035c068800500de035443a8ea711c9035600b800901aa221c753896481ab0024337868b0faa1ed45b1800912be37c444d40718a3a198418280050a3a274c32b866503822ba416f8d71164d01be06b80d5000a3824004822500da005c34385ed087a01c4037832b030a14b410c81610d8a07042e78c5b0a4211cc64380590262069206bc01701ae19cc70483410012001444780d90d160b8c3ed86d70b8e0444113862912ed0446339868b0fb61b5c4bb8973057e189c4c584871275036606b8e09000a223c15580170ce60b742fb8009044a01b4343843d0ae60dc40c281d7063208c40b086c50b2609cc27e857503ee148400581a90d16328c1e2811502621f543ed8b5d1d6e1d9437e81f314162de447587fd07f6200206bc0d701b203ce002886e81b33824004822500da005c0bf80051116221c43a84e51135035e7048341002e1a1c16180d702fe185c18280d90b8e07ac0c481a3059a30dc06481a50a0d03667048009044a01b40bf83050c2e0d042e38bf512e603cc608822100220362079ce090012089403680170d0e089c60c81fd062e2ed427e8c3681b319ac11084dd198637f42bb8caf1cd2070206bce09068217dc004822500da005c45088bd01b2035c00488bb03fa0afc46540d991420d44004856b0ae606ac45d40d7887a367c0c281d702c2148445a81f7022a295206ac017069a2592068ce090012089403685fd096601c403780d480d7005c17f8964802f0014447801712f2382434c866b06a21ad41d4401792ca005c035406f80de0dfa035ce0906a21a645388978802f00240c68e09044a005c03685ed11da27d44b840179766005c004818d00d61d6c37c8b610b76259a065c009044a166a035c009044a0314161881a802f00242f98225018a25cc18f8009031a29ec3d38d4f002e23ac15681fd045e0cb413c82f0802f1a9418f88150012063453d87a90f861eb438a87a70dee38242ff85db18fe18a4212827905f20b546f988a105760dd44ce4009800a005c03589790012216c0df894b00e617ec4498bb714cd01ae06580d70012216c035864f0d460c1403985fb06a20d6c068828b1c96332421a834306e503460e183a280d7002442d85fb06a23a7406586b900d6022c0428089086a0f440e789cf18d6044a035c00910b617ec03980d70d320344065806a81a30c1c17e839d073d01ae2fd8351137a01ac0928e4a8197035c00480f30d32216c03985fb037e0d4421e80711932073c0b980d908e604ac08881d70d8a04a4108804502f22c9c06881a707960c14065834682571a8c1de41298bf605cc21e8a2d039e01cc5bb86a116aa1c2416c41118cc619542c085dd15722e9a06cc073193201c421e86990bf614b457a85e50cc2198c3268655041a28f41a18ab90399035e004885b037e005c4b2834d12f1005e42d800917662ea42dd85c9120a185c0ce400f827a07dc6ee4009802e25e44ae801710b604b403980050012003c5e48a6701ae0e62007cbc914ce333c06c4009825a01cc004800f0312299c66780d701b3065410040d78d1e314c097400f825a011c0048357174e2ddc13c826301b2244c42b800f0d1e2bdc3ea84810f5234440e783c5087a3274488400f89a6035c00740d9974e2ddc131827906ae044406c888b10ae04a410180d7031504a60958333173623aa004cdd5112600245338b7b025105360028874825f163c15c8394825b034c4b2412b8082307a094c0d90223155c2a9872a81b32bdc2aa81b881a32c9c440801a802f005c42d40718252130451e406d825a031200bce090b9216ec03683570d3219a406985fb00e6005c0388aa7039e10d406c89e318ea2ddc6d68a290326289c06885830252151409e867b017d03661ab80d880e30d5c03880d9824a26f2038c4911ba6278c63a8b77041201c41a783cb0252289a038cb77033e2c9c06983570d3219a44e780d908720f0c5138129017e19ec1b9401780e617ec03683570cd201c40888acb1c060dec0898017032e289c42b411380e617ec06983570d3211146c8851d0cae1994580830110b9044606983571a220ad40e7407181a601b434c86690a7612e4664867b13c631d45bb8dad167637d40cf8083095a34446be889880db17142dd8071022201b40cf8193069101b62f7835704961e8c036815682230a5c0888661087a2d4416c8473039d044628e8c71087e278a038c5ef06ae01cc21e8c9902c2198415080710afe0df2005c437001628ca069c5f90cd60d5c03980d318ba317c08982e90cb605340d083b481a7)))) (q (q (q (ReplayFast.packedGroup 6 0x33ec36f4017875e0f1a008c96b17b1002e5f08bc701da03bc5dd800b16fe00d400080f713063012005c0490a2d00060228001180e2f840358c030aa2118c005808f09121e343c587911a761b2c33a80610052007c0738bed16fe078c5fd827b00c9000600b806b002200040528b4f194d00060088bd9002e2ffc0008be1012a002c035808f16fe145c15e86dd0dc601fc36581650a92036c284811b01762f1a008c01717fe01ac601801116fe145c48c804580d22eaa008c01717fe2f8404a800b00d6300c04780ab014a2fec5d5802b012e004437786f10de61b2c36886f51bda30240588bfd0716094c0b38285090a2cba00bc00100f5004600886630cb219940418acd044a08a4022400180d6300c00b8bff00da029c5bf8eb90dba1b8c67686cb099a30145e3800117fa05445f0855906d1029e036801717fe01ac601808f014a2eac5f084cd180a2f1c2ac80a705a21bba053c06b012e300a036cbe1099a0314602401780d6300c00b846503da3022022c29317f1005e0368045014e2dfc07c8016814f004401c83b30199005e0228b7f178e2f84005800118f21b8c690400197c205142628011001601ac601808f0e5a1d144b582dd00022f6419b8389002d01165f08bfd008a01b62668c04808b01b45bf80ab17f60e2c1298147008a2eac0358c030ab20314257406d828e01145d5800b00d6300c00f84cd180a15640d986e30d960da2022c06b180602940538b7f17f62f841c58147099a0dac60240178ab204046fd81b2802301ac6018017175600445ff804508c201b2022c045180a02fc5bf8be100d6300c2ac800b011e02dc41881b2816f000405b84c517c202fc5bf8045180a002c0478bc7028a06f205bc01117fe01ee04283b308060f9a008c045180a02fc5bf801717562f84080806b180615640538bfb0022002c15e86e30dce1b2c37a848f05c2302460083bb016e01ec0b4838907162ff43998d6d0b46248a00bc01717c1032e2308c00802f02fc5bf801f008a301400581b30dbe34ec00b40bf814a2eac0358c03017e2ffc0228c0517c21564005808f012e1bbc37986cb0dea122403d87e3018b03dc5e340bf802202145668acf076610141bb83e680db11246004045802202145668acf099a10341d88a9a80230044603806b180615445f04011980e01b40358c0308c6002c05b878f0f1a354c69d801117f6029c0558bab16fe145c4d54011801601ac6018acd159e09541278c0917f203145d581db17da05ec04b8bff008a268c5bf80bf00222f8205fc0850766101400d83e918f616ac05f40c5814a2dfc604806b180607b406f8bfe816f002c0358c03011e1222036c06b1806301c231800b011e2f1c0a98c68801701ac601800b180a0fe45bf80ab17f60fcc5ff81ed181209542328be10ab218940478bc7028a1b4a005c3f100d6300c04280b703da0bac2d18bff099a002c5358c07015602946008bfb17562f8403686e90e32039c674824f0ba21bac5fc40b780d6300c0478085159a2b3c6048465016e301c0628bff14a20ecc4f384cb098a2f1c0a980cb16fe2f8428b8551019e2eec02180cd17fa09841db40cf9c263952066c08101060b044628386819701ac6018465011e02ac0528bfb175609546dc806c818b02dc603806b1806119404783f516fe02ac0528bfb17562f84312806d0aa20d1205bc06b180611940478d8917fe0fd45bf80ab014a2f845fd8bab178e01b412a81451b7102560a28bc680f3188c636406d83b607ac5f6406b815202b45d58b7f00da01aa038c3f700df07b45ff406d815a145a035c8d70dbe34ec0568b7f01522eac00f8017811e0182008cd471775002e5bf8c0307ea29445ff400980a201ac00882dd002e002c0068009012a25ba004c07100de01b403580090016004416e8017001a35043b382a71be601e44b0407180de004403682af002e002c00480711c8a243204ac5c912e101e62e4896280df170c035801105ba005c005800d0b8a25d2036c06b0012089400580c500220b7400b800d11d623b403685bf11c901b60088009044a002c06288e100d623ac2f982dd002e00344768a6906aa21d41558e45019501ae004822500160314035814d0012005c112800b018a01ac00882dd001a23b42e2801105560024112800b018a01ac0658e4511c901ae004800b002201ac13f877103fa25ca035c017122d002e0048225001601b4704400b8022005c004806b1c12002c48b8965019a0dc43b485fd0dae38b42e1897680173824035801711ca170c2da800a80d738240088017001223bc48b80cd0ece0a9c6f98051800a223a008c01101e6002403c801100d622f413f88b3002e014445f800d008e10f445b8a330b6a17f412b806e80a301442dd806e80a300444598009044a01b445082ad00a2171445b40798022005c454406f802222e2035c0110b8622dc02385c9117d004603789771c120024112806d00d617b41b2843d00f2071c2bc85b503ae09bc0088183012a01a422c81231931025652c86130af21a0430a82d902b60bea03cce0900f201aa005c43d0bda19ac2b985c502c21b1435e8521001604d41dc4079801208940368005002e245c477888f12da09fc156805112ca15cc1a085c5030a25e418d87d880d700241128e0900da005c48b897311de01ac3e0896c80d716ec00285b500d5) (ReplayFast.packedGroup 6 0x4400083f100e22dfc6458013019d009e0138c09007e3014014807116fe0fc406682eb1756131405b8bc68053009c604802917fa051c01f8c05180e00445dd800100be2dfc01080990366035436f86e304b234ec3658d8d007201b40ac8bab0ab22f64601860f089e2ffa02fc02917fa032c02f825300f5017e0138c0900522ff401f8c05028e1c9c3908d2d0efe002c3e380910fc615245fd8c030e3610540628bfe8073051c0088bbb001602fc122809102c608945fd838901d5009e0148bfd028e00fc60280111776098402f8bff012e2eac0138093017e00e406a8b7f021a1c1a01cc0111776025c5d5809300522ff41308147007e301401c8b7f1a5a201c5e3403987e2004402f8bff007e000401c80cf821a016a04bc05f17fe00fc60280cf01a2025c5bf40d187f20342067c02917fa09840a3803f180a00445dd80cf16fe008404c80d5996e06ca067c05f17fe00fc00880ce81a3113c60140cf880a136a02fc03f180a00a45fe814704c200ec5bf80111776017c0668bab01263b1c6db40cd87e200fc0088eb715e1017e01f8c0500522ff40a3826100762dfc02f80cb813e01ea062c04d18020ebc0088bbb005e0f1a02fc04d1802051c13083af00222eec0178d2d00931dfc1e3403b87ee026465b803a805300fc602804d180200445dd805f17fe00bc1d7804916fe0fdc014803a8093301c0008049114e3022024c05f180e056c000804908e22b74456804d18022fe42e98bff17f607ac5f68aad0e8601dc070405f980e012402f8b7f02b600042388add17f201340f581f117da2fec0628c090c6209d430e8819108903160b8804d180200445dd85d30f0601962278baa80bf301c0ad8001009211c456e8bf9007e30140088bbb0016026402f807118123a2c12d84c516d22f1a02fc09900222eec0108c0702b60004024847115ba2fe401f8c0503661b7c69d844f1756017c3d9822b03ca2fea024c03f180a013460080111776002c60180bf014215645d5806516fe008403583f903662ffc37386f50091019605f8bab007e301460185590142301c04b8001114e30240ad804d180211ec032808d15ba09341338bf917f6123c3128793047e1b845ff860907661014451409780220fc426d403f807e301a032c04d000221040ad8add18e500fe206800100ca133401f8a9f0b76025626684fc80cb11ec2ad8407095a16e454f404d80ca02545d580bf080e01347548c06809b2f8404a8bab017e013405d870b1a76025a04acbe1018a301c0a4844718060254062c24100c902565f080a10016301c04a855102c902560628bff00ca002c39287211aa6025475c8b7f081e143204ac06519da133405d8c06809b109428680950099031622480c5175501960668c03180a032c5d5844917fe00440328bba819b032c2238baa819700445dd800b17c227b45e340c5888a02fa04ac447012a2eaa03dc1f117f50136203840b180a30040088bbb16fe0084005807b18060fe42a68463009901ee602801117762dfc010800b088e11145d5807b17fd02fe60180111776002c5f08bc7028a155c44f40bb80222eec00584c507262f1a05bc01117763954763870a816339545e340ab80222a645dd409780222eec2238d471755024604f88f480d300044538c0700222eec005847317c224f404f814917b214540b28e85043d00fe03483b3080614e41f3847b007e0b6c3528566807f0ecc01f8d26809b20c4026406d8016025c5e340698a9201a45e3406b9d72236c170406998062f84050801117762ffc0178c8480cb2f1c05a8be1028a03f2030c499001100ee01281b28057002c1f8840516fe02740364011801600ac5ff803b180600445d58be102622f640a180090a9202840b287251aa63ae45bf87290dea1c8c6818721026e2b34567842f00c230142b1895b07e612242328c09108211e45fe8bf9119a0ca42e8811d0a12320a030c00b00562ffc01d8c0300222eac5f0813117b2050c0048549014205943928d531d722dfc0008106807700ac5ff801117562f840988bd9028604dc004854900162b34567803b16fe009404c81650e4a354c02683f707be301201dc011175604c45ec8137001212f46028bc7017615245668acf088e1144600855d180e14542638467029d00ae0088bab089e00445d5803b001200041d9802b16fe01a42028563152216d421840498892032c244402b80222eac5f0813117b2050c00485490016300c05081650d9616440324011801201740158bff00222dfc5f080ab17b202f40308c0300d60fc402483f90d4a0ecc6028597035a32cc279898480c302ac5ec813317c200445bf802b17fe00245668acf00c23014226877a80c3007c0488acd159e1134030855d0dde301c3658e6481572f840088b7f003e02440048549001622444be40498ad236242b34011802200240158bff000201a402e85690d4e04ec2028048802300240158bff012a00040348c050a92002c20a8bc717c21ce43928d13076601240228010814f302412a8bfa805700ac04ac09317c100ae0048bc70056025203dc3f700f502562a4800b0129025e39c8be0812b2f84448873880f726ac048876c80db112468b8c0080d70284005801f11fd01a6081841a80cb1b8c04c800b166e2fb2024c04308620ecc2fb81310b6a1b3a022c4c5098e0f9c23d8c068053)) (q (ReplayFast.packedGroup 6 0x10c202cc05900df16445914059938600940148b3500262c0c33481d30002102449a83f7165a016428684fd0a062c942ad80ed08d22cc454481490b6101664e1801316062cd42668b31148611ac0a9806f0b6100a63358669081201d2009c09d00b200a435482db126614344e7805900521aa428682db126611543f2866b0cda004c0148e8b013200a402c866903de076431e8367015603b42708e488157152454480af0c921944355866902d6352c1c482a9018226d405582f3124e291a04cc02500462ada02cc09900b207bc152800881330fc433481ef0b7a07640f881e5151200044e18aaf013205bc01189b90dba3404058806f106502c64e18a89005209e418d8a4307421f7c706409d83de0272053c0e70db902760f889c280df02ec521402983b202c41f2802902ba02c42de81f1014e00a403780ed063a02dc565809d165101be05885bd03e201bc2a481e503de2abc4e1829b151101be33481ef00dd031607a8a42817f007450a40a7854600a605885b9017e19ac32886ab0cd200a40f780c5015e03044da80a6813b07942ca89c300022abc04e8b370dba168c6808ce71669031605881f103b207bc01480bf0b2a131459489c3000202740628b1f0b462cd4521846511ed03161768aea805300a405880bf018a07940f785bd03e2031c334806f14862abc4e18a890a92315a063c9350cd614dc565810916520f8c4e183f50b2e2c8a062c289070900a60f780b1017e2c7c11286ab0c961a8c33486a9018a249c0148237047227f40f881d913862abc2ca800104ba05bc0db87311a762b12062c66b0ca219a40068a0f014d02fe058865103de061a058c6690cd602c42e786a309de0022055c64d0c9219443548267015502ee4e180f5151102de35584f3056502c60f881ef0d52270c31e85cb165224d41fc83f5165a2c8c200893308b102ae6fc82f30019029e1d58b1e814b08346fc8784812314342f38579123501761a5813f027233c402e8127142e08d40fb81891d3e0812020c16f0c0d00de3478037018e1a2c338866f058900de345866f12da024434780a7008200dc50140418b66029c052868b0c8619044b285fb00e60bd41e285890f5a1c54002888f00820b22053c68f0d0e0f8442a40a580120244347809710b600dc50185b312ca3a9c02840978d1619bc4b64093828e1194050836d03c21d32048c009060a1a3c26b881080f301e4596407b831a2db203cc01d144501de35186ab074e1eaa03ac5a30b9d01c63bc82d30f91003e064800e80df141c4448b2c80db17cc3f7405b80b6029409d406b863e01aa00cc3eb07da0064087406b90220022034c005113901965b0889a80c70014192405f8af20b3a026c14b1d1901260768074808b05bc285403f864213ec408403b80462e641cb4039909600ce3a08a8a805f0d341478008805707441a640298d5e194419e4027893e002200dcaf1042d005e05e801a801f0d5c039800f174d004e00c8013035d004604d8aad00461cf2005c6b1168100065f08017004e300c2a880a1009a3004233814900161f1c5e38027002e300c2a880a10292002c0198bfb0056188c0008c091c2600445dd802f17fe00a401c4001849a009c05f8bab005e2ffc0008acd159e098412d8bfd17f208e4229839b055100ae013801718061544050804d1802119c0a4800b00561232019c017004e300c2a880a1009a30042338149041600cc60440399caa1314668403380de00be0148027017e2eac00b8c030aa202840268c0108ce05240088bbb001601ac5bf8af1005e0fcc60281f103d62f1c5fd80b50416302417584c5017613d47028713049a1bd403c8264805f0284244802b8f9e1e42014c017004e300c2a880a1009a3004233801117760fc40148bff005e0ebc24480490f1d00a601380bf1756005c60185510055009e01c8407002e05240088bbb001601140138bab1a8e227c37685291a2602c2013c03b007200a40268c01004e2ffc1d78011177600bc00b84670292002c0008acd159e11bc01f84c501762f1c3858c79016a24e41b086c31a8a02645fd8b7f00be00cc1488062808b00ec01c804d1802009c5ff83af00222eec00b8467008a2eac0268c0108ce00045668acf007e02ec3b9870a808b0ebc6a38e53085500fe2378451026a1dec35784ad0d6213f201dc04d1802009c5ff83af002e00445dd8bd90a2a087c38f80770c1900e6014804d1802009c5ff801708ce0524602803b16fe00e40268c01004e2ffc00b8467029200a401d840b16fd00a62048029098a01345668acf08de0fb42d185a718121f2c356826104b62ff419a8bf880532f1c126804d1802009c5ff83af00222eec017801708ce052400580b51caa1f843858939007e2dfc05b8bab00be2fec014804480bf05b40268c0103c62fb40b88bf904720dbc10e4045802e0134600800104a6093c12a8bfd17f2302403484730a92153c256841f180900fe63c86e3015500a631e8631014d009e5e38027016e0192013c4c51d15005e0268c0100222eec01f8c05004e11842348c03181200a402f8b7f004206cc36e8ced002e2ffc1ff83b3178e011472a4017807e0134600802708d230240148c0500222eec02f8b7f004206cc36f86c9002d017e01f804d1802009c2308c03081600e60088bbb00162f1c08680b515e21c145d54029980a) (ReplayFast.packedGroup 6 0x940118ec9168e363c3ad86f906a6265200fc013058e2b6c53e806f011e0084012801f00b2286456a89f301da0414224805315be2b5c373855908c223ca047c04f0dca1b9c36886f50ea61d5c5688ae3011e0c2c3be8ae704aa11942478aa302be32c2047ca3901ea2072037ca7d126a004c35586a307120c741d38059009e1b9437386d10dea2a8c3ab8ae715c616f442240598cd6008400f8023143227cc02c8aa4807b08940378993133200f42b6816d00f62d1a037c2e3036a025c6508174809325dc024801d0d5201bc22a407d85f601da037c0131d82001c49a804b003a27442de862513ba35dc4dd89b3044e1aac354824310b5012600384031269001e0038ec1003a001c4e8866b0cd20fc42e785a313ba11942ca804b014600444db89b30092343a003c3f10096004400e80130cd619a4163800715b6173c2ca8b2903d22aec5278ecb1a021b7459b80f5152d001e1f8804b00220fd40038ad5126616440f689f3154a2b9c12a8aa8800f0fd400381e900dd001e025825107f20fd41f8801d0cd619a42e78007156e2af41d9893303da36242cb89ef15862afc51a8a1508ca054c3a540078b2a09441fc83f500260b1c1f886691d961cc46808cc71a761b7459b80ed000e2d242d18503169a1334525846519be2d2a003c1db01da19b433587031266001c07889e48097004400e80130cd619a458789bf15920b1c02586dd1a0201f41f883f5161616440f685cf15563b3473f407d803a1a8c49a840d0ad20022030c6a3053a0022025c0130cd6012c4dc89a3009e014c55589f9004203b450f8b0300b301cc038404b8026037c585866b07e20ecc4998597143e0cc40788a3e809326a40a289ae8023007400881dd165100460ee81d30026007402582c70b5219ac33485cf07e201646238b03155e2bb40248011166a174430b40598cd619a42e783f1002607145818aaf13721b9c37a8059044e2bb40048549091e2cd4316845f091101664dc86e70dea008c0098b0300b2004c581864d0d52189459a80c308fa18b202cccfd00fa122a01ec66b0d5219b473a803d08b90126011866d0c4a227412a866b19fa01160c68960803b002424c804900b2004c33586a30cd201842e78595003a26fc4d980451396168c2d489dd136e3b2c00482e70e62268449c80a9088e273407089bb04da0e942b240459366004c4df844f134200240ed849309421bb475a8d5d011a3b2c13889b6803b0164030893508de007455e83f7156e36d404e84c5008602fa00ec66b0cd2018400985cf0b2a16a42d1846f009201140478db5013a24cc2628043003a02ec50f408f926a0124030866b0cd2173c2ca85a30b5201141fb80b715aa3b2c68086dd01610116237801316262d9c56f809b04aa011417387311aba281449c80a9088e24cc5a98b4901c211a457c8d2d02822b72030c66b0cd2173c014808f00c2016400985950bb2004c0ee809915562a1458d8ac9147e11ac766876a8133026c04c8a7915862a9451a814908d6045c67580f50f29026604c846b08ce2b9c5ad82e7088e282204cc09b013229f451881531a1d026604d81491a1e2b9c51c82550ed5023e024806100b20264047804900b2004c33586690106022c13a826d04e212b42ad85cf157e2c5c5718b6b15fa16541738737140e174c2238b5681330164009866905ba139c0fa830b0a0e156c58b8a9d15c61cec52b408f802619ac334808f01322afc58b8a9d0b9e07742ca8ae31d96340436e8ea501ea295a04cc66902b6156c6498384811f004c3878b3102b60e12030c059135e01842ad89d90096052433586690b9e165402c89b3002626fc4db82e71c1e26842338447139901864d7866b0cd2173c2ca89b3002626fc28384fd01da13144d48145009607d44db81051d962694427873480930264024841d00b226cc4e38013137e01842ca89af028e012c4db82e71c1e268422f80a9088e12b44e6855b08ce2762025c1dd1385012604c841d015e0264030859500b2004c06080490a92156c2ec80130d561a8c1d386490ca2077417d87ab01da02ac025809b1d4a1b743718d010d963b2c5718a7d15a20554072404b80262c1c5428ac9021628fa024c6690a0e13f40248109098a077405585110046004c04780a900961b7436f8ced1a0234ec0638b071d7628fa063cecb03b627ca060c0c90026192432885a90bb20bec0558076815f018402c8ab300262aac04d85a9154a28d46ac80f514f1026602c866b08de102449a809913662af41fb8ab71b6a0ecc2cb84c5017d026603084090b52168c04c80ae816f004c4df83f71615026649a80610b2a004c3358099137e2c6c56483f719ce2c2c680844f0766165c36e89f901fe287a04cc061126a165433586a901320b6c26283e3003a02ec2cb80b707ee26dc17389a0817728641738006816f2b541738a008133016449a84471266026405b8ad507ee26da05bc6a90c9a17842ca86510cda05bc76487311a021b2436e80b1139627341d786c1016602dc26f83c9003a0e044d2852f1c7502de3348978816319a475284eb12f102be00980610b4616a42ca89d516262cfc5b38adf0136094c67382e7198e28142238b5308d2225452940618cd619a403085ce813302644e58031136502ae0768013020a269450f8a19144a34dc506405983d2016204ec66b07fe))) (q (q (ReplayFast.packedGroup 6 0x9e1868006804b173400340238b8a001a00dc009000e00fc00d40218b76001a00fc5c9000d005e00b8c2c8037173418f800506a2006c5cf828d03f6009400f4013802600ea00ecbcf01de2f9a00bcc310a2a2f7200ac3f71269004e25c8950801f11bc4d3400d881e2a7a003c979001a034c003400d8012001c2e1805110b625dc00788ef055a003401b87d50fb61f743978c9f0eca1ed436b871704ee16d44b685db12e60a3c48b80291ab6009c7168c4b0bfa18140508e070e4e07dc3748d47142d00360068050801f014442d80070b8625dc19385f7003a245c007800d801a05dc460400f85ba00dc3ed87dd0dae1c5c7168c4b1ab6387c1308092800f25940038047006e1f5464f87a9042a00cc10a800f0012008c00a8007008e299c0c48013006e1f6c36b8ba716ee08542fd827904721174240862b1335003e0078015808e00dc3ea87b50ade08540038a6703121ea425b400f800e011c53380370faa1ea400987db0dae1d9464f8215001e005a009c007002a0854010802f000e011c01b87d50eca327c0078067002623aa010cb910429005e0c48b77053200e447e4007800a011c01b87d50f52001c03281890f6a226c10a856f096d001e10a8697000e004c03480210011004e10a8047056200dc3ed86d70faa1ea431182150d2e004c03983570d0e1af4015818916ee212c13c86290bfa34d409f813b0086005a015c07306ae17ec2c5858f0ad60f140528d111096116c119819f03aa048409d4007800a011c01b87d50f52085414a807316ee0624032858f00560f1464c8006807714744a8402986be0e3c0a1832e804f09f41ae402580d624d41468b9f047a00941338232804b1acc2b383f10b762a7a001c0030b59008e00186208043000c569401f80060e6a00ec0030c35004e0018c5c801b00740098009000600342fb8c590cba194c32d865f076a0c5471e8d891741007600983090fba1c5c3ea8765193e1cbc00280d3003a007c4bb885b111e23046988673001203241bc89171726347413f88ef06b2017200fc88f1b1e230200ec5c30027011c4b24011861e0022007c1f904ee06240074007852a00141a38073067239a2001c0030822007c001801d165202b40098b0300222cd401080070cd211bc0f581df155e00040118cf50a1a0f9c2ba8595164a0eb476584690e6224e4215850900262c0c00384d70d462a242b28e0f0282151a011c01316062abc001800703be00040b780ed09ae004432686490ca21aac33486a90c9e13146b68a4309aa2b943878b1f02b62b742f1824315da00341138858803b24d400383f3003a2c8a010c00709ae000c35186691112138426282b700f1001e010802300061aa420780071b123aa42ad84548047008c00184210cd619a401285cf00221a8c009806d001100962ca800303d6004400981f303be2abc59a8a4316622c0c000846b02a6383c54440238022000c009866b0d4619a4354863f0046108c2e781f303be07ac2ca801100262abc59a8a4316622ca4581800104aa11ac0a980a30081008e00880130d461aa431f86490c9e2d9c5898a5309aa15845b28b5f04aa11ac0a986250146081c28e850d07e20e42010c00303e62cb2008c011003f07cc00140118022002200ec0030cd63aca008c01d002219ac3348074803b007400186a3084615a200ec0290023127c00186a30022108c2d184aa80232ca4596800303da104459183f31269001e33480948007000c01386a90026000c2e585b914d61a8c31f81ed08a9000e00e8007126a018400f8003003a01240038935009600443348023004207a42de802515b62a5c55d80fb00760b740318009071215240b5402580261a8c312802514fa29e4550803b05ba01dc42285670011009633580fb105a19a4419866d0fe2004c7538b770fd5008e00f81e9003e000c009801d00920b1c0038935009600442de802314fa01645528a19009e1b7436f807f1a76076c4f9813114c628e4026852518ad008e12880230c4a004c16386490ca20094561807d14f2211451a8abf014e3672012c251002619a44dc803b031e1b7437186e505ba1b2c368806300ee0e241408227004a038c55089eb150235dc4228a93153a2c845088131160900965188a5b01ce211452b40238cd22b6c54b8abb004600ec16e806307123554527401f803e1b7400e80110096001c0248003126a16f45948625166a00041288a8901ce2cc44228b1f1a86290a00fc01d000e0124009893516520b1c02980df17462c8a001c013003a01241638007126a012c008866b0cd219b444e800303ea06242de800104a2007c076805300de1b7440b8d010079007e33686691512227404780c510660b8c3fb40038cd219b444e8013003a012416380070096004433586ab0d46007c128804507120c1418e83a7050e06441ac874f0556354c6ae89b9009e000c01080251d920b2c33b87550ebe0b946ce8a7914222a3c05c8070808b012c00e8011000e012400f80450f56023e336889d05ba00ec33584ed14ce2652022c013003a0124163804b0022001c00f825101da014c37286d105060c2c02286690cda227433588cf1d4e231a022c4ed0cda2274009801d00920b1c0258011000e007c12880ed00a61b9436882830cd6011433682e3113901be336889d04a2014c37286d105061b74680866b0006) (ReplayFast.packedGroup 4 0x2f9c0a28013000605bc27a8c1504a2027c2dd8b19001a0fac6198b33075a33da009c0070052002c27a850c800700040ef800717e2002c00e8b850d2207642dd8c1506263a9436e80070052002c27a8b2b1632143400c8003186630b4177825513d22f3c0a88c208017001c2dd8c2f005229ac0058b85002a30a42a0853908f6004c00b800703921a946c384588017006c0ef800103d62fc401882dd00160fb419f85ae8017001c53580290392002c3528057006600dc61984b300be1782018c0070052172402b8055006600dc61980310a7200d42594031800e00cc01b8c3304be07fc39a8c79007202240b78a6b185a00a42e2832308621a9461483af006212cc37d85e701660caa01cc01d07da0234262814101d22f3a01bc47d0c3d00d60148a6b0622001c4ab83228067001c5358029010e022c1f683e906460efc35285e70c2e12cc619402f813e2f9a015c14717cd00a60038021005200140158b8515e209ac5a086a7048e357a015c007004229ac0148c2f003a005461485410a720ecc0f68085011211ec615800b168230cc61886a717ce0df42a7850f042500a6003800900421acc255401d97ce332c00385cd0036001400e8bbf006a03b47238af117de020c0408bad182a037472180bd17ba016c1ab834b0706086c61081191819)) (q (ReplayFast.packedGroup 3 0x7a40004003804e00060048021002200040058003001e12aa000c025000e00040108c6500260034352801f000e0004008802108de29ac7104013800e00040108cf4800f12040048e79000d00466158006801b2d04003400b89ee001a001c6b3000d000600385cd000e000400880288003001c00180010052002c27a85bb07d9000e0f280028003006c22f8c1500020cfc6104001805e00340008251003a00ac696822d179d00360e98003800e1724003801b0052002c27a8003036200340fa85bb05d60fb4619808b010a004a006c1f10019004e04482a9096617bc048400d800e002c0148bcf02062efc05a8bf1005a) (ReplayFast.packedGroup 1 0x14010896d111e008c00189650ada000403d88c08003001c0008b7710b500060f78000800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28828 : (runProg 6 (evenMask 217) (s28828,get4 s28828 0) p28828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h63 h64 h75 h78 h80 h84 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4585 u42 42) u63 63) u106 106) u127 127)
  have u67 := (R (R (R (R Z4586 u42 42) u63 63) u106 106) u127 127)
  have u5 := (R (R (R (R Z4587 u42 42) u63 63) u106 106) u127 127)
  have u69 := (R (R (R (R Z4588 u42 42) u63 63) u106 106) u127 127)
  have good : Claims4 f s28828 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4819,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u5 5),Z6070,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u99 Z1846 99),(R Z7591 u28 28),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2828⟩,⟨⟨(R u71 Z320 71),(R (R Z5374 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),(R Z6302 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2030,(R u121 Z3059 121)⟩,⟨⟨Z564,(R (R Z5585 u63 63) u127 127),Z564,Z564⟩,⟨Z1423,Z6492,Z1423,Z1423⟩,(R Z2291 u106 106),Z3412⟩,⟨⟨(R u65 Z849 65),(R (R Z5831 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1602 u127 127),Z6835,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z2551 121),Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4867 u42 42) u63 63) u106 106) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u69 69),Z6128,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u116 Z1863 116),(R Z7736 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z5421 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),(R Z6346 u80 80),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u102 Z2071 102),(R u126 Z3199 126)⟩,⟨⟨(R u78 Z626 78),(R (R Z5646 u63 63) u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1439,(R Z6536 u28 28),Z1439,Z1439⟩,(R Z2345 u110 110),Z3469⟩,⟨⟨(R u84 Z903 84),Z5954,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1653 u80 80),Z6895,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u116 Z2644 116),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5234 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R Z6192 u75 75),Z1123,Z1123⟩,⟨Z1914,Z7793,Z1914,Z1914⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5472 u42 42) u63 63) u106 106) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z6392,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2128 121),Z3318⟩,⟨⟨Z705,(R (R Z5756 u42 42) u106 106),Z705,Z705⟩,⟨Z1497,Z6588,Z1497,Z1497⟩,(R Z2450 u127 127),Z3524⟩,⟨⟨(R u84 Z945 84),Z5988,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2704 116),Z3826⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z5301,(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,⟨(R u7 Z1149 7),Z6240,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1981 7),(R u121 Z2961 121)⟩,⟨⟨Z503,(R (R Z5543 u42 42) u106 106),Z503,Z503⟩,⟨Z1358,Z6436,Z1358,Z1358⟩,Z2251,Z3353⟩,⟨⟨Z777,(R (R Z5776 u42 42) u106 106),Z777,Z777⟩,⟨Z1558,Z6680,Z1558,Z1558⟩,(R Z2501 u110 110),Z3579⟩,⟨⟨(R u84 Z1007 84),Z6030,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1799 99),(R (R Z7413 u28 28) u80 80),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2766,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4837 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1050,Z6098,Z1050,Z1050⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z7596 u28 28),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,Z2848⟩,⟨⟨(R u71 Z331 71),(R (R Z5378 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),(R (R Z6310 u28 28) u80 80),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2052 u38 38),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R Z5609 u42 42) u106 106),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1427,Z6500,Z1427,Z1427⟩,Z2295,Z3422⟩,⟨⟨Z864,(R (R Z5837 u63 63) u127 127),Z864,Z864⟩,⟨Z1606,(R Z6847 u28 28),Z1606,Z1606⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4888 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z6148,Z1079,Z1079⟩,⟨Z1888,(R Z7743 u28 28),Z1888,Z1888⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z5433 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,Z6356,Z1232,Z1232⟩,Z2075,(R u126 Z3204 126)⟩,⟨⟨(R u78 Z632 78),(R (R Z5663 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1461,(R Z6550 u28 28),Z1461,Z1461⟩,Z2402,Z3475⟩,⟨⟨Z908,(R Z5962 u75 75),Z908,Z908⟩,⟨(R Z1657 u80 80),Z6900,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u116 (R u99 Z2649 99) 116),Z3776⟩⟩,⟨⟨⟨Z141,(R (R Z5248 u42 42) u106 106),Z141,Z141⟩,⟨Z1127,(R Z6200 u75 75),Z1127,Z1127⟩,(R u102 Z1957 102),(R u121 Z2949 121)⟩,⟨⟨Z440,(R (R Z5498 u63 63) u127 127),Z440,Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6406,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2213 u35 35),Z3322⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5760 u42 42) u63 63) u106 106) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1535 126),Z6614,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2454,Z3534⟩,⟨⟨Z958,Z5996,Z958,Z958⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7244 u75 75),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u116 (R u84 Z2710 84) 116),Z3832⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z5309 u63 63) u127 127),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1165 71),Z6252,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1993 7),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z518 u3 3),(R (R Z5547 u42 42) u106 106),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1369,Z6448,Z1369,Z1369⟩,Z2261,Z3372⟩,⟨⟨Z783,(R (R Z5780 u42 42) u106 106),Z783,Z783⟩,⟨Z1574,Z6700,Z1574,Z1574⟩,(R (R Z2506 u80 80) u110 110),Z3594⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6040,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z7449 u28 28) u80 80),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u126 Z2800 126),(R (R Z4774 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4859 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1056,(R Z6110 u80 80),Z1056,Z1056⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z7651 u28 28),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,Z2855⟩,⟨⟨(R u7 Z335 7),Z5393,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R Z6320 u80 80),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u102 Z2057 102),(R u116 Z3105 116)⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R (R Z5613 u42 42) u106 106),(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨(R u84 Z1431 84),Z6516,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u46 Z2302 46),Z3428⟩,⟨⟨(R Z887 u20 20),(R (R Z5859 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6886 u80 80),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u116 Z2602 116),Z3692⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4900 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z6174 u75 75) u80 80),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1897 u5 5),(R Z7760 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u116 Z2910 116)⟩,⟨⟨(R Z386 u80 80),(R (R Z5464 u42 42) u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1265 121),(R Z6364 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2095 57),(R u126 Z3301 126)⟩,⟨⟨(R u78 Z683 78),(R (R Z5669 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6558 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2428,Z3500⟩,⟨⟨Z917,(R Z5972 u80 80),Z917,Z917⟩,⟨(R u1 Z1668 1),Z7005,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u99 Z2659 99),Z3789⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z5271 u42 42) u106 106),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u7 Z1135 7),(R Z6216 u75 75),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u102 Z1966 102),(R u121 Z2953 121)⟩,⟨⟨Z469,(R (R Z5507 u63 63) u127 127),Z469,Z469⟩,⟨Z1322,Z6414,Z1322,Z1322⟩,(R u99 Z2226 99),Z3326⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5767 u42 42) u63 63) u106 106) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6656,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2463,Z3548⟩,⟨⟨(R u84 Z999 84),Z6010,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1751 102),(R (R Z7253 u28 28) u75 75),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2719,Z3854⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5323,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1172 71),Z6276,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2012 71),(R u57 Z3021 57)⟩,⟨⟨Z548,Z5560,Z548,Z548⟩,⟨(R Z1388 u75 75),Z6460,(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2274,Z3378⟩,⟨⟨(R u1 Z817 1),(R (R Z5784 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1581,(R Z6738 u28 28),Z1581,Z1581⟩,(R u57 Z2518 57),Z3614⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z6048,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1818,(R Z7526 u28 28),Z1818,Z1818⟩,(R u126 Z2809 126),(R (R Z4798 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4863 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z6118,Z1067,Z1067⟩,⟨Z1859,(R Z7696 u28 28),Z1859,Z1859⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5411 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R Z6332 u80 80),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u102 Z2067 102),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z5628,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨(R u84 Z1435 84),Z6524,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2336,Z3445⟩,⟨⟨Z897,(R (R Z5868 u63 63) u127 127),Z897,Z897⟩,⟨Z1639,Z6890,Z1639,Z1639⟩,(R (R Z2634 u35 35) u52 52),Z3703⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5212 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z6182 u75 75),Z1105,Z1105⟩,⟨(R u102 Z1902 102),Z7772,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u1 Z396 1),(R (R Z5468 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),Z6380,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2121 121),(R u126 Z3305 126)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5686 u63 63) u127 127),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1487,Z6572,Z1487,Z1487⟩,Z2438,Z3517⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5980,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u65 Z1695 65),(R Z7078 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 (R u84 Z2699 84) 116),Z3806⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5275 u42 42) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1143 7),(R Z6224 u75 75),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R u102 Z1974 102) u110 110),(R u121 Z2957 121)⟩,⟨⟨Z480,Z5517,Z480,Z480⟩,⟨Z1339,Z6428,Z1339,Z1339⟩,Z2247,Z3339⟩,⟨⟨(R u71 Z746 71),(R (R Z5771 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,Z6664,Z1553,Z1553⟩,Z2472,Z3566⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6018,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u99 Z1793 99),(R Z7322 u28 28),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R (R Z2744 u54 54) u61 61),Z3861⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5351 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z6294 u80 80),Z1182,Z1182⟩,(R u71 Z2019 71),(R u57 Z3034 57)⟩,⟨⟨Z555,(R (R Z5576 u63 63) u127 127),Z555,Z555⟩,⟨(R Z1392 u75 75),Z6478,(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2286,Z3385⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5788 u42 42) u63 63) u106 106) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,(R Z6760 u75 75),Z1590,Z1590⟩,(R u121 Z2544 121),Z3619⟩,⟨⟨Z1025,Z6058,Z1025,Z1025⟩,⟨Z1836,(R Z7568 u28 28),Z1836,Z1836⟩,(R u126 Z2816 126),Z4811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4825 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1046 u5 5),Z6084,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z7592 u28 28),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,Z2829⟩,⟨⟨(R u71 Z321 71),(R (R Z5375 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),(R Z6304 u80 80),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2036,(R u121 Z3060 121)⟩,⟨⟨Z587,(R (R Z5586 u63 63) u127 127),Z587,Z587⟩,⟨Z1424,(R Z6494 u28 28),Z1424,Z1424⟩,(R Z2292 u106 106),Z3413⟩,⟨⟨(R u65 Z854 65),Z5832,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1603 u127 127),(R Z6839 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2556,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4869,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u69 69),(R Z6130 u28 28),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u116 Z1864 116),(R Z7737 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2878⟩,⟨⟨(R u7 Z344 7),Z5423,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),(R Z6348 u80 80),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u102 Z2072 102),(R u126 Z3200 126)⟩,⟨⟨(R u78 Z628 78),(R (R Z5649 u63 63) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1440 84),(R Z6538 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R Z2346 u110 110),Z3470⟩,⟨⟨(R u84 Z904 84),Z5956,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1654,Z6896,Z1654,Z1654⟩,(R u116 (R u99 Z2645 99) 116),Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5237 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R (R Z6194 u28 28) u75 75),Z1124,Z1124⟩,⟨(R Z1923 u69 69),Z7834,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z5480 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z6398,Z1288,Z1288⟩,(R Z2131 u106 106),Z3319⟩,⟨⟨(R u7 Z707 7),(R (R Z5757 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1498,Z6592,Z1498,Z1498⟩,(R Z2451 u127 127),Z3525⟩,⟨⟨(R u84 Z947 84),(R Z5990 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1704 65),(R (R Z7198 u75 75) u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R u84 Z2705 84) 116),Z3827⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5302 u63 63) u127 127),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u71 Z1158 71),Z6242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1986 7),(R u121 Z2962 121)⟩,⟨⟨(R Z514 u3 3),(R (R Z5544 u42 42) u106 106),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1363 u28 28),Z6438,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2252,Z3355⟩,⟨⟨(R Z779 u14 14),(R (R Z5777 u42 42) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1559,Z6688,Z1559,Z1559⟩,(R (R Z2502 u80 80) u110 110),Z3589⟩,⟨⟨(R u84 Z1008 84),Z6032,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1805 99),(R Z7418 u80 80),(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2767,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4839 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,Z6100,Z1051,Z1051⟩,⟨(R u99 Z1851 99),Z7601,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z332 71),(R (R Z5379 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z6312 u28 28) u80 80),Z1210,Z1210⟩,(R Z2053 u38 38),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R (R Z5610 u42 42) u106 106),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R u84 Z1428 84),Z6502,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u46 Z2297 46),Z3424⟩,⟨⟨Z873,(R (R Z5846 u63 63) u127 127),Z873,Z873⟩,⟨Z1614,Z6852,Z1614,Z1614⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4892,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z6160,Z1082,Z1082⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z7744 u28 28),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z366 71),Z5439,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z6358,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2076,(R u126 Z3206 126)⟩,⟨⟨(R u78 Z635 78),(R (R Z5665 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1464,(R Z6552 u28 28),Z1464,Z1464⟩,Z2423,Z3491⟩,⟨⟨Z909,(R Z5964 u75 75),Z909,Z909⟩,⟨(R Z1658 u80 80),(R Z6961 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u99 Z2651 99),Z3780⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5268 u42 42) u106 106),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1128,(R Z6202 u75 75),Z1128,Z1128⟩,(R u102 Z1960 102),(R u121 Z2950 121)⟩,⟨⟨(R Z461 u14 14),(R (R Z5502 u63 63) u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6408,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u99 Z2217 99),Z3323⟩,⟨⟨(R u7 Z716 7),(R (R Z5762 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6618,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u46 Z2458 46),Z3545⟩,⟨⟨(R Z969 u67 67),Z5998,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u102 Z1739 102),(R (R Z7248 u28 28) u75 75),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u116 (R u84 Z2711 84) 116),Z3833⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5311 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),(R Z6256 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1997 7),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z519 u3 3),(R (R Z5548 u42 42) u106 106),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1372,Z6452,Z1372,Z1372⟩,Z2262,Z3373⟩,⟨⟨(R Z784 u14 14),(R (R Z5781 u42 42) u106 106),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R Z1577 u63 63),Z6706,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2507,Z3609⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z6042 u80 80),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z7452 u28 28) u80 80),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u126 Z2803 126),(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4860 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R Z6112 u80 80),Z1058,Z1058⟩,⟨(R u116 Z1856 116),Z7656,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2863⟩,⟨⟨(R u7 Z336 7),(R (R Z5396 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,(R Z6326 u80 80),Z1217,Z1217⟩,(R u102 Z2058 102),(R u116 Z3117 116)⟩,⟨⟨(R Z598 u80 80),(R (R Z5614 u42 42) u106 106),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1432,Z6518,Z1432,Z1432⟩,(R u46 Z2304 46),Z3430⟩,⟨⟨(R u84 Z891 84),Z5860,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6887,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2611,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4903 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z6176 u75 75) u80 80),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1898 102),(R Z7762 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u116 Z2911 116)⟩,⟨⟨Z387,(R (R Z5465 u42 42) u106 106),Z387,Z387⟩,⟨(R u121 Z1268 121),Z6366,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2097 57),(R u126 Z3302 126)⟩,⟨⟨(R u78 Z684 78),(R (R Z5670 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1475,(R Z6560 u28 28),Z1475,Z1475⟩,Z2429,Z3501⟩,⟨⟨Z935,Z5974,Z935,Z935⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z7043 u28 28) u75 75),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u116 Z2695 116),Z3801⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5272 u42 42) u106 106),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u7 Z1137 7),(R Z6218 u75 75),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u102 Z1969 102),(R u121 Z2954 121)⟩,⟨⟨(R u78 Z472 78),(R (R Z5508 u63 63) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,Z6416,Z1328,Z1328⟩,(R u99 Z2232 99),Z3328⟩,⟨⟨(R u7 Z723 7),(R (R Z5768 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),Z6658,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u46 Z2465 46),Z3550⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6012,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1757 102),(R (R Z7254 u28 28) u75 75),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2735,Z3858⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z5326 u63 63) u127 127),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1174 71),Z6280,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2013 71),(R u57 Z3022 57)⟩,⟨⟨Z550,Z5562,Z550,Z550⟩,⟨Z1389,Z6464,Z1389,Z1389⟩,Z2275,Z3380⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5785 u42 42) u63 63) u106 106) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1582,Z6744,Z1582,Z1582⟩,(R u121 Z2538 121),Z3615⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6050,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1829,(R Z7527 u28 28),Z1829,Z1829⟩,(R u126 (R u102 Z2812 102) 126),Z4800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4864 u42 42) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1070 u69 69),Z6120,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u116 Z1860 116),Z7701,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2874⟩,⟨⟨(R u7 Z340 7),(R (R Z5414 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z6336 u80 80),Z1222,Z1222⟩,(R u102 Z2068 102),(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R (R Z5631 u63 63) u127 127),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1436,Z6530,Z1436,Z1436⟩,Z2339,Z3446⟩,⟨⟨Z899,(R (R Z5870 u63 63) u127 127),Z899,Z899⟩,⟨Z1641,(R Z6891 u28 28),Z1641,Z1641⟩,(R Z2635 u52 52),Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5221 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R Z6184 u75 75),Z1107,Z1107⟩,⟨(R u102 Z1903 102),Z7783,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u1 Z398 1),(R (R Z5469 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z6382,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2123 121),(R u126 Z3306 126)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5701 u63 63) u127 127),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1490,Z6580,Z1490,Z1490⟩,Z2440,Z3519⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5982,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z7097 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u116 (R u84 Z2701 84) 116),Z3809⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R (R Z5276 u42 42) u63 63) u106 106) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z1145 7),(R Z6230 u75 75),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R u102 Z1975 102) u110 110),(R u121 Z2958 121)⟩,⟨⟨(R u78 Z483 78),(R (R Z5520 u63 63) u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1340,Z6430,Z1340,Z1340⟩,Z2248,Z3341⟩,⟨⟨(R u71 Z751 71),(R (R Z5772 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,Z6670,Z1554,Z1554⟩,Z2485,Z3568⟩,⟨⟨(R u84 Z1004 84),Z6020,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 Z1794 99),(R Z7353 u28 28),(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2757,Z3862⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5353 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1184,(R Z6296 u80 80),Z1184,Z1184⟩,(R u99 (R u71 Z2021 71) 99),(R u121 Z3047 121)⟩,⟨⟨Z557,(R (R Z5580 u63 63) u127 127),Z557,Z557⟩,⟨(R Z1393 u75 75),Z6480,(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2287,Z3386⟩,⟨⟨(R u65 Z843 65),(R (R Z5810 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1591,(R (R Z6783 u28 28) u80 80),Z1591,Z1591⟩,(R u121 Z2547 121),Z3620⟩,⟨⟨Z1027,Z6060,Z1027,Z1027⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z7578 u28 28),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u126 (R u102 Z2818 102) 126),(R (R Z4812 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4828 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1047 u5 5),Z6086,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u99 Z1848 99),(R Z7593 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2831⟩,⟨⟨(R u71 Z322 71),(R (R Z5376 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,(R Z6306 u80 80),Z1206,Z1206⟩,Z2038,(R Z3069 u127 127)⟩,⟨⟨Z588,(R (R Z5588 u42 42) u106 106),Z588,Z588⟩,⟨(R u84 Z1425 84),(R Z6496 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2293,Z3415⟩,⟨⟨(R u65 Z856 65),(R (R Z5834 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1604 u127 127),(R Z6843 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2560,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z6134,Z1076,Z1076⟩,⟨Z1871,(R Z7738 u28 28),Z1871,Z1871⟩,Z2888⟩,⟨⟨(R u71 Z361 71),Z5427,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),Z6350,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2073,(R u126 Z3201 126)⟩,⟨⟨(R u78 Z629 78),(R (R Z5651 u63 63) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1443,(R Z6546 u28 28),Z1443,Z1443⟩,(R u62 (R u46 Z2351 46) 62),Z3471⟩,⟨⟨(R u84 Z905 84),Z5958,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1655 u80 80),Z6897,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u116 Z2646 116),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5239,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R Z6196 u28 28) u75 75),Z1125,Z1125⟩,(R u102 Z1951 102),(R u57 Z2946 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5487 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,Z6400,Z1296,Z1296⟩,Z2189,Z3320⟩,⟨⟨(R u7 Z710 7),(R (R Z5758 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1530 126),Z6600,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2452 u127 127),Z3528⟩,⟨⟨(R u84 Z948 84),(R Z5992 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1712,(R (R Z7199 u75 75) u80 80),Z1712,Z1712⟩,(R u116 (R u84 Z2707 84) 116),Z3829⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u14 14) u38 38),(R (R Z5306 u63 63) u127 127),(R (R (R Z271 u5 5) u14 14) u38 38),(R (R (R Z271 u5 5) u14 14) u38 38)⟩,⟨(R u71 Z1161 71),Z6244,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1987 7),(R u121 Z2963 121)⟩,⟨⟨(R Z515 u3 3),(R (R Z5545 u42 42) u106 106),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1364 u28 28),Z6440,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2259,Z3357⟩,⟨⟨(R Z780 u14 14),(R (R (R (R Z5778 u42 42) u63 63) u106 106) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1564,Z6690,Z1564,Z1564⟩,(R (R Z2503 u80 80) u110 110),Z3591⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z6034 u75 75),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u99 Z1808 99),(R Z7440 u80 80),(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2769,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4840,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1053,(R Z6102 u75 75),Z1053,Z1053⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z7647 u28 28),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5380 u42 42) u106 106),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1212,(R Z6316 u80 80),Z1212,Z1212⟩,(R Z2054 u38 38),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R (R Z5611 u42 42) u106 106),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R u84 Z1429 84),Z6512,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u46 Z2299 46),Z3425⟩,⟨⟨Z882,(R (R Z5851 u63 63) u127 127),Z882,Z882⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6884 u75 75),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2585 u54 54) u58 58),Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4893 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z6168,Z1088,Z1088⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z7754 u28 28),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u71 Z367 71),(R (R Z5442 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z6360,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2081,(R u126 Z3208 126)⟩,⟨⟨Z641,(R (R Z5666 u42 42) u106 106),Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6554 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2425 u63 63),Z3493⟩,⟨⟨Z910,Z5968,Z910,Z910⟩,⟨Z1659,(R Z6996 u28 28),Z1659,Z1659⟩,(R u99 Z2655 99),Z3783⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z5269 u42 42) u106 106),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1129,(R Z6212 u75 75),Z1129,Z1129⟩,(R u102 Z1962 102),(R u121 Z2951 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5505 u63 63) u127 127),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6410 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u99 Z2220 99),Z3324⟩,⟨⟨(R u7 Z719 7),(R (R Z5764 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),Z6626,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2459,Z3546⟩,⟨⟨(R u84 Z997 84),Z6006,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1744 102),(R (R Z7251 u28 28) u75 75),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u116 (R u84 Z2712 84) 116),Z3835⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z5312 u63 63) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1169 71),Z6260,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2007 71),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z546,(R (R Z5549 u42 42) u106 106),Z546,Z546⟩,⟨Z1376,(R Z6454 u28 28),Z1376,Z1376⟩,(R Z2264 u42 42),Z3375⟩,⟨⟨Z811,(R (R (R (R Z5782 u42 42) u63 63) u106 106) u127 127),Z811,Z811⟩,⟨(R Z1579 u63 63),Z6708,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2509 57),Z3611⟩,⟨⟨(R u84 Z1013 84),(R Z6044 u80 80),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z7491 u28 28),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u126 (R u102 Z2806 102) 126),(R (R Z4789 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4861 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,Z6114,Z1060,Z1060⟩,⟨Z1857,(R Z7692 u28 28),Z1857,Z1857⟩,Z2864⟩,⟨⟨(R u7 Z337 7),(R (R Z5402 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z6328 u80 80),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u102 Z2059 102),Z3120⟩,⟨⟨Z599,(R (R Z5615 u42 42) u106 106),Z599,Z599⟩,⟨Z1433,Z6520,Z1433,Z1433⟩,Z2310,Z3441⟩,⟨⟨(R u84 Z892 84),(R (R Z5861 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1634,Z6888,Z1634,Z1634⟩,Z2613,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5198 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6178 u75 75),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1899 102),(R Z7763 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2912⟩,⟨⟨(R u1 Z389 1),(R (R Z5466 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z6368,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2099 57),(R u126 Z3303 126)⟩,⟨⟨(R u78 Z686 78),(R (R (R (R Z5671 u42 42) u63 63) u106 106) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1484,(R Z6566 u28 28),Z1484,Z1484⟩,Z2432,Z3503⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5976,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u65 Z1692 65),(R Z7049 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R u84 Z2696 84) 116),Z3803⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5273 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1139 7),(R Z6220 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R u102 Z1971 102) u110 110),(R u121 Z2955 121)⟩,⟨⟨(R u78 Z477 78),(R (R Z5511 u42 42) u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1336,Z6418,Z1336,Z1336⟩,(R Z2238 u75 75),Z3333⟩,⟨⟨(R u7 Z725 7),(R (R Z5769 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6660,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R u46 Z2467 46),Z3563⟩,⟨⟨(R u84 Z1001 84),Z6014,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1762 u106 106),(R (R Z7256 u28 28) u75 75),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2740 u54 54) u61 61),Z3859⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5330 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z6284,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u99 (R u71 Z2016 71) 99),(R u57 Z3032 57)⟩,⟨⟨Z551,(R (R Z5565 u63 63) u127 127),Z551,Z551⟩,⟨(R Z1390 u75 75),Z6472,(R Z1390 u75 75),(R Z1390 u75 75)⟩,Z2278,Z3382⟩,⟨⟨(R u1 Z825 1),(R (R Z5786 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1584,(R Z6753 u75 75),Z1584,Z1584⟩,(R u121 Z2541 121),Z3616⟩,⟨⟨(R u84 Z1017 84),Z6052,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R Z7530 u28 28),Z1831,Z1831⟩,(R u126 Z2813 126),(R (R Z4803 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4865 u42 42) u106 106),Z35,Z35⟩,⟨(R Z1072 u69 69),Z6124,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u116 Z1861 116),Z7729,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z5416 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R Z6338 u80 80),Z1223,Z1223⟩,(R u102 Z2069 102),(R u126 Z3195 126)⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z5641,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨(R u84 Z1437 84),Z6532,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2342 u110 110),Z3447⟩,⟨⟨(R u84 Z901 84),(R (R Z5871 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1643,Z6892,Z1643,Z1643⟩,(R u116 Z2640 116),Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5222,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z6188 u75 75),Z1108,Z1108⟩,⟨(R u102 Z1905 102),Z7787,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u65 Z418 65),(R (R Z5470 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z6386,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2125 121),(R Z3315 u127 127)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5754 u42 42) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1495,Z6584,Z1495,Z1495⟩,(R Z2448 u127 127),Z3521⟩,⟨⟨(R Z943 u3 3),Z5984,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z7128 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u116 (R u84 Z2702 84) 116),Z3823⟩⟩,⟨⟨⟨Z247,Z5288,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z6232 u75 75),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R u102 Z1976 102) u110 110),(R u121 Z2959 121)⟩,⟨⟨(R Z490 u106 106),(R (R Z5522 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1341,Z6432,Z1341,Z1341⟩,Z2249,Z3351⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R (R (R Z5773 u42 42) u63 63) u106 106) u127 127),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1555,Z6672,Z1555,Z1555⟩,Z2488,Z3570⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6026,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u99 Z1796 99),(R Z7357 u28 28),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2758,Z3864⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5362 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1191,(R Z6298 u80 80),Z1191,Z1191⟩,(R u99 (R u71 Z2022 71) 99),(R u121 Z3048 121)⟩,⟨⟨Z559,Z5581,Z559,Z559⟩,⟨Z1421,Z6482,Z1421,Z1421⟩,(R Z2289 u106 106),Z3388⟩,⟨⟨(R u65 Z845 65),(R (R Z5815 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1600,(R Z6789 u80 80),Z1600,Z1600⟩,(R u121 Z2548 121),Z3633⟩,⟨⟨Z1032,(R Z6062 u28 28),Z1032,Z1032⟩,⟨(R Z1844 u52 52),(R Z7588 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2825,Z4814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u5 5),Z6090,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u99 Z1849 99),(R Z7594 u28 28),(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2837⟩,⟨⟨(R u71 Z330 71),(R (R Z5377 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R Z6308 u80 80),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2047,Z3071⟩,⟨⟨Z592,(R (R Z5608 u42 42) u106 106),Z592,Z592⟩,⟨Z1426,Z6498,Z1426,Z1426⟩,(R Z2294 u106 106),Z3417⟩,⟨⟨Z859,(R (R Z5836 u63 63) u127 127),Z859,Z859⟩,⟨(R Z1605 u127 127),(R Z6844 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2570,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z6136,Z1077,Z1077⟩,⟨Z1885,(R Z7740 u28 28),Z1885,Z1885⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z5430 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,Z6352,Z1228,Z1228⟩,Z2074,(R u126 Z3203 126)⟩,⟨⟨(R u78 Z631 78),(R (R Z5652 u63 63) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,(R Z6548 u28 28),Z1447,Z1447⟩,Z2401,Z3472⟩,⟨⟨(R u84 Z906 84),Z5960,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1656 u80 80),Z6898,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u116 (R u99 Z2647 99) 116),Z3775⟩⟩,⟨⟨⟨Z87,(R (R Z5246 u63 63) u127 127),Z87,Z87⟩,⟨Z1126,(R Z6198 u75 75),Z1126,Z1126⟩,(R u102 Z1954 102),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z436 u75 75),Z5496,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6404,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2196,Z3321⟩,⟨⟨(R u7 Z713 7),(R (R Z5759 u42 42) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1533 126),Z6610,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2453 u127 127),Z3530⟩,⟨⟨(R u84 Z952 84),Z5994,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z7217 u28 28) u75 75),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u116 (R u84 Z2708 84) 116),Z3830⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5308,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1163 71),Z6248,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1992 7),(R u121 Z2964 121)⟩,⟨⟨(R Z517 u3 3),(R (R Z5546 u42 42) u106 106),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1365 u28 28),Z6446,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2260,Z3359⟩,⟨⟨(R Z782 u14 14),(R (R Z5779 u42 42) u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1565,Z6698,Z1565,Z1565⟩,(R (R Z2504 u80 80) u110 110),Z3593⟩,⟨⟨(R u84 Z1010 84),(R Z6036 u75 75),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z7448 u28 28) u80 80),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2770,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R Z6104 u75 75),Z1054,Z1054⟩,⟨(R u99 Z1853 99),(R Z7648 u28 28),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2854⟩,⟨⟨Z334,(R (R (R (R Z5381 u42 42) u63 63) u106 106) u127 127),Z334,Z334⟩,⟨(R u84 Z1213 84),(R Z6318 u80 80),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2055,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z596 u75 75),(R (R Z5612 u42 42) u106 106),(R Z596 u75 75),(R Z596 u75 75)⟩,⟨Z1430,Z6514,Z1430,Z1430⟩,(R u46 Z2300 46),Z3427⟩,⟨⟨(R Z885 u20 20),(R (R Z5852 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6885,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4894,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6172 u75 75),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1895 u5 5) u38 38),(R Z7759 u28 28),(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u71 Z370 71),(R (R Z5444 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z6362 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2083,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R Z651 u69 69),(R (R Z5668 u42 42) u106 106),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6556 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2427 u63 63),Z3498⟩,⟨⟨Z915,(R Z5970 u80 80),Z915,Z915⟩,⟨(R u1 Z1666 1),(R Z6997 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u99 Z2658 99),Z3784⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5270 u42 42) u106 106),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z1132 7),(R Z6214 u75 75),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u102 Z1963 102),(R u121 Z2952 121)⟩,⟨⟨(R u78 Z467 78),Z5506,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1317,(R Z6412 u28 28),Z1317,Z1317⟩,(R u99 Z2223 99),Z3325⟩,⟨⟨(R u7 Z720 7),(R (R Z5765 u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1541 126),Z6628,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2461,Z3547⟩,⟨⟨(R u84 Z998 84),Z6008,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1750 102),(R (R Z7252 u28 28) u75 75),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u116 Z2713 116),Z3837⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z5317 u42 42) u106 106),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1171 71),Z6272,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u99 (R u71 Z2010 71) 99),(R u57 Z3020 57)⟩,⟨⟨Z547,(R (R (R (R Z5550 u42 42) u63 63) u106 106) u127 127),Z547,Z547⟩,⟨Z1378,(R Z6456 u28 28),Z1378,Z1378⟩,Z2273,Z3376⟩,⟨⟨(R u1 Z814 1),(R (R Z5783 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1580,Z6713,Z1580,Z1580⟩,(R u57 Z2512 57),Z3613⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6046,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z7518,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u126 Z2807 126),Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4862 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,Z6116,Z1064,Z1064⟩,⟨(R u116 Z1858 116),(R Z7693 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z5407 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R Z6330 u80 80),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2061,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z615,(R (R (R (R Z5616 u42 42) u63 63) u106 106) u127 127),Z615,Z615⟩,⟨(R u84 Z1434 84),Z6522,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2321 u61 61),Z3443⟩,⟨⟨(R u84 Z894 84),(R (R Z5867 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1637,Z6889,Z1637,Z1637⟩,Z2631,Z3699⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5207 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z6180 u75 75),Z1103,Z1103⟩,⟨(R u102 Z1900 102),(R Z7765 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2914⟩,⟨⟨(R u1 Z392 1),(R (R Z5467 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z6370,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2105 u42 42),(R u126 Z3304 126)⟩,⟨⟨(R u78 Z695 78),Z5673,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1485,(R Z6568 u28 28),Z1485,Z1485⟩,Z2434,Z3505⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5978,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u65 Z1694 65),(R (R Z7072 u28 28) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2697 116),Z3805⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5274 u42 42) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1141 7),(R Z6222 u75 75),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R u102 Z1972 102) u110 110),(R u121 Z2956 121)⟩,⟨⟨(R u78 Z478 78),Z5513,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1337,Z6426,Z1337,Z1337⟩,Z2242,Z3335⟩,⟨⟨(R u71 Z745 71),(R (R Z5770 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6662,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u46 Z2469 46),Z3564⟩,⟨⟨(R u84 Z1002 84),Z6016,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 Z1792 99),(R Z7304 u80 80),(R u99 Z1792 99),(R u99 Z1792 99)⟩,(R (R Z2741 u54 54) u61 61),Z3860⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5342 u42 42) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,Z6292,Z1177,Z1177⟩,(R u71 Z2018 71),(R u57 Z3033 57)⟩,⟨⟨Z553,Z5566,Z553,Z553⟩,⟨(R Z1391 u75 75),Z6476,(R Z1391 u75 75),(R Z1391 u75 75)⟩,Z2285,Z3384⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5787 u42 42) u63 63) u106 106) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1585,(R (R Z6754 u28 28) u75 75),Z1585,Z1585⟩,(R u121 Z2542 121),Z3617⟩,⟨⟨Z1023,Z6056,Z1023,Z1023⟩,⟨Z1833,Z7535,Z1833,Z1833⟩,(R u126 (R u102 Z2815 102) 126),Z4810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4866 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u69 69),Z6126,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1862,(R Z7735 u28 28),Z1862,Z1862⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z342 7),Z5418,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R Z6340 u80 80),Z1224,Z1224⟩,(R u102 Z2070 102),(R u126 Z3197 126)⟩,⟨⟨(R Z625 u5 5),(R (R Z5642 u63 63) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u84 Z1438 84),(R Z6534 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2344 u110 110),Z3449⟩,⟨⟨(R u84 Z902 84),(R (R Z5872 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1650,Z6893,Z1650,Z1650⟩,(R u116 (R u99 Z2642 99) 116),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5225 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z6190 u75 75),Z1114,Z1114⟩,⟨Z1911,Z7791,Z1911,Z1911⟩,Z2928⟩,⟨⟨(R u65 Z421 65),(R (R Z5471 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z6390,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2126 121),Z3317⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5755 u42 42) u106 106),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1496,Z6586,Z1496,Z1496⟩,Z2449,Z3522⟩,⟨⟨(R u84 Z944 84),Z5986,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z7132 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u116 Z2703 116),Z3824⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R (R Z5291 u63 63) u127 127),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨(R u7 Z1148 7),(R Z6236 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1977,(R u121 Z2960 121)⟩,⟨⟨Z499,(R (R Z5542 u42 42) u106 106),Z499,Z499⟩,⟨Z1355,Z6434,Z1355,Z1355⟩,Z2250,Z3352⟩,⟨⟨Z768,(R (R Z5775 u42 42) u106 106),Z768,Z768⟩,⟨Z1556,Z6674,Z1556,Z1556⟩,Z2497,Z3572⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6028,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u99 Z1797 99),(R Z7407 u80 80),(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2761,Z3866⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5373 u42 42) u106 106),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1197,(R Z6300 u80 80),Z1197,Z1197⟩,(R u71 Z2023 71),(R u121 Z3058 121)⟩,⟨⟨Z561,(R (R Z5583 u63 63) u127 127),Z561,Z561⟩,⟨(R u84 Z1422 84),Z6484,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2290 u106 106),Z3390⟩,⟨⟨(R u65 Z847 65),(R (R Z5816 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1601 u127 127),(R Z6808 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z2550 121),Z3635⟩,⟨⟨Z1038,Z6068,Z1038,Z1038⟩,⟨(R u99 Z1845 99),(R Z7589 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2826,(R (R Z4816 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28828 ok28828)
