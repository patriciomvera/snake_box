import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s19197 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228062292) (lf 90117) (lf 90117)) (node (lf 1044936280432214152) (lf 7674638250666331865110) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 9076798002144061571270) (lf 3441003)) (node (node (lf 112711552835717) (lf 720650709317615624) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 7305676355290286866468) (lf 12282405043) (lf 12282405043)) (lf 15638241445) (lf 14362402902)) (node (node (lf 819738705199775878) (lf 127555697967112) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5570617411) (lf 15571026104) (lf 5570617411) (lf 5570617411)) (lf 135255098540210) (lf 94568469331996)) (node (node (lf 2886000675) (lf 720658405899026452) (lf 2886000675) (lf 2886000675)) (lf 14027432077) (lf 3326241) (lf 98964503134260))) (node (node (node (lf 1335435) (lf 128658162139236) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 1044949472826228758) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 122610245066907) (lf 3424633)) (node (node (lf 1695879) (lf 828744803935240200) (lf 1695879) (lf 1695879)) (node (lf 12349513906) (lf 7674638259462424887334) (lf 12349513906) (lf 12349513906)) (lf 8781695141208057757862) (lf 117656804786262)) (node (node (lf 972865490711134344) (lf 1044949471886704648) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15369609349) (lf 7674755370644922777670) (lf 15369609349) (lf 15369609349)) (lf 25233924214) (lf 10469965852)) (node (node (lf 10773348927599370608644) (lf 118757993480212) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16040714443) (lf 3309873) (lf 8486466144289054965814))) (node (node (node (lf 1351813) (lf 963882478497087564) (lf 1351813) (lf 1351813)) (node (lf 96768634470540) (lf 6125057710773940551712) (lf 96768634470540) (lf 96768634470540)) (lf 14967054497) (lf 117656804573195)) (node (node (lf 14026940557) (lf 7453205256490795139080) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 999917875672891430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 130857655943338) (lf 774702706844860440)) (node (node (lf 18143888236565) (lf 7305586270103599759372) (lf 18143888236565) (lf 18143888236565)) (lf 127008023044291) (lf 3547567) (lf 112161729380396)) (node (node (lf 56628540137507) (lf 118760006991892) (lf 56628540137507) (lf 56628540137507)) (lf 6107619411) (lf 3162443) (lf 12483280954))) (node (node (node (lf 221195) (lf 1053968765098475622) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 8191147090228696973344) (lf 12819226795) (lf 12819226795)) (lf 15504023779) (lf 10469212171)) (node (node (lf 29138736029701) (lf 7453232278088559411208) (lf 29138736029701) (lf 29138736029701)) (node (lf 483373) (lf 972886382974910512) (lf 483373) (lf 483373)) (lf 1076488969238724782) (lf 10201464856)) (node (node (lf 4228112407) (lf 8191102043237306908684) (lf 4228112407) (lf 4228112407)) (lf 120410282221763) (lf 3178773) (lf 116560312827956)) (node (node (lf 12416508041) (lf 7305631311597431685142) (lf 12416508041) (lf 12416508041)) (lf 14564368595) (lf 3440987) (lf 102263038017594)))) (node (node (node (node (lf 548875) (lf 126458199326806) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 936849887629803542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9076798002144061472918) (lf 3375473)) (node (node (lf 7527046280383705464964) (lf 101164196724744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 972881984123027492) (lf 12550856883) (lf 12550856883)) (lf 61029808136231) (lf 14630871130)) (node (node (lf 963870385950048390) (lf 8191210127429340741640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 7674737351848366751806) (lf 1663171) (lf 1663171)) (lf 8121147479) (lf 100066027552796)) (node (node (lf 11476967587) (lf 101165136265236) (lf 11476967587) (lf 11476967587)) (lf 6376005711) (lf 3309861) (lf 116560447045686))) (node (node (node (lf 1597603) (lf 128658296356966) (lf 1597603) (lf 1597603)) (node (lf 3288703019) (lf 7010483408616565243930) (lf 3288703019) (lf 3288703019)) (lf 122060489179290) (lf 3539321)) (node (node (lf 2214731789) (lf 8191029983444245594120) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 118759605190694) (lf 34638307680295) (lf 34638307680295)) (lf 15638257893) (lf 9060679792)) (node (node (lf 972878685320454280) (lf 1071984263790706696) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 125358017364100) (lf 972891882009526342) (lf 125358017364100) (lf 125358017364100)) (lf 1720444884563640414) (lf 981870488727535644)) (node (node (lf 125905692565667) (lf 891802890870751252) (lf 125905692565667) (lf 125905692565667)) (lf 8781650092566125297862) (lf 3522871) (lf 1053942376819408950))) (node (node (node (lf 319495) (lf 8634040113371674230868) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 7305649331493499338784) (lf 3288719403) (lf 3288719403)) (lf 1777873) (lf 810731504870522904)) (node (node (lf 1812111379) (lf 1044923083607244808) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 1044939578563608618) (lf 12416622745) (lf 12416622745)) (lf 62129856929895) (lf 100065759117336)) (node (node (lf 18143888187405) (lf 7305604284502109274124) (lf 18143888187405) (lf 18143888187405)) (lf 1035945575395639430) (lf 3227913) (lf 125355869110316)) (node (node (lf 11745419427) (lf 118760543928340) (lf 11745419427) (lf 11745419427)) (lf 14295916739) (lf 3391821) (lf 8486421110491804434490))) (node (node (node (lf 1269899) (lf 128651317149802) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 118759605141536) (lf 16040583343) (lf 16040583343)) (lf 15772475619) (lf 11543085067)) (node (node (lf 46732801187861) (lf 1044926382142177288) (lf 46732801187861) (lf 46732801187861)) (node (lf 368669) (lf 999917876343980080) (lf 368669) (lf 368669)) (lf 1657386792661942320) (lf 918817894920978456)) (node (node (lf 10625473221738958618640) (lf 7674638245168773726220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 129207314768067) (lf 3162391) (lf 126455917625396)) (node (node (lf 15637815461) (lf 6272631657866327261206) (lf 15637815461) (lf 15637815461)) (lf 52232641372183) (lf 3277151) (lf 119860458373196)))) (node (node (node (node (lf 1106053) (lf 14362329174) (lf 1106053) (lf 1106053)) (node (lf 102815948431523) (lf 972881983183503382) (lf 102815948431523) (lf 102815948431523)) (lf 14564384921) (lf 3482023)) (node (node (lf 647215) (lf 118756382769160) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 972886382169604132) (lf 12550824083) (lf 12550824083)) (lf 131407277777123) (lf 15704342535)) (node (node (lf 18143619768329) (lf 972886380290555912) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 8781541996272953114686) (lf 14161600707) (lf 14161600707)) (lf 8523800631) (lf 112160655638556)) (node (node (lf 15235113123) (lf 127553415331860) (lf 15235113123) (lf 15235113123)) (lf 7449731147) (lf 3309863) (lf 126456051843126))) (node (node (node (lf 2483101701) (lf 15704391786) (lf 2483101701) (lf 2483101701)) (node (lf 3288703013) (lf 7305658335394219212826) (lf 3288703013) (lf 3288703013)) (lf 12913148743045081579550) (lf 3359103)) (node (node (lf 3288473609) (lf 6125012661583527231496) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 8781505954281794551846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1630363545429098570) (lf 8043483061248158040088)) (node (node (lf 120407060603027) (lf 792710503452540940) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1044949476315889738) (lf 1630279) (lf 1630279)) (lf 3195139) (lf 6715425585324827770924)) (node (node (lf 12148056197) (lf 936839987327189012) (lf 12148056197) (lf 12148056197)) (lf 7583965201) (lf 3547567) (lf 116560715481146))) (node (node (node (lf 1368199) (lf 116556689244244) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 7305658338692754096160) (lf 3154468903) (lf 3154468903)) (lf 122060287901856) (lf 981868290710913048)) (node (node (lf 5570224147) (lf 828752500516749320) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276699) (lf 1044943976610185258) (lf 105015911276699) (lf 105015911276699)) (lf 69826438324327) (lf 819738703521300504)) (node (node (lf 87971467575436) (lf 7010483400919983849484) (lf 87971467575436) (lf 87971467575436)) (lf 22012362760) (lf 3195149) (lf 11543707692)) (node (node (lf 15503581351) (lf 118761215098900) (lf 15503581351) (lf 15503581351)) (lf 14430134419) (lf 3375445) (lf 8634031091878768312378))) (node (node (node (lf 80999653353768227677749252) (lf 5903588682303826657288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369121227842879504) (lf 972886381901168672) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15772442787) (lf 954862086109429812)) (node (node (lf 30238650343447) (lf 972874285662470152) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216672799) (lf 1071961177267748926) (lf 69823216672799) (lf 69823216672799)) (lf 679987) (lf 963853891194765336)) (node (node (lf 10805813401) (lf 7305766414088694906892) (lf 10805813401) (lf 10805813401)) (lf 8634058124478159274122) (lf 3293463) (lf 12080627764)) (node (node (lf 12416589961) (lf 7674584207470803320854) (lf 12416589961) (lf 12416589961)) (lf 12618104419007622332438) (lf 3375461) (lf 13691125836)))) (node (node (node (node (lf 1597573) (lf 14630649946) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 8191246163922941165590) (lf 129205167022243) (lf 129205167022243)) (lf 52232909905995) (lf 3473779)) (node (node (lf 1695889) (lf 5903633718300100444168) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 1044949473765752868) (lf 3557072917) (lf 3557072917)) (lf 131407143526599) (lf 983051)) (node (node (lf 1261025489527668744) (lf 8191264170624869285896) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15369609411) (lf 8191291221909447508030) (lf 15369609411) (lf 15369609411)) (lf 16577781943) (lf 125354795368476)) (node (node (lf 55528894341157) (lf 792721498568917012) (lf 55528894341157) (lf 55528894341157)) (lf 14027448519) (lf 3178801) (lf 12214845494))) (node (node (node (lf 11074084997) (lf 1032304) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1044939577489866778) (lf 95119232770189) (lf 95119232770189)) (lf 122610245099727) (lf 3473791)) (node (node (lf 5436219409) (lf 6125039683181291503624) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 1044943976341749798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131407411962027) (lf 702645112269930520)) (node (node (lf 981886983818403978) (lf 936825693675880460) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 6912860231) (lf 1044957173300052048) (lf 6912860231) (lf 6912860231)) (lf 3326211) (lf 100067101294636)) (node (node (lf 125905692565637) (lf 104465953177620) (lf 125905692565637) (lf 125905692565637)) (lf 114912791199888) (lf 3293511) (lf 126456320278586))) (node (node (node (lf 1677860873) (lf 117656200872022) (lf 1677860873) (lf 1677860873)) (node (lf 11879702699) (lf 7305676353091263610912) (lf 11879702699) (lf 11879702699)) (lf 6778806339) (lf 83571944390680)) (node (node (lf 945853788618670227) (lf 6494001586253917896712) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 104466155454618) (lf 972881984928333872) (lf 104466155454618) (lf 104466155454618)) (lf 131407344877774) (lf 116558433779736)) (node (node (lf 2214846487) (lf 1044923083875680268) (lf 2214846487) (lf 2214846487)) (lf 99739700883462732043010058) (lf 3244303) (lf 7896026217641687826484)) (node (node (lf 11208532105) (lf 15571025940) (lf 11208532105) (lf 11208532105)) (lf 22817710162) (lf 3359063) (lf 1026922977675739194))) (node (node (node (lf 95118293082253) (lf 7674476113383164837896) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318457409680) (lf 972891879459389472) (lf 97318457409680) (lf 97318457409680)) (lf 195719848542244) (lf 12483387450)) (node (node (lf 84023517546408279848181766) (lf 909828288926007304) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819316910) (lf 118761215950928) (lf 12819316910) (lf 12819316910)) (lf 2023603) (lf 1026904286380720152)) (node (node (lf 2617548835) (lf 1044943974596919308) (lf 2617548835) (lf 2617548835)) (lf 182524299550732) (lf 3178785) (lf 963869284760207412)) (node (node (lf 828759099600830600) (lf 972868789043773462) (lf 828759099600830600) (lf 828759099600830600)) (lf 122610110881943) (lf 3506533) (lf 125358553464916))))) (node (node (node (node (node (lf 155653) (lf 14228111444) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 972874286601994262) (lf 1400875) (lf 1400875)) (lf 8191327264458147414166) (lf 3457387)) (node (node (lf 112711552966797) (lf 738665108095533064) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550840499) (lf 7674638258362913259556) (lf 12550840499) (lf 12550840499)) (lf 127558718603428) (lf 14362001419)) (node (node (lf 963853893275631750) (lf 7305766411889671651336) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6644359235) (lf 130856380727406) (lf 6644359235) (lf 6644359235)) (lf 2023543) (lf 774704905868115996)) (node (node (lf 3422871587) (lf 738672804676943892) (lf 3422871587) (lf 3422871587)) (lf 114362968260748) (lf 3178789) (lf 102266795671606))) (node (node (node (lf 1597579) (lf 15301738596) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 127557845565462) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 122610245001371) (lf 3449251)) (node (node (lf 1695919) (lf 7305586267904576503816) (lf 1695919) (lf 1695919)) (node (lf 12148162724) (lf 1044931881713664038) (lf 12148162724) (lf 12148162724)) (lf 9076843046387410583718) (lf 117656804851798)) (node (node (lf 972878685320454294) (lf 999917873659625480) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 15369674885) (lf 972888583474593862) (lf 15369674885) (lf 15369674885)) (lf 25233924214) (lf 10470015004)) (node (node (lf 11611185315) (lf 127554086502420) (lf 11611185315) (lf 11611185315)) (lf 14966972615) (lf 3391797) (lf 963870383869182006))) (node (node (node (lf 1105927) (lf 1053954471447314508) (lf 1105927) (lf 1105927)) (node (lf 95119165653132) (lf 6272631663363885400096) (lf 95119165653132) (lf 95119165653132)) (lf 1827025) (lf 126452897726475)) (node (node (lf 10805715081) (lf 7674566185375712411656) (lf 10805715081) (lf 10805715081)) (node (lf 12416639157) (lf 1044957170481479718) (lf 12416639157) (lf 12416639157)) (lf 129207784521898) (lf 774702707247513624)) (node (node (lf 18143888236557) (lf 7674521151578461880332) (lf 18143888236557) (lf 18143888236557)) (lf 127008023109831) (lf 3383707) (lf 116559775957036)) (node (node (lf 56628540203047) (lf 127556100014100) (lf 56628540203047) (lf 56628540203047)) (lf 5839151171) (lf 3195211) (lf 7822338323837052616762))) (node (node (node (lf 352267) (lf 126451891175526) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1044931881311010848) (lf 16040452267) (lf 16040452267)) (lf 15772459235) (lf 10470121500)) (node (node (lf 46732801155093) (lf 7674593206973476683784) (lf 46732801155093) (lf 46732801155093)) (node (lf 483357) (lf 972891880533131312) (lf 483357) (lf 483357)) (lf 62129856716849) (lf 10201530392)) (node (node (lf 6375596055) (lf 1044926382410612748) (lf 6375596055) (lf 6375596055)) (lf 129206375243971) (lf 3195157) (lf 117659824472116)) (node (node (lf 15637880999) (lf 7674566193072293806102) (lf 15637880999) (lf 15637880999)) (lf 14497259730) (lf 3473755) (lf 102263038083130)))) (node (node (node (node (lf 286739) (lf 128657222615126) (lf 286739) (lf 286739)) (node (lf 96218878664867) (lf 118759605059606) (lf 96218878664867) (lf 96218878664867)) (lf 9076798001593970114710) (lf 3408241)) (node (node (lf 7527046286980775231620) (lf 891787497707831304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 1044939578160955428) (lf 12282388643) (lf 12282388643)) (lf 65427854647335) (lf 15301640203)) (node (node (lf 1253401) (lf 1044939576281907208) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 972886383914434622) (lf 1728707) (lf 1728707)) (lf 8121147447) (lf 819740902141902876)) (node (node (lf 15235063971) (lf 891795194289242132) (lf 15235063971) (lf 15235063971)) (lf 7449747535) (lf 3162407) (lf 117659958689846))) (node (node (node (lf 7158066364012550996100) (lf 15435956326) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 7305631313796454940698) (lf 26941055131661) (lf 26941055131661)) (lf 120410617757850) (lf 3187075)) (node (node (lf 3288473613) (lf 1044917586049024008) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 7305766428382346068006) (lf 30239992635415) (lf 30239992635415)) (lf 15638249700) (lf 9329115248)) (node (node (lf 1269787) (lf 675616911396077580) (lf 1269787) (lf 1269787)) (node (lf 125358554235012) (lf 127557845958726) (lf 125358554235012) (lf 125358554235012)) (lf 1720444884563640382) (lf 1026906485001322524)) (node (node (lf 12148121765) (lf 936838887815544852) (lf 12148121765) (lf 12148121765)) (lf 1712209) (lf 3391803) (lf 100064014762038))) (node (node (node (lf 581639) (lf 963886876543598676) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 7674584212968361459744) (lf 3288719399) (lf 3288719399)) (lf 14564335777) (lf 918817895927611416)) (node (node (lf 3422724115) (lf 8781370829800298774536) (lf 3422724115) (lf 3422724115)) (node (lf 101717040857240) (lf 8781505956480817807402) (lf 101717040857240) (lf 101717040857240)) (lf 69826572574827) (lf 7896026202248525037592)) (node (node (lf 2214830101) (lf 6125039685380314759180) (lf 2214830101) (lf 2214830101)) (lf 5436399625) (lf 3260681) (lf 126455380754476)) (node (node (lf 12282290339) (lf 999907975236206612) (lf 12282290339) (lf 12282290339)) (lf 14295916691) (lf 3457357) (lf 8633995063081749282874))) (node (node (node (lf 1400971) (lf 8456700016) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 7305766425083811184672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15504007363) (lf 94567329103916)) (node (node (lf 83418980732527781374738436) (lf 828755799051681800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 891817192172601406) (lf 1564735) (lf 1564735)) (lf 202317723467824) (lf 8043735262827291246616)) (node (node (lf 1297054836638056464) (lf 8191147079233580695564) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 8043708269824413548682) (lf 3211543) (lf 128654940913716)) (node (node (lf 12416491657) (lf 6493992586751244533782) (lf 12416491657) (lf 12416491657)) (lf 65426780905495) (lf 3318163) (lf 125358016593996)))) (node (node (node (node (lf 1138821) (lf 125358956118106) (lf 1138821) (lf 1138821)) (node (lf 129204227498147) (lf 1044939577221431318) (lf 129204227498147) (lf 129204227498147)) (lf 14564368537) (lf 3359091)) (node (node (lf 81605370723245044590002182) (lf 999873890375335944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6863008549520194945170) (lf 1044943976207532068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 135805726957799) (lf 15704342539)) (node (node (lf 18143619751945) (lf 8191246156226359771144) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 972888582937722942) (lf 15235342531) (lf 15235342531)) (lf 7986798679) (lf 116558702215196)) (node (node (lf 8338730055520019054755) (lf 855768595756695572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6375989319) (lf 3162411) (lf 128655075131446))) (node (node (node (lf 1409392645) (lf 15704457322) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 7305703371390492999706) (lf 26941055082509) (lf 26941055082509)) (lf 12913288357382309134366) (lf 3383707)) (node (node (lf 5435957257) (lf 828747002958528520) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 7453376409769309945894) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1630363545429098538) (lf 8412417942723020161048)) (node (node (lf 120409073885339) (lf 855760899175251980) (lf 120409073885339) (lf 120409073885339)) (node (lf 5839052867) (lf 999917878088810570) (lf 5839052867) (lf 5839052867)) (lf 3227907) (lf 98967589650476)) (node (node (lf 15369412773) (lf 891809487940616212) (lf 15369412773) (lf 15369412773)) (lf 12396716465226540220432) (lf 3457347) (lf 117660227125306))) (node (node (node (lf 1630343) (lf 8634103164865969160278) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 7674593220167616217120) (lf 4228243495) (lf 4228243495)) (lf 1859683) (lf 1026904286984699928)) (node (node (lf 10403111059) (lf 972867688592605192) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1044949474168406058) (lf 105015911211163) (lf 105015911211163)) (lf 61030076833839) (lf 102264782405656)) (node (node (lf 10537353356) (lf 7305631306099873546252) (lf 10537353356) (lf 10537353356)) (lf 1663051) (lf 3244301) (lf 11543756844)) (node (node (lf 15503646887) (lf 999913472794427412) (lf 15503646887) (lf 15503646887)) (lf 14698569923) (lf 3391829) (lf 963872582355566650))) (node (node (node (lf 81000833945388945089052676) (lf 6124949611188743929864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369155862660497424) (lf 8191246169420499304480) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 1876069) (lf 12214255623)) (node (node (lf 47832447000599) (lf 1044931879700398088) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732412989545260630046) (lf 118760544862278) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1666396739890462770) (lf 981868289704280088)) (node (node (lf 10805813393) (lf 1044939576550342668) (lf 10805813393) (lf 10805813393)) (lf 1679437) (lf 3326231) (lf 7896125296833490157620)) (node (node (lf 15637881009) (lf 972867689532129302) (lf 15637881009) (lf 15637881009)) (lf 12618104422856248573974) (lf 3391845) (lf 13691191372)))) (node (node (node (node (lf 1204359) (lf 14630715482) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1044943975268007958) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1558297154224275530) (lf 3252619)) (node (node (lf 1433739) (lf 6051207670890045292552) (lf 1433739) (lf 1433739)) (node (lf 1387137825643986964) (lf 999917875538673700) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 135805726941383) (lf 1032203)) (node (node (lf 119307817394313) (lf 1044946173351772168) (lf 119307817394313) (lf 119307817394313)) (node (lf 15369674947) (lf 1044949475510583358) (lf 15369674947) (lf 15369674947)) (lf 16577650871) (lf 126454307012636)) (node (node (lf 10773348927599370608674) (lf 101165807435796) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 16040730831) (lf 3211569) (lf 8633995060882726027318))) (node (node (node (lf 1122437) (lf 1032312) (lf 1122437) (lf 1122437)) (node (lf 97318390243469) (lf 7453376403172240179226) (lf 97318390243469) (lf 97318390243469)) (lf 122610177982670) (lf 83571943604235)) (node (node (lf 9731940489) (lf 6493974564656153624584) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 972891879862042662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407411765419) (lf 702645112806801432)) (node (node (lf 8043618171440365453450) (lf 6051207673089068548108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6912925767) (lf 127558248759390) (lf 6912925767) (lf 6912925767)) (lf 3350935) (lf 819749698637578284)) (node (node (lf 8412526040113556504708) (lf 108863999754260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1728595) (lf 3342663) (lf 128655343566906))) (node (node (node (lf 9739988966106397196292) (lf 119854821408858) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 1044928582776078368) (lf 12819243183) (lf 12819243183)) (lf 6778806307) (lf 83571944439832)) (node (node (lf 29138736029715) (lf 828753600028393480) (lf 29138736029715) (lf 29138736029715)) (node (lf 104466155389082) (lf 1044939578966261808) (lf 104466155389082) (lf 104466155389082)) (lf 131407344877742) (lf 125354526933016)) (node (node (lf 4228128799) (lf 6125057699778824273932) (lf 4228128799) (lf 4228128799)) (lf 99740291179273090748661770) (lf 3260687) (lf 102266661453876)) (node (node (lf 15637733541) (lf 130857453862932) (lf 15637733541) (lf 15637733541)) (lf 186922681647124) (lf 3424599) (lf 1035930176393625658))) (node (node (node (lf 112710479126669) (lf 8190984947447971807240) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 8191291205416773091360) (lf 1466419) (lf 1466419)) (lf 23891583012) (lf 102263910498362)) (node (node (lf 84023517546408279781031942) (lf 936849886690279432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819284142) (lf 999913478834339920) (lf 12819284142) (lf 12819284142)) (lf 1859795) (lf 1053925883742339096)) (node (node (lf 2885984291) (lf 1044949472155140108) (lf 2885984291) (lf 2885984291)) (lf 14027432139) (lf 3211553) (lf 8412697181293080428596)) (node (node (lf 1044936280432230564) (lf 6494019608349008805910) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 135804250415303) (lf 3457383) (lf 126458065109076))))) (node (node (node (node (node (lf 286725) (lf 119861129461846) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 855785094336987158) (lf 58827831877675) (lf 58827831877675)) (lf 9076798002144061571222) (lf 3506539)) (node (node (lf 6346382602072256233604) (lf 747672307484491784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170915) (lf 118759605174308) (lf 12148170915) (lf 12148170915)) (lf 1892455) (lf 14362435670)) (node (node (lf 7896026202252887867526) (lf 7674701293364533772296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11880144581317376917571) (lf 130857454469230) (lf 11880144581317376917571) (lf 11880144581317376917571)) (lf 8523817079) (lf 98966515908636)) (node (node (lf 6644097059) (lf 747680004065902612) (lf 6644097059) (lf 6644097059)) (lf 5436465227) (lf 3195173) (lf 837769594705231926))) (node (node (node (lf 1335443) (lf 15301804132) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1071984264730230806) (lf 1417261) (lf 1417261)) (lf 122060489244874) (lf 3473785)) (node (node (lf 927837190414745734) (lf 7674521149379438624776) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12349513892) (lf 891813892429758502) (lf 12349513892) (lf 12349513892)) (lf 9076870068535266164902) (lf 117656804900950)) (node (node (lf 972878684850667656) (lf 127557845450760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125358554316994) (lf 8191264204709729747014) (lf 125358554316994) (lf 125358554316994)) (lf 3080313) (lf 8043735265026314502172)) (node (node (lf 12148056227) (lf 747687700647411732) (lf 12148056227) (lf 12148056227)) (lf 16040714439) (lf 3424565) (lf 1026920779055136822))) (node (node (node (lf 73735) (lf 112158240014412) (lf 73735) (lf 73735)) (node (lf 96768634421388) (lf 6493992592248802672672) (lf 96768634421388) (lf 96768634421388)) (lf 14966988961) (lf 702645106632753159)) (node (node (lf 14027202705) (lf 972865489569316872) (lf 14027202705) (lf 14027202705)) (node (lf 101717107974297) (lf 7305703380186586021930) (lf 101717107974297) (lf 101717107974297)) (lf 1071985919098699946) (lf 98966247473176)) (node (node (lf 15944730714125) (lf 972859992279531532) (lf 15944730714125) (lf 15944730714125)) (lf 963883583311200390) (lf 3178761) (lf 117659287601196)) (node (node (lf 10846928735012479320070) (lf 909835981346619412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14430150867) (lf 3260747) (lf 7896125300132025040954))) (node (node (node (lf 614411) (lf 126452293894246) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 891813892027105312) (lf 12819226791) (lf 12819226791)) (lf 15369789635) (lf 954848891969896476)) (node (node (lf 29139004465157) (lf 972868788104249352) (lf 29139004465157) (lf 29139004465157)) (node (lf 434221) (lf 8191291214212866113584) (lf 434221) (lf 434221)) (lf 202317723713616) (lf 10201579544)) (node (node (lf 6375858207) (lf 7305676342096147333132) (lf 6375858207) (lf 6375858207)) (lf 129207314784459) (lf 3227925) (lf 119858847760436)) (node (node (lf 15637733513) (lf 972865490508840982) (lf 15637733513) (lf 15637733513)) (lf 1761367) (lf 3490139) (lf 116561923440716)))) (node (node (node (node (lf 548883) (lf 14362214486) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 127555698081814) (lf 102816082665643) (lf 102816082665643)) (lf 14564384981) (lf 3441009)) (node (node (lf 385035) (lf 909801896485748744) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 8781505953182282924068) (lf 12282388627) (lf 12282388627)) (lf 13208400242012121219142) (lf 15301959780)) (node (node (lf 18143619768341) (lf 8781505937789120135176) (lf 18143619768341) (lf 18143619768341)) (node (lf 1859779) (lf 8191246185913173721150) (lf 1859779) (lf 1859779)) (lf 8523800679) (lf 102265050841116)) (node (node (lf 11476983971) (lf 936831191234035732) (lf 11476983971) (lf 11476983971)) (lf 5302214727) (lf 3211559) (lf 119858981978166))) (node (node (node (lf 872488965) (lf 15436021862) (lf 872488965) (lf 872488965)) (node (lf 3020251173) (lf 1044923084815204378) (lf 3020251173) (lf 3020251173)) (lf 1826911) (lf 3219847)) (node (node (lf 5435957261) (lf 8781325793804024987656) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 972881984257245222) (lf 34638307581975) (lf 34638307581975)) (lf 1925227) (lf 9329164408)) (node (node (lf 50031738724379) (lf 720652908340871180) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964814980) (lf 1044957172628963398) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 1720444884563509310) (lf 1053928082765594652)) (node (node (lf 11611185285) (lf 792724797103849492) (lf 11611185285) (lf 11611185285)) (lf 7583965263) (lf 3309887) (lf 100064014827574))) (node (node (node (lf 1122439) (lf 1053958869493825620) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 1044925284241145888) (lf 4228259887) (lf 4228259887)) (lf 1777825) (lf 954846692946640920)) (node (node (lf 5570207763) (lf 6125057697579801018376) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 7453376411968333201450) (lf 1531963) (lf 1531963)) (lf 62129856929871) (lf 8043600154838469885976)) (node (node (lf 88521223397517) (lf 6493974566855176880140) (lf 88521223397517) (lf 88521223397517)) (lf 22012362822) (lf 3293449) (lf 128654404042796)) (node (node (lf 15503515811) (lf 127556636950548) (lf 15503515811) (lf 15503515811)) (lf 14698602707) (lf 3178833) (lf 918836586618650682))) (node (node (node (lf 1663115) (lf 630578715964833800) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 972881983854592032) (lf 1450033) (lf 1450033)) (lf 15504007331) (lf 12080021511)) (node (node (lf 83418980840616371656237060) (lf 828759097586614280) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823216705591) (lf 118760007991358) (lf 69823216705591) (lf 69823216705591)) (lf 974947) (lf 8634031073187070640152)) (node (node (lf 1297054836638023696) (lf 891813890684928012) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 8634004080183119200394) (lf 3227927) (lf 12080513076)) (node (node (lf 15637880997) (lf 828752501456273430) (lf 15637880997) (lf 15637880997)) (lf 12618104422856248672326) (lf 3342687) (lf 126457528238156)))) (node (node (node (node (lf 1204357) (lf 126458467762266) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 7674737329858134196246) (lf 129205167038635) (lf 129205167038635)) (lf 119311374647448) (lf 3391859)) (node (node (lf 1187975) (lf 127552475791368) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 972891879727824932) (lf 1482805) (lf 1482805)) (lf 131407277777095) (lf 917511)) (node (node (lf 1261025489527685140) (lf 7674755336560062316552) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14161633475) (lf 1044946176975650878) (lf 14161633475) (lf 14161633475)) (lf 7986667575) (lf 117658213859356)) (node (node (lf 1351717) (lf 738678302235164692) (lf 1351717) (lf 1351717)) (lf 7449731143) (lf 3195179) (lf 12214730806))) (node (node (node (lf 2483200005) (lf 15704506474) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 891813891624452122) (lf 97318390292645) (lf 97318390292645)) (lf 14967070935) (lf 3408255)) (node (node (lf 3288604689) (lf 7305604282303086018568) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 7674737338654227218470) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1630363545428901930) (lf 8486204919017992585240)) (node (node (lf 837755303000948874) (lf 891789696731086860) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 6912794691) (lf 127557846040656) (lf 6912794691) (lf 6912794691)) (lf 3293443) (lf 7822230229749414133804)) (node (node (lf 15369281669) (lf 909823886718533652) (lf 15369281669) (lf 15369281669)) (lf 14027448525) (lf 3162439) (lf 119859250413626))) (node (node (node (lf 1122313) (lf 1035945570495938646) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 8191102054232423186464) (lf 7449468967) (lf 7449468967)) (lf 6913040483) (lf 1035911486239457304)) (node (node (lf 12013756563) (lf 1044925282630533128) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 118759605272624) (lf 102816351084699) (lf 102816351084699)) (lf 131407411994831) (lf 837753101628162072)) (node (node (lf 10738704524) (lf 7674566187574735667212) (lf 10738704524) (lf 10738704524)) (lf 58829979623499) (lf 3162383) (lf 963864886713696300)) (node (node (lf 8486322024707295297670) (lf 127557308121108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14698569875) (lf 3473749) (lf 963872583295090746))) (node (node (node (lf 81000834017446539126980612) (lf 6493884492663606050824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 1044943975939096608) (lf 11879702701) (lf 11879702701)) (lf 23891583074) (lf 12214255627)) (node (node (lf 84022336846697872777953286) (lf 855785093397463048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911309487) (lf 127556637884486) (lf 105015911309487) (lf 105015911309487)) (lf 2023651) (lf 8634103130781108699160)) (node (node (lf 88521156264080) (lf 7674737324360576057356) (lf 88521156264080) (lf 88521156264080)) (lf 182524299550794) (lf 3490073) (lf 918833288486420532)) (node (node (lf 15637815433) (lf 7305658333195195957270) (lf 15637815433) (lf 15637815433)) (lf 119311441748167) (lf 3424613) (lf 13691240524)))) (node (node (node (node (lf 1335431) (lf 14630764634) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 7674755344256643710998) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1558297154224275482) (lf 3375481)) (node (node (lf 1695883) (lf 6124994647185017716744) (lf 1695883) (lf 1695883)) (node (lf 101716973740197) (lf 127557845680164) (lf 101716973740197) (lf 101716973740197)) (lf 9076870068535266394310) (lf 963882479503720524)) (node (node (lf 119309428072601) (lf 972891877848776712) (lf 119309428072601) (lf 119309428072601)) (node (lf 15369674957) (lf 127557845893182) (lf 15369674957) (lf 15369674957)) (lf 135805122822326) (lf 128653330300956)) (node (node (lf 10773348923200854310916) (lf 855771894291628052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13893198023) (lf 3244337) (lf 918834387998048310))) (node (node (node (lf 11074117765) (lf 8412679180088710447180) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 7674737332057157451802) (lf 792728653582860428) (lf 792728653582860428)) (lf 14967054545) (lf 1105931)) (node (node (lf 10805715085) (lf 828750301493461000) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 8191291208715307974694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 130857656139978) (lf 702645113209454616)) (node (node (lf 981886983751221386) (lf 6272568601973985820684) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768159698950) (lf 130857454731374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3482023) (lf 102266124582956)) (node (node (lf 1368103) (lf 114361557975060) (lf 1368103) (lf 1368103)) (lf 5839167571) (lf 3457353) (lf 12483166266))) (node (node (node (lf 684626317392527492) (lf 125352782266468) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040468655) (lf 7305703374689027883040) (lf 16040468655) (lf 16040468655)) (lf 7181492323) (lf 810733703893778460)) (node (node (lf 29139004497941) (lf 7010510420318724866056) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816283967642) (lf 8781505959779352690736) (lf 102816283967642) (lf 102816283967642)) (lf 131407344681134) (lf 126454038577176)) (node (node (lf 6375612447) (lf 7305658327697637818380) (lf 6375612447) (lf 6375612447)) (lf 120410416455883) (lf 3293455) (lf 7822257255745224917044)) (node (node (lf 12416589991) (lf 7305604289999667413014) (lf 12416589991) (lf 12416589991)) (lf 186922681647124) (lf 3359067) (lf 1035930177333149754))) (node (node (node (lf 95118293049477) (lf 1044912088490803208) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1044949473497317408) (lf 3691421747) (lf 3691421747)) (lf 15638241507) (lf 14227767303)) (node (node (lf 118209782161559) (lf 118759604944904) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 127557308973136) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 83570937692184)) (node (node (lf 3422855203) (lf 999917873928060940) (lf 3422855203) (lf 3422855203)) (lf 114912724082829) (lf 3244321) (lf 1035926877858742324)) (node (node (lf 1044931881714614408) (lf 7674611229068567592982) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 119311441649815) (lf 3359083) (lf 128657088397396))))) (node (node (node (node (node (lf 286731) (lf 125358687682646) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 891813891356016662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9076770979996205891734) (lf 3285391)) (node (node (lf 7526974222789667537028) (lf 792708304429285384) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 7305766427282834440228) (lf 12148170899) (lf 12148170899)) (lf 56631493189671) (lf 14630469643)) (node (node (lf 963870386017198214) (lf 972881982243979272) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1630403) (lf 7453376422963449479230) (lf 1630403) (lf 1630403)) (lf 8121147495) (lf 8043591149838238384156)) (node (node (lf 11208532131) (lf 792716001010696212) (lf 11208532131) (lf 11208532131)) (lf 5436465223) (lf 3227941) (lf 112162400469046))) (node (node (node (lf 1597587) (lf 15301853284) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 6051252716781923729434) (lf 26941055131685) (lf 26941055131685)) (lf 122060489244826) (lf 3506553)) (node (node (lf 1140957193) (lf 972859992011096072) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 936849888703545382) (lf 1499191) (lf 1499191)) (lf 9076870067985174806694) (lf 128652189565034)) (node (node (lf 7969822190145161576584) (lf 1044957168468213768) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 116561924341892) (lf 1044946177512521798) (lf 116561924341892) (lf 116561924341892)) (lf 69826438225983) (lf 963856090218020892)) (node (node (lf 15369281699) (lf 792723697592205332) (lf 15369281699) (lf 15369281699)) (lf 16040845519) (lf 3359031) (lf 1035927978309894198))) (node (node (node (lf 188423) (lf 112158642733132) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 7010501426313609642016) (lf 1433647) (lf 1433647)) (lf 1826977) (lf 702645113813434392)) (node (node (lf 1543675923) (lf 8191075019440519381000) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 118759605223466) (lf 12416639129) (lf 12416639129)) (lf 1957999) (lf 8043591147639215128600)) (node (node (lf 1946378261) (lf 7010456379322219577356) (lf 1946378261) (lf 1946378261)) (lf 1035941177349128326) (lf 3211529) (lf 119858310889516)) (node (node (lf 10847144907794593103878) (lf 936857579513495572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14698586323) (lf 3342667) (lf 8043699252721969889338))) (node (node (node (lf 1155211) (lf 128650914431082) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 936849888300892192) (lf 16040452263) (lf 16040452263)) (lf 15369789603) (lf 11543085063)) (node (node (lf 46731190509573) (lf 8191102041038283653128) (lf 46731190509573) (lf 46731190509573)) (node (lf 434205) (lf 1044949474571059248) (lf 434205) (lf 434205)) (lf 202317723713584) (lf 8633995044390051610648)) (node (node (lf 1318945) (lf 7305703363693911605260) (lf 1318945) (lf 1318945)) (lf 129207314800843) (lf 3293461) (lf 125356405981236)) (node (node (lf 12416589989) (lf 1044923084546768918) (lf 12416589989) (lf 12416589989)) (lf 47834326425623) (lf 3162463) (lf 117661435084876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362280022) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 7674701301061115166742) (lf 129204361732267) (lf 129204361732267)) (lf 119311441764505) (lf 3457393)) (node (node (lf 385055) (lf 936823494652624904) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 7674737337554715590692) (lf 12550824099) (lf 12550824099)) (lf 13208400242012121219110) (lf 15435874315)) (node (node (lf 13745439023113) (lf 7674737322161552801800) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 1044943977952362558) (lf 13624729795) (lf 13624729795)) (lf 8523800663) (lf 837755300651417628)) (node (node (lf 12013887651) (lf 118757322309652) (lf 12013887651) (lf 12013887651)) (lf 6375989323) (lf 3227943) (lf 125356540198966))) (node (node (node (lf 1409359877) (lf 15436071014) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 7305649328194964455450) (lf 24741897609229) (lf 24741897609229)) (lf 69825364451415) (lf 3416479)) (node (node (lf 2214731785) (lf 5903651732698609958920) (lf 2214731785) (lf 2214731785)) (node (lf 65424633159703) (lf 1044939578295173158) (lf 65424633159703) (lf 65424633159703)) (lf 61030076604459) (lf 85772107743256)) (node (node (lf 102814874558611) (lf 747674506507747340) (lf 102814874558611) (lf 102814874558611)) (node (lf 125358554316932) (lf 8191291228506517274698) (lf 125358554316932) (lf 125358554316932)) (lf 3162371) (lf 85770363666460)) (node (node (lf 15369347237) (lf 891803990382395412) (lf 15369347237) (lf 15369347237)) (lf 7583965261) (lf 3350935) (lf 112162668904506))) (node (node (node (lf 1237127) (lf 116556286525524) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 6494001599448057430048) (lf 7449485359) (lf 7449485359)) (lf 1712289) (lf 963853892201398296)) (node (node (lf 3422740499) (lf 6493992579054663139336) (lf 3422740499) (lf 3422740499)) (node (lf 11584834533905444192282) (lf 7674737340853250474026) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 69826572574823) (lf 819738703118647320)) (node (node (lf 10738704538) (lf 828750301761896460) (lf 10738704538) (lf 10738704538)) (lf 22012280840) (lf 3178765) (lf 11543642156)) (node (node (lf 12282355879) (lf 936859778536783892) (lf 12282355879) (lf 12282355879)) (lf 14430134467) (lf 3342673) (lf 918836587021303866))) (node (node (node (lf 1155085) (lf 5682227753418909384712) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 1044939577892519968) (lf 62125695672337) (lf 62125695672337)) (lf 15772442819) (lf 12080021515)) (node (node (lf 30238247673875) (lf 7674638242969750470664) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823216672815) (lf 127556101013566) (lf 69823216672815) (lf 69823216672815)) (lf 811091) (lf 954846691940007960)) (node (node (lf 1297054836503805968) (lf 118759604977676) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 8634058123378647646346) (lf 3277079) (lf 12080578612)) (node (node (lf 15637717129) (lf 7305649325995941199894) (lf 15637717129) (lf 15637717129)) (lf 12618104422856248672278) (lf 3514795) (lf 128656551526476)))) (node (node (node (node (lf 1335429) (lf 128657491050586) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 972886381230080022) (lf 129205167055019) (lf 129205167055019)) (lf 1794139) (lf 3424627)) (node (node (lf 1433745) (lf 1071931485487005704) (lf 1433745) (lf 1433745)) (node (lf 3557187621) (lf 8191291207615796346916) (lf 3557187621) (lf 3557187621)) (lf 131407277777063) (lf 917515)) (node (node (lf 1261021641035644936) (lf 972888579313844232) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14295867587) (lf 972891881472655422) (lf 14295867587) (lf 14295867587)) (lf 16577781975) (lf 119857237147676)) (node (node (lf 55528894275619) (lf 747685501624123412) (lf 55528894275619) (lf 55528894275619)) (lf 14027448523) (lf 3244331) (lf 12214796342))) (node (node (node (lf 9463472261) (lf 983152) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 972881983451938842) (lf 97318390292621) (lf 97318390292621)) (lf 14967070927) (lf 3441023)) (node (node (lf 5436088337) (lf 6051252706886319079432) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 972886382303821862) (lf 105015777091735) (lf 105015777091735)) (lf 1630361895557480490) (lf 8633778871607937433624)) (node (node (lf 981870491076804746) (lf 909804095509004300) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5839118407) (lf 1071975472529522768) (lf 5839118407) (lf 5839118407)) (lf 3318163) (lf 8633886968994110799916)) (node (node (lf 125906229502117) (lf 936845484885409812) (lf 125906229502117) (lf 125906229502117)) (lf 14027432081) (lf 3227975) (lf 125356808634426))) (node (node (node (lf 1677795333) (lf 117655798153302) (lf 1677795333) (lf 1677795333)) (node (lf 7449600047) (lf 1044926383752790048) (lf 7449600047) (lf 7449600047)) (lf 7181475939) (lf 83571944325144)) (node (node (lf 14161240211) (lf 6272640657369000624136) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454634) (lf 7305766433879904206896) (lf 104466155454634) (lf 104466155454634)) (lf 131407411994799) (lf 837753102030815256)) (node (node (lf 2214846491) (lf 8191075021639542636556) (lf 2214846491) (lf 2214846491)) (lf 58829174300739) (lf 3211535) (lf 100067638165556)) (node (node (lf 12416508069) (lf 122060286967828) (lf 12416508069) (lf 12416508069)) (lf 1744981) (lf 3490133) (lf 981886980865081402))) (node (node (node (lf 112709673787525) (lf 828739306377019400) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686289) (lf 7674755349754201849888) (lf 11879686289) (lf 11879686289)) (lf 195719848542244) (lf 12482723851)) (node (node (lf 84023517438318590189256710) (lf 891813890416492552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819316918) (lf 118760813297738) (lf 12819316918) (lf 12819316918)) (lf 2023635) (lf 1026904285978066968)) (node (node (lf 1335331) (lf 972886380558991372) (lf 1335331) (lf 1335331)) (lf 1495239061920104460) (lf 3522841) (lf 8043735278220454035508)) (node (node (lf 15637880969) (lf 7674593214670058078230) (lf 15637880969) (lf 15637880969)) (lf 135804653084887) (lf 3457381) (lf 117661971955796)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810634) (lf 972891878788300822) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1558295504352788506) (lf 3408249)) (node (node (lf 1433735) (lf 6493929528659879837704) (lf 1433735) (lf 1433735)) (node (lf 101167217918116) (lf 7305703377987562766374) (lf 101167217918116) (lf 101167217918116)) (lf 9076870068535266394278) (lf 116557293224020)) (node (node (lf 828750302635278472) (lf 8191291192222633558024) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14295867525) (lf 1071984267414585406) (lf 14295867525) (lf 14295867525)) (lf 25233924214) (lf 10469900316)) (node (node (lf 10773348927598900822020) (lf 891800691847462932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14966972619) (lf 3260721) (lf 8634031089679745056822))) (node (node (node (lf 1155205) (lf 8634040108973627719756) (lf 1155205) (lf 1155205)) (node (lf 96768634470564) (lf 1044943975536443418) (lf 96768634470564) (lf 96768634470564)) (lf 1827033) (lf 112159246352395)) (node (node (lf 11879456909) (lf 7305631303900850290696) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 1044949473899970598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 130857656139946) (lf 94568200896536)) (node (node (lf 1286173) (lf 6493929530858903093260) (lf 1286173) (lf 1286173)) (lf 118211393151171) (lf 3514795) (lf 7822257251347178405932)) (node (node (lf 30239724199971) (lf 14497021972) (lf 30239724199971) (lf 30239724199971)) (lf 6107603027) (lf 3490121) (lf 12483231802))) (node (node (node (lf 106507) (lf 1053968764695822438) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 7674638256163890004000) (lf 11745452199) (lf 11745452199)) (lf 7181459523) (lf 10469212167)) (node (node (lf 46731190542357) (lf 7305658325498614562824) (lf 46731190542357) (lf 46731190542357)) (node (lf 483381) (lf 7674737344151785357360) (lf 483381) (lf 483381)) (lf 131407076245678) (lf 128653061865496)) (node (node (lf 2080595991) (lf 7453232280287582666764) (lf 2080595991) (lf 2080595991)) (lf 129206509478091) (lf 3326223) (lf 112162266251316)) (node (node (lf 15637815463) (lf 828750302432985110) (lf 15637815463) (lf 15637815463)) (lf 22817710100) (lf 3391835) (lf 1053944575440011322))) (node (node (node (lf 112710479093893) (lf 675614712372822024) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 7305658340891777351716) (lf 3959873587) (lf 3959873587)) (lf 15369789605) (lf 14227767307)) (node (node (lf 118209782145171) (lf 999900281473581064) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033746499) (lf 122060287705182) (lf 5033746499) (lf 5033746499)) (lf 1728691) (lf 83571340410904)) (node (node (lf 6644080675) (lf 1044957168736649228) (lf 6644080675) (lf 6644080675)) (lf 13758980237) (lf 3277089) (lf 1035926878798266420)) (node (node (lf 1044936280432230536) (lf 7305703369191469744150) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 135804250415255) (lf 3391851) (lf 14227996756))))))
set_option maxRecDepth 524288 in
private def p19197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab407a420984a206041044b2f879a10d42124139826a04e406b84248b2316440e34b2188e22f0a24dc49b07120e4c590449b965e0e1c59244998932126c280431186260c442804be3861a0c9a2c5c1791782162c0e24be185020a7a5efc2f917bb0bec14482dc97b7137c26e8bcb88d2130a5e4c16900e615ee2a8857a975b0c3419544f3874e2eb2182c30509e52f1e23184c2976f2edc0b44baf86e60c9a104cbb50a8a164c1044bad84d2137a104c22904112eae261846308e206ea5aec3a516b92ea601f8084807300e402e4ba584d20be25c9c26901492d16240832a8c671524022462f81820e04044462d860e0caa315cb9d00890c36186830b0a01188e11280848c3709a417d42bf8206146c15d42b9857213e415f45558172155230cc05f175d184e0248b928c2305645d24607871e2eaa2ccc1590b31180e0ac8bc88bfb05645d445fb80be2f2a02dc25117590116022805a838b01240e2407580be01d2104c063041101c602f807086b701941ad433d80960cf207bc04701ed03e602380f881eb011c07a435980ca0d62039c05f00e517d65a2871e8bbb188c2ee45db8c46176a2f7c6230be9172631785c88a67186c29945878c36161a2b2c61b0ac917063158bc68a5f18ac29745b18c5617022bbc5b10aed17962f785e48baf17bc2eb45bf8bde16fa182c611060917de30886028bdb18442fd45cb8c22172a2dec6110b7917ae30885f68a7318cc29c45e98c6617f22d7c5af0bd9173e2d785ce8b1317ac2c445b38c0e17a22bfc6070afd14c631685308b0b18b42c244f38c3213ca29cc61309e50c162d98304801f14e400745358a6a003a299c533001d14c6298800e8a5f14bc0074b6d80d62db25b7c06b16dd0e66029839886d701b41b5408b80ce022a044c06701110db6036836c86df01b41b741d580a20752111c06b0445086e035821a843b01ac10e421f80d6087a5acc06b16b108860358220868f014c1a34101809e0402083c04f020d04260278108810f019c043408580ce0212082c04f0209040e0278102969701a45a5413780d204da09ac069026904ee034813a8693014c1a4434580a60d125afc30f16bd2f5e01d80c2968301445a04bc388de00aa5dac0b117692e9e12680b504e116565d38594971f00dc0268b8e977b014c5e1455597ae1554315857902d916b62f585ac8b8f16bc2e34591801e2ef42c84599818e043407a432d804e0cb2049c09309c616620e3c049038d2f66170870c80bb013402e4bd781720e24049455b8ab6024a5d7cbaf00e92f5622084068b6b16d42a24bd3858e0aea5e8c22504e1170e31685c2979f01ac12c80a48b43024c2d080f686e301b41b84bcd855a15c25e5c02d00e9165e2a485968abf157c0494bc9808a044407b4bc78aaa024a2ccc59904e52e4e5c981c68c2b18bc30a84f2978b0bb43da4bc1808a2f025e1c30706892f06018805a97530444057824b0ae12e7e0228b9a8ae301142b885eb0b2207140058005173d15c6022854d0ae22ea25d0c00f01262e8429845bb8b5e16ea5d7cbaf0125155e2ab8092840f018c1034bbf85be1eea2d5c62f0b552ec603380bf04762ec229dc53b0b9d2ef62f5853497170efc5c5453f8a7e175a5ddc6350bbf18bc2ef46218c4618822aec55d0125174e31785d28c6318cc3188b8297730e6c05245938c56164a2c7c61b0b1d2ede2be85498c3615225dac049176903ee02380930b4203ea3bec7db05be1df25dac02f00b51546316855097672d342f84bb1807a02125d6c063009206045d682090b1a18b42ca4baf8aaa18ac2a7453b812614ec2af45598ab2024a2dbc61b0b6d2eb60c081c697570bfc1f4833c9753016c00180f4974f18b42cd456f8ade024a2b6c61b0ad916862b6861b0ab115be2ad856f01e914de29b85a08ad318ac2b44ba5808e00c405781111737016c307c0930c1e15125b2cb6504e1162e5cd858a974718ac2c545b58c5616d25d0c62d0aad04e60348138973f03d402d8b9d8ad22e6e3158544973315ec2b1c62d0ac52e5e29b8590972b18d42ffc62f0bfd2e4e2c880930a6e157209ec06901a604f25c8c271012616662cc860f8c56155229ec53d0c1d2e3e05d805c971b01a409e4b4f8a0a2d3a2d4c6350a5515062a085a897170f6c2eb85230a7f14fc3134b8996fa150e2a18630970f03f415e4b858a0e147a5c1c5050a59168e31785a28a87150c30e852287db144c19d83ec97030a041504b7f8a0a148a5bec5110a59169e31985a696f70f1420783e296f30b245bbc2830541185e07982b28bbb185c27945758a7e15d22e8c5d10c6617722ecc6330bb12dd616c82db051e08722d2c6230b492dce03d817302a12dc607983ee96df098410d4b6d84be08725b5c3bd07b12da600a8027064d2d9e16c82dd00d60624130821c96cb162c31585988adf181c2b74b6385060a7a5b0c09d014200aa5afc053073a0d1208dc4f509f61012061c0c3009a046c02e45e78c56179a204c25d09bd100e20484f708052d6e036830916b52d760298307068d2d6e1bd839706d50e661cc834496b3063410d4b578a4211dc5aac61f0be718bc2f94b5386aa107a5a8c505094e131c5a7c5210a5618745a6c6330c612d2e06b81369693142c2914b478e3e0b8c3de4b4585d21d3a5a1c3c9079600aa5a0c18d04be075259fc33b0699) (ReplayFast.packedGroup 6 0x49c22489bd0ae201341a588888ae3014c4dd453f8a7e0f62093c9c913a2221c0508095009e010c5a281270ae227e43408a03144602c40f6844f13e60ee44f2803106e60e040ae833912891a06443857107d210b4629868093f310b46298051009e27e455bc3e90d0115c60298051156e014c0278a1713a2014c5708b4500a615c4088844f14e115c61258b450162221c0b18571179a0a9c0298b0b13b3027c17d40038162092c2e085a10a8a000c0224127968a014c443812715e527464ec81f3137d27260298b4513920d2c4e84b45809a2242093c8d7085a314c027804d14160fa42278127168a193a46bc05311ae2bcc1a58af898a32cd40268924966b0d2c59a45fb846631442fd4ae995fe2cec0f98ae88c6318c45bf48d7809a23f22cdc5850b350ce612581790466186403a83390aa6163c0e3424980a20134125824911ad33761758cdb826632ca53dca6706962992539ca7b069629ca4e5c05300a22ada443c88700a6272421f89ca8caf014c4e4801f00220c9c209864b8c960ebc32b48938a3e18942de834c910f221c1a5889299b3007c00889d789520caa4e9c0a1012a0ee2449c89313ae11244e94893888610fc4e84887809a224c026843f11210c0e0268051110a092c180c1f3110d06160ac8612830706140c18538801b122412a85590b6e0cf40068303060203ec15782ab19af147c29c861c8b7f149432c44a588c2120a245c4fb09ea101a077c52506a203462df8626819f092c02185570aba32e42988b970916121c06780d1038a14e4077861d0a3e1962250c4a509ea12824d5c1ed13552d16505811114d128ae00f8011168925264a48a2b028a254a4a4c1490282252266ac53f16d5334e029804f13c2043c4cf4cd188ae32842924ccf8a0a14a2666c45308e9332e1b284bc999305e465c486f90de21c40a288ae90df05240a0886e8c7f013402f80650c7e21dc1bf88f8881f1684320840f0c75331e0268900998b013444a4cc3809e01344554cc1809a23225d0c45508e9266e027804d133503be07880ef1741249e1a58926966f2f042a281c30b812ca6029804f143e2ca41568489162e186c59b499b9312266c444804f009a277e08688a09337013c4c4804d117926264cd8111022626224cdc99b021e277a65fc133029d32f608881131321197608881131319192632e86489977195419d864e986b014c028846109452e760718c3481f32e7407c4cb98496184a65bc4fb09fe064a65ac0d5029d32ce14482d8996309540e34caf874a0d1a656c469098932ae26a8469093932a61bf8ca786120daa210c4211719329602381630ab9328e05e814d010919961ae84388bc717dc2f146498c8e193407486488cbb328c32e80e30cc9328e06f80dd0ce1328630f8c9f8be611d264ec3c50a36140264dc3c90651326622b8474858b0b145c0447989de11e2613c4830082309a64bc51b08010d7e1af8382992b0a1c1514c93899211742584c9181060902196c0150659323e2098c24811700fc0454bcb80da01ac5e54c8d8bde1832645c06700d606dc1214c89835608f2643c1ab0549321603680670705320e1d784e4990301b4034842898ff0bfc5d04c7d969a14aa63dc06d00d62f1c0118013065531e62eb83d898ef131c2954c7585da2d3a514c35509610f6e1df83da932701b403489928c2f145430b499d88ae081425bc355096d264e1e3842a92a3019c03582428923124428045418a7a13920a1c1430a8124ce28589928287050c4ce814512a115064998a28856715041594993856619e629185418a8218a2331c9470cf20b8c331415180ce01a40b88150928f019c03481529267264c0a48946828705040a1893298e700fc0444c71831e06442804c6f8a02064416e4c6d809205e4297439187220bfc244833c98d701941c785c098d30b4c09a4c67895a0872632c50d0a5508d612c823518c7062410d46318c621872630c47b18bf2d542904c53809e314a62ec3cd1811316e2068c1098b3115c23c4c5789ce315629e862497772eec20e4c5380a6100a628c6330aa5313e31580f6989b03545c64c4b8a62151a2d0c0470b41165e2cb8206989308ac623c181040d3116020802a988711ac28c85008b2b09241388595040d09ce27182728213034c0844c2d873a30b25b7c2d316dd31062598c3f85d6080c16b4c3d881a0c9a61dc0bf01112b2e10284cb15952e261768b889873020c0aa4c3788aa11da61ac3bd07b50a7e0d5829e98670f342134c31899614aa617c26105f530b61878346865f17bc3004325864a00641974c2b81820222614c03f06fe309e1848326984b0f1c1f14c2386ca2cba610c28305b9307e2e985f308ea13bc1ec4c1d877a306e2e983d8983311340a74c17836e0a8a60ac2830545304e099815298230f141f14c0f842a0b7225ac4cb0969303623184bc98170d942124c098266109a603c46700550be613082f8980b06ac1514c0388ce11940154c01878e10925ffc06500c612d25fec17301492fee10a84be97f3118c2414bf7842a0b5a5fac28305ad2fce1318bf1831208725f7c6210c012fb622b84b697d70efc20f45b9809216e42db8b97000f156400381c697d300fc043437186120dc25f3c5690a9d2f9623484bc887310e41e684248af7034c09a407180e215ec0b44bc381aa0a0c09a416182c2)) (q (ReplayFast.packedGroup 6 0xc08980af005e03e211cc3d701d507160b380d1015e000c0178053009e08e40e28a06847303440b38003015e00bc0e28053009e07cc50d420982b202bc017811882cf059c0688003022602bc04a805300a2013c00d8011027e05240a08209156a28544ba8a3d02b2021409a8225059a08e45d88237151e2b3c5e0817904a2165a11cc01b026a0b340278053142a014455a8adf0a822ed45e685451612164c6348c47159d08260018149027e034408980af00a60254028804f002210cc1048a0713ea250450d8085044a07cc4ff8541176a153429b82708413006c09f800301a210cc09a814900a60254028801104122a944ae8ab9010e02140f9837f153e2acc0328385055608e41698a7f1556093430842ab83e607b411f420982b2000c063813f003603442198149022602bc0178053008614ec4b6897903e6259c2a08bb50bfa2f342a28547055e0aac4b8856918d2180c4b2806304120d3c2e083c306ae117c182453b803604dc0b380d1009a000c04a804f0022021c042853b176208dc2aa82a511ae047c324843f06fe0f84212455580a6157c1bf81f30aaa2a4c56880650761157e1c2837f0aab014c0f98b268a7714ec04a8011139114ee2a0801b02b204d408980af00a6155429d8389070a2c9421f8b228aab018c0328acd05a62f34583454180a6006c125825304a22b5c6348ac48a77056408980af005e010c5cd4433828204fc08980af00a60254028804f008600444a48a31146a277451f808702b20dfc51d81f300ca0e145198bb50496183a1d8c2510c2107160ac811882cf059c0ac804f00a605742218a1882cf03440018113015e00bc0b386330af9059e0688003022602bc0b4800302ce0524029844912ed059e09f809500220e0404340d180a6013400180d11222071445f8167009a014c02788a302b2031c08680f70ada15f42b985af003602dc0b4813f028222d409b8417087e244c1c48430860705241814239812a004411c8084869f018c0c08530867300cc181c0a900e50716029804d089a2442068c04d00a6034448841c18066051407540d1809a014c001804f1146034408681c081a307140688658838b000c026805311ee071408e890f117e02dc02788a302b2031c02888df00860ce40b4857d0ada16640b082a706050ce60a5800286072764481430182922f220e2c449009a014c48840d18a12147c068834e8383113445f419f98d222ca0b3c449121d049e62a84e48233044407ccbb70089015e1198074801b18942924003824e221c027801f0022067c0018327001a33141a5899113aa0fa461e84130896193c08889a2801b049c00f801100060c9c2098003110e067c1c980a1012a0144027804300ae03e41a583b9131a26c40b183e90c821a8c32786a10a4a0164312800d0a8103e602b8003009a067c443804f10fe0fa434e80a1012a01341dc86a1075e223a02bc011003e000c0938571064e0f84443842d00a6013c205851b00ae0b2a067c24b0912190c3094057910e10b4029804f024e007c0088003064e0f8420584f906521204151402d809e01340ae81631131002e028804d11c602dc45c400982c60ce2001c1270012000c22489d48007221c0cf81270ae2002402b83e907260134001888f02ce0d441c0844b0b7a21b444086250152149435486a30232316c51588828007049c2b88887033e002402b83e902c60e4c02881f3005a000c1c0837f136226dc4e7806505fe002a001c051008624e4497893106f6112c49b892d00ca0444001402d87260dcc02b816303e60fa4028804300be029c067837b089607b401689ad1332269c0e0811117822cdc07c402d814e00b402f8051008607140888003008a26942a382330aa201d20e2c0510086265c19c89948383010c4cc89b5134e044430385b51781033e0e289b680af0dcc027898d0702112c4c8892b1302057402b81f3130d015e027804d10fe029c016899100a22614021833903da260a005c24b0162010c00185590216015c2db80cf067a002c0e080fa838b029c01680511362010c19c89aa8013221c0cf83930ae2013c026834b10fe22541f48009009a059c24088830606013c43f816306e6010c0e283b101720c021d8c53b076507161d8811882cf017c032886d06fe223208cc04d00a222140bc8303009e21fc0b180430abe16bc21986130142027c0268485099e137c44b4009833e0d2c2b8804d112a0c0c0938887009e21fc1f4816300a222141b98393003e00441958119076212ac24281ed0b72220c19e81790012184a08cc04d112a0c0c027887f02c602840218119110202dc1d985cd0bce31ac2e08431111a017c20b8ca910d904660b3811d081a193c35181190aee18a4292419f8ae2049c44380530d02271c029804d111627344de804f1316058c1c480b300a226bc0218555137615642a485870b1e067c255848503da071c0bc89a8833f11cc24089a9006205e45e0819f038a042c14a82a705951556029804d11162734027898b089a267c088865700a6013c4c5804d111604444de8163016610b40218555126a0dfc4e2842518d60f1c2a28a2b178226a22aac053009e262c026888b022226f40b1804300be15544d949d182f207124e4c37f010d26f60288053135e092c4d9c1f3136526ee050805300be019449a8ca913891a0622481268ae3) (ReplayFast.packedGroup 6 0x4421e841305560c9c1b9830102fe03e44bf81f312d505f605780fb000600bc08580d108261044155817c82ff02bc315417d81a210f40ac8003018e015c0288043003e0044193837306f607140f48a2b0602257c4b0895b071a0bfc1f480f90d4615ac2b985250b8614c42dd861f06b205fc0be86070832141c30a41e9818e258c561830317ce03e20e2c05f00ca257a07dc0570006034407d8000800f056405780c7176a092c2a285490ad22e8c301833b066e001a047c05f011d059e1a5802f018e01440218a5314fa059c4aa805f014e07b4525808f82f2023c5e083331895059e0b381ed1495059e0288a53005e010c0bc816706fe07cc53b8a5f00ca0bfc6258bb4811f05e402f80a7178215142b48ba318da03dc19a808f038d04962928119877e14fa07dc4130696047408580fb02320d2c04a8051002207cc55f8a7d041204fc0a4897b185202140f38b31046e2a64032838d07622b4a08cc02f012a014400f801114be2b9c55080af02b20cac515847315062f040bc81190a8e04fc0a4858512d2188c0ce40fb8216047406380b1005e01142a2856901f20d2c02880fb087e2af207dc0f90696058421f805314e62c642fe82a713b10346001800100ae0144068834b021e03ec6288abb03e62b8c0588bb5049615145d181ed152a162c0bc82a71652071a07dc0570006031c068810f009a013c2278121024a110c0e282ab01f5049621683e918a6193a07dc057000600bc000805116762b044be8b3315d2017c17f8bb50a8a31b40f68a9a81a3015c02680d1070e0e3448e81c5122d034607d804d0006013c0688121118a01444728001024a0a9c15689d9120d067e0aa8646824b18ec0ac804d018e010c0cf856f016a04920cfc051009a2394125812591e207cc49240fb809a000c08688c501a3113c02b804d123a0e1c628805111ca000c063800103e6111c4788c531246092c05c816307d21a8432086a30d4a138c07d82ad169d0006001804d00020344092810f11f90496068804f14150346000844d1335000602b8003009e013406888a1018e049446b88fb070e331c128816307d20c1447681e9033e0dcc000804d01a2000c02788a1018e049446b88fb00ae0e1c128816307d20c1447682af0ad61544663805111b6027c04a8043069e28ac46881790a620bfc47c837f10ee02b403a822504f10d3e62d84130c9d067e02680d10006013c45080c7024a235c157856b0ac6067c6638095003e0044193832907ae1204468803501d604fc11cc41302e90006157856b0ac603440268003009e2284063805f000218fc43b837304710c16026804f1142014446d801f0022092c05c85a1081e2ebc31f4251833e0344026812504a2235a157c19f01a2013402b812511ae000c02788a1018e03e4128c44111fd067e068804d024a23ec02b83870006013c45080c700a2236c04f8043023e22f431d80b7033e15b40b0859911ea0a9c17d41e9806a07a4468419f809a013c450815900a2236c021801b0afa15640b4825304a204fc0a088f5033e23aa07ac03300be031c0ac83030152154c2a7856d0a6617040df80f4824b0c141b98003009a034415588770066013c45080c7024a22f4157815906060f942a9856d01ed0c16068804d003e00441938c5b055e112c47e42af809a013c06888a100ae047c32788fd07d210f447f42ab814202541c083b881a3034405780a70142025415583b90702253c225896e8557235c02980d1015e113453d4167812a007c0088329011208e423982250ace16240ce40d1800600bc02285450ad2015c1a58003009e03440b388d71412031c22080f915f5059e0688125809e04942258a0a824b112c0268057009e04942228c5315fe0fa432740d18a8a15a42a38003005e015c028804f009a010c08f863b02ce11245348a0b155207142cc8159018e2bdc1c682ff01a1059e0268003009e047c31d85450ad2151c02b834b005e01440218a6714122a9c2cc8159018e03dc199833701a3034429840f982c60fa407b40d1837e170202bc0f9089a014c57980f900a6059c1558ae10556000c068802f00a6007c00882af021e031c02b83051396092c5da85450a8e2e8c2b1858503da2a440bc81c7090a0d3c1958473046206721a7c239063a12aa11cc095003e00440438327027e08e2182c0531655015e02980571655071600f801106f62d6c612832680af0abc08780b1005e014c4e58bb50a8a151c2b485510b0a07b4548897702f2007c008805704660dcc0ce84730651015e029801d00e601d40a28057044a08ac0e28a2f16de2a02157c053009e285a155c44d01f10716029804f13de2a1c063816082df079c241416783e6014c2268b2a81f3014c07c8a6502ce29740f98a7482cf000c029804f01f22784063805114a20344669801b176a092c2a285930ad205845358167027e05bc4a9894918d204d452c82cd189105be00180d101f2014c0b3813f19a601445288bb50a9a14dc12580b1012a00445e8808482cf014c02789e1018e334c0288a51176a15142b4816114d6151c2c285630aa200bc07583d700a2014c52880b1012a007c008801d14ea28ac193832b14920dcc239817900e606744a98225044e021452c8b6f029d03e600180d100a6014402780af0226059c0e280f902b227d44ff8bb50a9615fc0b740f981a2))) (q (q (ReplayFast.packedGroup 6 0x17cc02284a90a8a194c297845b08e901ce00d80af000600bc0688007021a0564063841507ca313a00dc00f003e004403a89d701a2001c0018009011a006c03983510b7a18942df407381a2000c02b80010012003c046801b00a2059c15581f3069e10f44e983e906e629545308957016201ca046c075000203440078009000e015c001844b03da023466c810f0c7600bc063805108820d3c19983e9157a2a5c6368545176a07cc572408d801e034422580750012015c026801f00220d442de86250882247c1f4808d18b6275a046c5250d4501d603a844d01a101d606880010012001c02b8003003e004400d8659197619541f285070a3e187c31285d30b7a0d441a78c3d02ce19341bd8b2f0ca2017e1df83d88037013408784491185003e068800f001211242268a7c801f000c086800702b203440638057003e004432c800f0656105432683e501ee15cc2d7805f0036148c1c981190861017e2818507186a195200dc00701a2000c0868659001e10541f2863b02b2002406380570a46189430e85bd169a196c2968529072a095c2d080af06a1003e00380d100ae014c0288c5b069e32ec1f483eb0942131c28f861d169a14a432d400b8a8614a2004c00700060024086864b0006002408680070c7602dc0ac805706960004028804d06e6003c005887d11d20dfc48d805f11e6006c01a81e711a9017e086824b0119006e02b82ff009a0d2c02888e9000604340ac80b7000e18ec063800111e6079c46a8c6d0af2052c0b4400f80660c02005c0d1000e000c004810d016e0564063800b063a10541f281448017000c004810d000e034400086590c7602dc02b83870696031c00f801106560f5c1a7833b06660fa41f583e70a3e18740f6800b006a003c00d8c6d0ac2052c075401b80a20134072400f82b201440268cc9014d002e028804d119a07cc0c188cf04960612004c00900ae001c0688001000611341c3834b012a0144026801f002222e4660887103e622ec05c824b00160ca40448c3d08e6120411288b7006a05e421f819d118e16241f486411949002e1a5804d1982002c01a80fa801701341a5887106fe230417f805111723304063800b063a10541f280f8801701940268051117207cc45d824b009a014445c8043095612140f680f5116d0026068844d01a2000c02b80010696002462d804d087e2adc4634009815a00cc1a58051009a010c00f8011064e0dcc0058a2b089a22e445b843f03e6231c00488ba80170d2c2268cc0800f015c001800101a2001c02f8075070e0eac08e8051009a003c00588e111d2019400d80e583e6236200dc04d00a2047445c81590216031c00d80e501ee16842b6824d049215f446e8169027e050463488b081cb013402883e9014f10fc473400f8006015c00080d1000e017c03a811d018e01340218413001e230466080f900ca0bfc51581f3067622dc45d803502f2092c2c8400f81a2000c02b8001000e017c03a810b018e01340b083e9001e0234032843f1231023605b8159018e010c053400f80ae000c06380d102160004003805f00ea007c0088413064e05841f58333016e0564021808d049609540b785730b0216640b481bf001e039c07282c90ce105be02b80b706e60e1c2e783b302da1a7c2738c1d0c1505b662b851e82c302dc0ac814581ee15b42be816c81f3007c008832706e60e1c06380a1013e013402188c11982019417f8a2b116e00d40bc800f0b76171c1c8833d06b6232c24284ad09c1029e053816c81eb05e42c84091972e071a03ac449023a0134461807511de07cc490407582b2013448a838d00ca0144471810b018e010c05a824b0ade0a9c15689d91209017e068801f0022017c03a408f83e605ba02fc0d1028a001c000811d0216000c063805700a20134021837306fe03e402f816102fa238c4618159029202a419c85530aa215b404780f701220ccc07a417d800600cc00380d10002047408580ad03e633040ac830082c3001c000804d02c1017e026805f02c307cc43e40f986fe03440038057009a007c00880f900be21f420984110656190419d84a90c8503e61bf837301a205140038001023a015c001804d003603e446188bb10e20e1c66080b902c2058c0af88c7115e108c0aa813682c300cc02680511172092c0218619046603ea07cc37f06e603440a28007000204740858003018e015c028804d0086006c0ac816110f221cc43a8387016e092c07c80a707d205a443d813f10de108c09b416182b2042c001803301520c020a2c37b02c103ee0f688b681f3056405a85a0811f15ac0478556814f15f42bc856d0b82023e19b80f6800f03ec1558007000600bc0688001023a042c028808f14ae252c0f68161014e29041b981f30bf6293a047c00700ae000c01780d10002031c07c811d0216010c0f98959014e023c0f38a4c81f3001c07d80d10002047402b800301f2029c058894c81f305841b9811d0216031c0a28bb50a8a15a407c8073087a255a0b0c01f002201d6209832680e72ed42a38551005e01cc03a4145805e031c021894d14c6023c0f68a4480e708940638bb50a8a15a40b085470aa200bc021801b003a023c039822b027e05140be81ed145a29bc5b78a5a82fb291c5218c69144d001e07d80570006042c0688001008605f40038159015e00bc08580c7003e) (ReplayFast.packedGroup 6 0xbec13482650941195613e85110bb9152e32a874d0e8e1ce422b83bf0a95195639b87310ca72d24328c5570c3d00362f5800c8c1718fc40d422d83620a8a0a5c14b045a182a1c9c3930c8d193632685248a97142c2a5464f8a3e19365aa8c588c9708c45ab432f865e3162304cc7d0c11156e2ad85b3086114b628783c1085e2eec29645af804a16ba2e7c07f02a90d8609983610b9d08c60ca82a28297115c27382290462052c32346418c821db2324c2e50ec908b62f985ff0c8e08b462c416f82de191e22b84b28b9f173c147464398de158a068c13301a210a2320c2e50e9d18fe1df84d88c7b2fac31dc5e3096118ce27087668c5715243b2453b88b61daa0e2c35500be07142ea812b0bee14ec16e4375875e0dd2311c1330c4518a61a98c928c472d9c151461985d6080c5fa4615879e14022d8c4cb0aed027e14185cd005616c404f82fb17e9184605e860f807e054a303c2dd185e0b62301c4cb0a2214a21cfc39f06d917ee2168c5c8bf315cc62a8b84817b053c0a980bd0111179e1df8b528bb7005c01483268ba30004147448189021d822e7c07f02a516e614782d68b6316e42d845cd80d200842b145c78a0a142c28387a68b870a0c0d982a28b83117426484b28b7f142c28487588b77128c24e81d109b9049e1d781268b73027c10e45b785b20b6c035828e8b6b01a403582da8b630a3c01585af825e158a147c28f052200aa2d0c467032516663ca879319261e422cbc50b0a121e2a2c8cb9902d1162e2658cce8b1311742688c4118c9161e26584e48b0b14640e984610952127a26dc51909b5160627f82d68af310bc667457798ae2dfa2b9c4cf09c915c6251849f0adf0e941a2456d885e14a22b5c5db0bc115a6282850b0f51159e080840a8ac70b7416c826104391586172874a8abf13f416b455985120bd416b455788ae327a2aac5ef08e90abe1578b828aa713442438b9518c90dbe184836e8aa30bec16b454f98be326226ccc9918f217e2222c44505ce1362222c4450e091536268850d0a51152e13e8cd688db074c236454985ca1d1a2a3c7710a8b0b943a9442188ae10822a1c73b0eaa03cc3614541843a0b5a29fc0bd0109103e09b840f05b514ee1018bec8a6f0cec29186250bda123222ac4550a0e2d5a299c4830642301a297c3cd192d138e3a882e50edd138617287488847108c3b844db83a62f4a26cc2e50e01121e22e84d1096103460688c1289030b943a1446d8a3202b222dc2e50e99111617487328867074c253442389a21da2210c47516aa2dfa0accc1f02b10e5e1cb836c88330c3c1ce836c881f04dc5ee43eb877e204a1f3c08104810ee65df876a8767145c25343b196860f8a1cac06d061200aa1c9c6010bde32621c8cb8d02a50e1e3b082df0f610e1616f87be86b30b7c3da435784fa0a6a1a7c17118710cf60718b8a830b0efc0c2433989da147a0c2c18507b10cde0978152866b145c200433388ba141c66b432f8bae17e2180c3010edd059e13981670c6d0c1620884008607133c5a7430185ce1c82124c2490ed90bfe1d084dc8577187c2924237846e1dc2157c2eb02560b62155c12b05d6177413d82d884e71434267852884bf065423d425781f21daa128c831099e20a2124c2e70e3d08de173872283d30f4428041c5877e2fac2e883d883830b9c38441bf803a027c111419f8106054a0c6c33b0919061e265800a830b175c3138b7e82ff12a4241417d89962d3a0b7c5f70c7214aa0b3c62116fd05862678c6482b3187c5bf414b865e11da07dc1af090503d607d80f4828b1d841738712823b03dc250410b831a097c11140fb85ce0b7c38640f985ce1c7207bc26309b903d638282e30eb503be2888b8880e302a403840eb817209ca03ac50900e9032606481c081cf097c5ac40d181a2022400b8019043a028c1b640e5826610a206bc133084e13fc16e40d1812e026410e802906d9033e1d382630149033616f867681970b9433440b78266013a056c2890575029e27e84a281430a0c16c409585be1b12046c7b105c61c4a03ac3bd07e101ce28985090a1e219202bc925166a2caa028c0d70841013e1e38426809b1404186804588da00aa005c5050015010e0c68b6c805b11bc1b184bc8037061c0ea401189b2028c26d400f842a08fa004c03b00b9001e283845519421482001c48919610006000800700ae000c0278009009a0d2c50f82ab128a003c09089e50292044c0cf400f8012013c1a5844f143d0026027804d114d0006224804f000e013400488a50002015c66181f3113e014444e81ed113605e405c8387009a013c028889d089a10fc454802d001e121431e8cb8801f01340278051113a028404f84df019e22b2004c057000e013c0008003013e014400f8011003a00bc1a58a2113ee11344f1865d015e0024209832b064e28ac239837313e205e45e085450a8e16c42a88585060606744a1822503e630a45008a1d044e0e3417f835b18ce27f2004c00700ae013c1a58a210002196400481f31401002631d8007009e015c1a5805113ee2884001802f0002010c1258bb50a8a07b45d189f102f2162c0e3850b066a121c28f852f0c3e03340658614800f001c00180090036043432c80ef003602bc001802f01a2003c003810d0cb218ec0638057008601cc62d834f19760ccc1f5851f0c3e)) (q (ReplayFast.packedGroup 6 0x234246ec06d00d632b246dc1dd0479236627c84fd0939235e5ed84c091ab043c4dc48d185f60b6a1c6c38d18fd029e27c80a691070a2444148cf80da01ac26148cd80d601a461041bf848609140df8bce90db04d4215425b84b602922c8c35d086e10922bec06b00da2f1a043c215001e090c05f80868acb06ac11f43d7894e12aa0b4c5f308f5055e1c08be881db04840fb8122812702e404940e588d212fa064c21105b902ee1d784ea816721b401540af86ca0392054c7530e9605843a74071816602bc52f401d8052008400e80170b7100ce1eb8149006601c462d80bb029202a42968714815302a40a48c250e2d02a60a484130d5d01c60ad8071015205a42be856505ca03b205dc149015203240ab8590806f00dc05d48cb807a30aa464c4cb0965231e1618be08b3f20bc3dc82ed0f2115fe131822289e313c41f8416b82d615fc2cf48c380460ca2460cc71043522fe1698138916727541a589cc88ff04d41cfc015073d0106020802b063622ca127c47f1165024e1278092917b05ec1138594873f009c19442938052009c149830c81a7034c081417f86120e7a024c46102fd011e0238049056922ee5c781f891730d9421548b78ba62e7245ac26d09d522ce02081ba916311ac1a084a2880b13fc27c8404915f133c63a48ad875e139464684748cb70e240b2865a9153118c0bf48a786d21092452c0b907122e42451c04107290f7666a8b7e843f17cc2e9847b05320f720c8c21f0436064425e40f7897603da450c463097d227e55482ad15d922762348bfa8387070c247489b86a612f2086c10f021a232233cc27d0cf20ad2075c24f01d50e3e216838e9133104c1f14897937e23f40878a0a9123025c04c84dc880f01a4036842a81ff03fc20383a3080922161658b0091032214172888090db0a3443640bb81760222447c0c302a9120e2418465064d0ec600083b0911b119c0d381cb0516064a445c1cb032510e621c80a48f9f0c8c3e7488988ce06a4241463f805604bc2db46158a361852039c0730c7d221e4c488bd13be2222442c74300be1d1a0f4c51703d1220e034806b05b90e161c2876e91031d8402f87648c8704c4321487f84b2097425f48718312088224dc0d30201044624d89a1112204444c7449b8936229c08989e48937043408788c4871f0e3c24d462384c2088a0a6c4630c4504a60a6812887470e8c1a345fd955a2b644838a6d0bfa284215fc8710ea10ae615f82b890fb2bb457f852716050db61ea813106da0e7c215436d884a109c1b6813116c10ace28282b316fd21ee17087c090f3212c15048778a320a342804875860e212a439c7c1040a20d2438c2e10f7d21be5968927167121b628d81e890ab120c27e82a290970a14143802a8f9f0c6c3aa428d85160a323d4c425171918be01f862e8c47188c25f47a7967a2c742938b3a851b0a3401547a38f7e0bb43cb47598f820b7c3b84755992a0a8c142802a8847108c3b543d18a360f44146850087db0f0421783ec8e6f10b400547318a362e1a389c083070519c63ee8671167e1f52382c17108a11b0e41d882f1006207408c8b848d530ebc59f46a58a3a1402350c7b105da1e22338c7cf075e1f8232ec7b5085e1eca325c5050cb9188e23184c3074206bc311464980f20552321c3d5084d18fe28388548c47120c11f84a90811182e3ab82ed0eb509a62318215097e182c09982db04d22f7a305c60b042a020c0d782428c17085423184c3097e0e84653415982b230c22b5c51507820d54217814b0ad6106a2e6c101080d16be3c986df01e6202a294c109029d007e00f853b19a214a22a5c133085514a600f84e28693025c17d41fb860e0d22068c4570961027e0ff803903f5007e14182a10586034404f82830546113400f8155043b00f40d28089012e0bec10e8bf4813f0a0c15182a10b5e19c200fc28305460a842d785cd0a52007c04f4529862e195a0a5c42f0c8503460a5828301a214ea0e2c0f3141503460e2814b05120a0c13d80d10c16152c32483bf05ca115c3ab850b19ad0716294814a8333096c17d4159987e191a0a5c0d102b2052c0cc853b038a0b9431f876483331d843fe8743033219320acc14b01a204cc16c82eb0c8214ec0be85468297034431186a1029620e421088308297052c0ac88348297052c32587528297052c31f881c877b0efc1de88048d431ff43a187ff0296200a321c3c116e10346068828309c5182e27f81331812158e223814e8a530a0c240418d8992063226cc43518b9034606884d910650cbe197805e89b32004321860a838b18fc3a340d18a522004068881b0fe6071441940d1906604cc16e856300522004068843706da10ac1dd84d88a5320cc41d86a1103620dc265880f0a1e14a2350c13305b20b7413086a08cbb143c28887a28a5310bc3528529025618d432e82dc8d4b143c21783c1177614a2351c09908751a862e681330ac62dcc00e80a506ba10dc072469f877e0f04425469d876e0ed405245e38bc62d4a321c133079a190a340c4fb079215c2022c46b0089190e321851b0cb119c61f183c9013d19a609982d88c97115c282864a855f10bc157404d8a2e01320a5c4cb02950abe30f861d0bbe2d34157841c8cbb080c2ff86468cb7093405c8b908cb304cc303409f834a06c4161809e8caf06940d8802a84cb) (q (ReplayFast.packedGroup 6 0x1ee24c3c2e30e3111fe174874a8323064426042bd88fe013a140c2810579261627d8424930700fc0aa47018e020ba4171873c856f0bd405240a181a60282140c281056e0a824c0c31f12bd01de1c1842500ee0f524bfc35318011d2638c82e90e9125f616f87b28d730b9c35c497b8f7a0b7c3b6452f886a14ba4bac9750e3125e614482d901a60b024bbc9770f6d25be4b787b692ef0b843a4497585ce1d9a4b8c8211862209a4b7c2df0ecd244e14680b2809b195c1e7804c8c3318745a6861f0bfe244c30c8c30925f0c5c0d6463b8c76139205bc92f016d1c364a3870c92db251c38683e2824705c40a7813d024525ae26a84d7014925a6192832b06120e0a1cec4d519560e745f248c389f20a8a2f1c8c317c908866388220825b04b41e085e31339036606c831f0055259e13a8277014905d604c817491ef30941f183cb07922e34307832890cb07bc47b425d84ba2192067cbd7171e0552000c001019d0f5600083d481670004059470d80021c320d6c00103590a3e000828e8873000421c43e780020f9a488c001122114ce0008532808b0004022404d80020132475c00111d5228e00088a2818b0004062496580022e4a12dc00104b521de000887692c700046014041800201022dcc0010b7121e600088788c7f000431f439580020e52425c00110951f3e00087ce8d3b000434e475580021d52146c001051907fe00081fe8caf000432b45b7800216da4b0c00117f9029600080a480570004015495f80022d0a4aec19511710a7e14182c9053d256e4a48bfa92b30adc0834139827210a24abc20304da32424aac4ef08e9254e626814e929f020c121455f842a157c372494d90fe02fc13c48b985922d8a279c4f305a622e2279c3650da6130423484f2917f302c05784fb117d24be4978c24917f0d9436988bf0851252e2548c26914f00041ea88a7005525260008b20928b06cc5fc43a380f20e8a4a1c21101060c2c000863f05a6054a4a0c00101ae302410883d4927f00941088b8c824f049c28f418d88ba063249ec1b70489249e49382a081e303c40b289329277249c1514939840a0e4a49bc1ab182924d628384c902d924c60418244925f110465f489f913e282a334c2830cd124b610a8c0f05b613f4144861b17f524ae1198b1e924f13fc1f143d783b60f5a48dc4bd0986098c46044cd899a0eb427244af963e2c542578ac88e7f246c598834b164d0e2e085823e81270e2c049461585be1cfa059c61501650f561ea83d3005523d623186c7122d089e290861f0bfe05b411384b287431b941d08bfa914322843af48d591aa23d21d1c2150481033e03580ce82c72e145f785c082370e8c08d415d82ba058c4f3492589562c0248cc46f06d21312461cb5f094d217e1b3885e851f0bdc147860690bf10dc214400396062a1457c8af300062aa2119c85f04651c3627f83c90796195c151449f89f213f424f46eb97520e0a009c0131185122e1d0836a87470e8c24546c789ae2f92074c0e90e1906b60d181ad005503a639182ed0e11037606e86eb01d21b1a02dcaaf00b62b22472c9a3021a279a458c1df021608f2450c2e70e2107565a081d504ce22821fdc3fb104d167627c84ff11dd04ee27e84f909fe31c4085857f093d035606a813a8a2b192c28a87ac8b1f16d45ba446b8a1a24620fac02503e90db628b846a86c30894472424f8592321a0c5c18b049d01c6058807082af145c45840f7874203da060c0c102ad07fe036836083eb00541b6414b8a1e052a039c50500e503ae07381fe8037006c0ff400382f2000c2c7859d03ea03ac56a437f807e0c241bf832883eb0d2c47e81f5160112ee13184bb17e108c6118847a86730ce423a492381e604521f3c2d507ce0a3a15dcc1f0575248666a8522923f09fc30b491d874e1372433c6c90a75219613381fe90c70c94195803f0705217e42f886309a2219a42fc4cb099e217a119c86510d6132443440ab846602ac5b2491988ba1344247443988720d9c0524917898612f413184de8c131824272422f922e08bc49e48758432064a258c3550bc612c2276c45309da31dc25f43f987f2041a380cbd90e01014e0298874922f01bc11789e9046627ea299c0250052176c299832a922b180c5d98c989227132c323403d807a054a1c6c06507191cc60e58730922306dc3aa490f894e131c00549058986090c1d08ca8920700a410d822104c600b23f0c2c905491dde10a8242822b149408a85750c4d11ae235834109391c960d588c681bb1c1c39280dd0eed1c1e06f80e30e0d1e063f082df0f0117e61d785f891ff0a1c60b48fb89921392157c3c1055d23e62658c8286ef0ebc1bb42b385da09fc07982b291ef14a408f46e5842a130a369c36509851b260d78048872f1b2437282ed0da50df61be8c2b00320e5a479c01109be0e8426140c5818a09745dc48ef98e2088a476c4690976127a475c30d188905ae5d3815b02d5239e5ea840a8923124c24848e591be0b843ad47a38f46209c2cf800710751e8e3d1859f000e0fee3c782ed0f6d0fd61fd83f50a01238e39c873d05da1d4a00dc01b040123863d1883a8f4b2d243d2422f91c208bc113893e91c324ec11589ea88370f0420d48df85ca0b7c39e4095812a1b4a45ec2c3170118ee05c88bc88370d5431d841a91a3026c03580691106) (ReplayFast.packedGroup 6 0x6f40c680350f420f0c0cb8561075a147c31285ed07190eb63a282e50ec5065e28f86250bda187c2f9863b032d0e3602a864084fb326440341bd806a1e8428f818d07860fc4165861d0bb218942f681f504fa06f419983bb056a015419d83c10dc2206407983f3085a10943218b5f0206281a15ac80d075a0e320dec0350f42147c31285ed031a0f0c1f881f504fa0b2c30e85a70a7a1b74404882b01e60ad40de8651103e06bc18e87ed075e13ac13688bb04890fc631285ed0c3e17cc0d584a5032f32640cb43c38f42147c30e85d90b4e1b7c2d7880b10520cec27883f107e613bc29b852710690eb60b1895712690e3628f86250bda132412d8127032a06bc630883c86af08fc1228b41117507d63b1876900aa1db20c6c1f5031a0d5c01a87a10a3e18942f6847f0c3201542fa4357831a1e6c01a87a10a3e18942f6871b0e2a015438f41f58f3606360fa82cb031a00d43d08257049206bc28f86250bda0a66439825b88ba058c26489350406123c136823d037a22ea0fac18d01c30c6c19180e0831b00d40c687a10a3e18942f68821032f207c4118055100d063601a87a10a3e187c2f98c99000e20a208dc4610235060e640894082d7142428a40db8042036a0adc02703e902ae12580aa822f241425f404b80960e3208ac06704b50386645891081b7005c29940b5816a05aa048c5b50b710156289818c808f1ff436f88b7101500d602680350d92011c02a805985ca1ce202ac2cb09521b2417286bf0e8a03cc0838a0c808f01342df8035063a1b2402a875f0c82049c2658546806b015402685250c3a189429e864d0596121402385970ca213844b786db100e1e3c34688230d1603cc2668059006a02440418153093604bc49789ec81231fac09384cb104d0166079868b0a4a189c2ba861d0b4e266c14b89230c2e19e408b815b04a605e402c8612808f33443b34035806a169c13e8047078501560268867009a1dac292861d0b4e187c2f982cb090a165c41885af10421b7c3c9869308b209f415a80550532038423c81830121015613e893304a606f429286270aea189429e861f0b460d5c08a8117032a065c0ad805500b2184c0fc83ad11690246292861d0b4e165c2d786df0f261a4c3488933056a036c29a82530121116622c84748c9b0134222804d0d92095c29282c58c3e17cc64c8974809b013432687090586267416287e112ee1ccc0ca850b0c9d1c265bc804c8c9b093c026463b83661292026c63b009a0b0c3848195036619344bb47098c7601340568c5b1346231c399850b0a3e187c60f804912ed013631d80ad119a0a0c3848c1503622d9c097804c8e1318ec3cd8c15032a06cc32687488c7702b449b8c5b0e4a1b2431d878f1046142c5a4861d169a1d7231dc7250c76187c357c51f16fe142c3cc463b983e1ff431d87fe85d31abc17486be8caf1c2417487388c331d1417487148663147c30f8c1f0ff90b863c182e30e1102b619880ad058622f438085970a3e187c2e9874112ee06cc252861905c21ec45b587b28c331d0c5b58744894b251c3e742c38e9a0b843dd40ad815a0cc41618281094a007c2cb87f91242201a252c28109490b0e1618283119a0cc430c82a3062e2d9c09786568c330b0c18e84a586621e6c3a485f5015a165c28f86190e450b0e056879e850312a425240ad850614640e982c3050202b23cfc28306620a8c0d981b116ee07b40eb8329060e265c5f984a08e83165c2a747118e220ba43a0479b8e9a0ba438e46ed8f5e0b8c38846e78f760b8c38e4331926e1c9436483310dcd18ee401863b0f111b9e2cb851f0c3a2d3437385970a3e18742d3861f0ba61bb460f8b6b10a51bb642686ed0f3d0cc644987250b2e24dc0d586c9180a251c48f85210c3a2d3419886e78a9e1d7441143318b2e20c419888430dce20fc3e582b30f35224e3928597126e1b242c6854f0dbe20d43dd880b05661e4a198c4fd09f2147c312853d0c3e172464183af11260de4263833100de129c45888d884eb09141218275044526be4b0814e935b0c7c3aa49a5862e26a2350c6a11005261e1168bac8fa306940d883b08ddb1f44376497183620a9248fc317109123261418bad0362305243cc3411349212618f884a8c77142c28f86250a7a187c2ff864f08ae05f426585b111920bb431d47d18fa22124176891e89e303cc27886168ebb0fec4b84735859221e230ac6150e6a0b843ae461585ca18522b0c5610ed116364c387b68acf0834135453183a2117e48e85668787036c2d380f30c2e0ad40bc8253038e1634298845f078614e24d5c435134d08ee11d8c3a90e71da4173871a871713dc27d85ba83fb0e2c0fe47a18a0e1e822bdc2830b11100e1e68c33084a15ec20c84028ea721cc3a949a9854a06c443c49a7879a190c2b349a589fe0a1c2e648df90f61d4a399c78305c21ce21b0c8df06c21cca391c72305d21d4a4d1c74305c21ec24d0c0fb09fa305a3d0c5090a161e824cfc12f183125fe2c584b5085a25fa4cec1b30fc1266e291861f0b460d5c3c7474f8e9e0b843de44a5836612924ccc42d07561c124cbc26517e9265604b81d1013d025644380949323026413c498f851216224c6cb2f083214ba4c5c1b5034e00aa232c95f11310f4623183d081ff146c07f411b88ca046a4c4c76905be1ee23a5c74b05c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d603a844500ea0154103803480eb01540908075063a051c28585210c3a2d34312853d0c3e17fc2e98249028a08dc2658603186205b45ff84e505e20bbc05c83890302017c09e418187ca105c2ad865f05ce19b20a3c035069e0482056c17102a901d603a803500aa048428580ad028e06042a78125102506061e6854b03fe19620a3c50b0a9e25ba056c5210c3e17cc5bd80ac827b1d941738716824300d402a814704520604208817102aa053c01b812104aa04f410e8c1484ab1044597843506fa1c120c0c50b0a9e06043a44229828e096c22242078822142c2a38641045214820a3c20700aa00d4208850b04e209f40a381b705320a7c04686ed0a3e187c31285d30a7a094447c8254853310d460a8402828f09f4138820700aa142c01a85210a16187c14c854f0be602b438c814710250a662088435053e100a13ec2710a16228428f86250a7a092447c823684e300d4127825b840e015428580350a42104430f85d30bfe089c12882291006095602f881c84a31ffc02f8818845318745a686250a7a132c301899909c9089e5978435079a089c20c8334844f1364597897b0c522622103cc5b00a906060c08700840b1f9402f87e883eb0b7c3d741bd985205520a3c5d3028e0f6a0c0c1b3117105ee31f817b005501560c0820700aa00d416481b316c61c04164820480ab01540c0844480ab060410386c90a16148431285ed03ea06f4173871f00aa1c6a103c6530302081c01a824f0e91051e2ef87eb028e179a103c18100e908160db82a483bf262c02441c182e2055403e8c39193622620c0c0350a16148430f8181038226740b881550ba6077c1b08cbf077a0f620efc06f0b9230e460e880d00861f9a0e0c19d0a16148431285ed0fee09c44ce86c9090106760a881711132104c0aa814f02120c8c18e812112be00dc07688888303142c290861f0bbe17cc01a818102e222642098c8f077605540a7812b1932204c5a9841d0fd610b41c08704832f267401a41818ba6155c3fc8b6b100d05ee097828e809b0e543894035806a01343c9405d8d9206bc1ab404d806a01740268656813f07043ab404d806a027c026805d02f606cc60a818082f700d402e817b0e65060639c87950f2208143c1417b803e1e3a04fc03500ba016602c875680bb089401a86730cea1e5429286250c3a14f45a68799008f132c2d8817d0b16196c2724035806a011c3cd8035013e011e01a8831008e05ec410853b009a06cc4148835115e0e32023c0351062142c023804d035620a402e882110aa20d412888af024e1eec3f782b516c50176026805c808f00d4418850b0a3e189429e82cb008e20840d786c906ae09b427382511069011e01a850b008e0cc20bdc01f0585027e38e82e70ed606ac60a86e680bb147c30f85f3174220a201ac17b006a01740d9809f02ef3054380409f82f60174285851f0c3a2d3430f85ff006a26840d9804d058a321c60a81f304fa170404f405d806a111401a817b035e1b24285851f0c4a17b416582990491010e1d78378806b05ec01a8043009a06cc02e8c150e9e1d2c0b189350ea608a4457873c80bb18ec0d9850b0a3e18745a686250a7a17b430f85ff0ba6089442a805d02ee07cc15241778c7624f42b282031852017c59788190b82205202ec50b10061ffc33e867f0ff616c40be858b05e2065c45288fa808705ec285805d0085027e417859f02f9010e165851f0c3a2d34312853d0bda00d432083610a8e0b3426585b102fa162c272826d05d610b405c81770ac212a428b8995160a163c44884dd0936027c1a180430b02102a0bbc45d02c6123c0c0822680bb0b2c285851f0c3a2d3431285ed02f600d40d786c906ae09b402e82a9033a1db4415883905be05dc2a685fb0f79067612d85b1105d05de370833d10310176165803502f606bc364835704ee0894239895106460174008840d150a2c0447e83b11606077c018817708460b7c554819d04aa160c2c98ba3040e071c56384c9042225ea154c7ff04b61fea102c20502c505ee0bd850b006a194c36d851f0c3e174c1f882a90e32037c1ef42a9809a207c285851f0c3a2d3431285ed104e13442358c6505d60fec154866907d60cca1f8c50b0a3e187c2e986db0ece25d407183db12de136440942c5905620e42bd8b4682f7011c285851f0c3e17cc056cc990ff101d628582c50a3d011e62d803582f6202c02380ad0f4205ec28f861d0bb200d43fe80ad0b5e20a419d8074871b30543dd404782f6149430f876b006a011a15ac1f3126109f61018564838701e4052417b8b2e00d428f861f0be610540bd8c990f1e070c02684a91109070e3c585970a3e18942f6838d0f2105ee01a85970a3e187c20a85f302f601341658b010952070c1f8827c8387326436d417b806a165c28f861f082a189429e85ed0be60fcc4048c9908ba201c0e182950366203447d84c902f612345428a9d069607dc46941c38b2e0b2c0e1876305ca0ad43a243f3806a165c28f861f0c4a17b42e98b6b04e31fec02a87fe844f08a42ca417b88ba065c0b184c9126a23ec0bd8227017209c42cd819a87e3041c0e243c38d8a0b9435f41c38ec606f61738714832f117426981c2831b257c1088cb6806b063401a87a10a3e18942f68197037a1e2c1c6c0550f2906f60c68792832f063401a8790831b) (ReplayFast.packedGroup 6 0xecc2638089033a02341708c1f06f214442d4415f80360b240f6804b03e60a8c1428c15092a057c316803f04ea1c020afc41506820a1c1428c1511ba00ac01f821c818f305404682bb0b1902c642c822b0dfd012e00d81ed03e60b2449d82348063241c5568ad9151227045088b13146e2c2c05880310496031c0af804a846b0c9460a808905ee0a8c127822f0469093e04482f718f608d638082450102030402983dc845f01ac11f819a845703cc3d641c78df61bf437b86ff0d9e09f448a40ab82f202ac0e3421f87c6304427b8680843b0914380405b895e016a086c331021a225201cc039007e0e42104c90b197a29ba088c11105d1037e23880de83b721fc13c4123975a048c19240eb802200d417b80ea809f126c1fc804e833700d404d809d033503a620a83dc80b708ac02d408981d21a84044833883b306cc45441a188d21b1c15a41918f0e0bb43d74123865613d420e410987f6318447040eb91c20fd206fc949069e01ac10f408981be0e5a01bc36f02fe0af2011cc2d03220c4c19f891680372ddc011801b002200d417b83ea80370a84011837d09fa233c4d48019021200dc12782a502e2076c139801a806f0df401184fd119e26a400c82a5011206ac1a381b3095600dc162891908d608d4075411f8f2e1b8c3a8822f101d04261be84fd119e26a400c84f909fe0c141528089835600e61438347171a02f201bc03900472ddc15082f702460df40448023049e05c40aa814f0212047c01b8403006a238457740238112008c4d48bcb013a026c01a84dd0341008e18382a50366022427f812306fa2364053826703b2008c48e82ff084a0872011c2a5014e076446c826700460a1c08282f7027e13544b08887072e07be4858a6f142608244e1408982460df40ed808908b1066e26e819a83b70a940b8886481130c1c1438123020a006401184a909fa13e417b837d190e0a940f781db07ae0a6401a88910112269420a889f06ad02260448155089a0b1210ec37d006a23841528195190e0a1c082801900460bdc5c680bd134a0ccc10e86ef0dee0cbc3794299854a06541438105004613fc26a84d712c226bc443839706122e34212842d0dc6165c14c412396ee0a8428b837d09fe0c1409182fb06fa145c27f8369050e0db41a0838102ae099c22f8363128a0c3a1b1c01900460d1c1b184490e250c3e62d8324860b101c597843513520c3c18289a686d30df422c8369095213f428b834108c10da627f851706fa12541b489ab086a0c121b4c369024710440914369850e13fc28b85cd06d210fc2054369850e040217dc6631351097609983d306d210aa11dc0a305f500e620c803904b90686036806b05ee1a9c47084ae833701ac17b86a70cd619ec35686ab11c22b2a00dc155006e31cc11d8097003500160cd8005034111ae01b888e88c30f5c1524459928e26a2211c46f083b240c1a14419812e026426f434f8022252425c809b069d097612e84df1322006a20bc8110f160bb43d9440992162c6c1a58b0e853f2424586834b1631080614f820087eb12ac495433987f6238435083df0baa175c2f58627067109ce1fa897104e631ec1528735034a11bc114440392e209cc23482a5034a08a21fac413124d08a6261822909790fce1ca891a87e31bec36a86fd0d822b2c37f422b95922b6c115897287d723841198af0818b0304062824487bb2c5c483834b16150ef62558b1c870313e443c437d990e0e021a3c2831096240c1be4191868e32bc61680a303210e3641183af0fd50e065bb8700825b1bec35d86f10de61b5437b86e9025a1b021bec4fd0686212a10dc21b04b10de639782e30fc50d5e44b86ce869f11bc10f8b6109bd0d0e1b184c2866b14c41b6403980720a92199c8d51409081e103832a866332f447242f18a2e11a41fa84a285df329c48b42c592da0c92161c8f115c60d2c570410d821a22aa117c0f3045d0ab645582ad11d10ad663184c285531474475429f892e07e214ccc610c621be213ec6f10de610bc37f427380da0d8c39a427196be15bc26242638d961b4421786cc84b707ec0db425991e612fa12ac099122d02864ac80a08453098c10d4227843e1024479846f16c1087e25f84c100da252210ec6fb0dea15a46304207860e015a0ffc85710b610bc43541b792022bf41a58af4833b1cac17187d8832f1cb417187de8303258c1468c9c824330641f1407598e630ac3518450808b310c022887680ab24c44a7825911dd00d602a87930302015402c8055013e00d40b88c3900ea1b2402a8035024210442e385210c3e17fc11385990f0e0d543c64121824201542cb85210c3e174c3c48b6b0f15048603a8055006a04845bd819c8303065c03a41218cae038404f407580aa00d43c782bb0f122dec3a0405580aa065c090405580ea015429d412180aa208403a879b00ea007c02a82c300eb01540908075006a0a7c373412180aa095c03ac055024200d420888351062142c03a85210c4a187429e8b4d0d9220a42b9899904e505b62f98955043d048602a880b006a01d40ce87fd07ba20d203ac0550a1600d441081c10661015602a819700e9015609080550e02015409087490a1600d403a85210c3e17cc4ae8c5880ab048403a8055006a10440b8815504aa2de41648122828f0c640db8c8b06421d52090c035049e)) (q (ReplayFast.packedGroup 6 0x13fc00d8c1505ee251c16481f303c624c42b28245064a23dc62d820300fa048410e8449087e0674082812b098e229c01b88e1053e07fc02580b1108e0ebc507404b8c9614ac3048635075e16ac16787cc806f165c291861f0c3a16ac5a685a7006e105c01c87f5024e20e201cc1910af2049c3c682ed0fad00de5a882cf0faa1b5c30b8784803f004c09f801b0592012c00f870d12da316c01b803500720bdc470808900e206940d881e703ae0a7402d8329060e102202dc871128e0c5c08380d90812121424c8b5f07e20824651805a80e33254082844d03dd00e601b801f0096031a01bc01b0592004c00f8c5b0e1a251c025813f08d200dc17b8039032a075c14e808d0942140426b84d50a0626bc4b08109093607ba01cc01b006e0b24009801f12da316c4a3804b0546325427c8285007204140388053114e10f422080c585ee1024086839680e311a44a38019007e15c40aa81d101ce25841388caa806f006c1648013003e316c386894700960a0c05b8c15014206940d881e703ae05ec04684a1062e0c2426b84d512c20554132843b119601c200fc04b0026006c1648089003e0a8c0628986803f004c01b801b003e00d447082f7064a251c02582c909fe13e41438b1d082a03544258053066a055a06ac44d0b9d00de192804b0026006c234808901aa107401b822d0655035616488c9182a031628b81b1082a081a025c01300360b240f981ed03c6251c60a82a309f213f4025896d18b6247c062844d02aa00fc63980531122129a062c287050a13f427c827b128e00e40ce821d098e135c26a896102aa00fc453842d057e165c292890f0c3e18742f985d9018a0e5c1fd841708ea13bc1f780f30f3a049c3d540c590f61cec2a18932809713e427f82f7064a00dc01a822111c2012c044c62f089e0552025c28709f213fc4a3804b00a604041ee84151356239c4a9404b928e183c01f85cf09360e440b98591014a09ac24a88e701d100de143828509fa251c11483650071007e01a801f1049004e01b80890096004c62d80d509ee13ec1e4839907160e6c24e4037803602240258013006e06ac62d8c15054613e427e813b018a029c0ee8564818b0c1c2b881dd03f900de044804b018a004c62d80c705ee238401b81b108120c1c5af8bbd0652026437540378096006c00982c9018a022406382f711c2047c1f0819b18b6113464a82a3020a247c104803710da04b2063cc5b00360a0c60a81a503ae031c5de811c818f028c11d85408113022402580c709fe035622483e2818f0224025801b00261124088408980960314009808905ee238462d80c709f2050c20440c78096006c00980c5023e0f8462d808911c20bdc04684088113006c164804b0506233462d80a10026305408f81e703ae0f8404684a109aa022416b80f701a902261a489648097004c0258089018e030438081ab01b609d2063c3250112012c009801b190a031c0d580db054607f413a81dd007e014c05340898282012c17b801b0592022400981348283006c164804b01120bdc009814109f20a743808bcb02be014c204415f803200fc4318243048a07744764141980a031a09ac4491639031e380804b8026006c60a81b103ae031c02583250c5a0ed408ec11d132d031e00d8c1503620b240098207082a145c46440c58026006c16480c518b6165c06382f7028214841d580c10c4a16f409a84ff050e0f8c082844b06a204341cb8032826b006c0628c5b0b2e0b2406385210c4a16f430f85f30026050406083ab05ee04442258351026a00ce4e18a6f12e6044c0a480330d790446088821e82830bdc62d8597006a006c164811f0a46187c2f9814109f20a1c082814308120e5c226810c82870c1c1ce83448283006c08f83e105ee316c0468409026b08c41fd411f87c6087c27f811183ae0a8a063c0c518b600d400988cd050630543e881a50362257c0468449003630540eb84a1119a1f440f381ab18b60b240508283018e0b5c25d80d5889a10fc6008071881200be086886f04c61cfc0b2838f055a0194459802f00e22e7c129824d1545031e26382eb169e1c8a062c01b00260b2406382f70112031400d82c90026031c17b8089006a0c94611811101aa2c744e18a390892113408f814114dd047e0f783fd0811044628b8986818f00d4025c01b00260b241418c15119206ac0d881d70a2e18b402580a100ae113c08840c5882a2c72046cb5f09322f92025c2f10829004e00d82c903e607b40f1804b182a0bdc046815f11c203141f08013098e12444488285178608e42bf80c717d232240a181970e1e1cac49c8702818f305418b822f1091004e62d80c707c230541cf8013006e21b409a81c7032e305447082f7054613e427e84a7177a014c0ba803f048a050c38887270e521c2c2b5872e818f305418b822f1359031600d81ed182a0bdc0af88e1011a316c02581e303e60b241f080c7073e004c082822b098e124c24a84d7023e09141bf843f10da08d406281ff053d08d647083790c9618241d786ec823f022c460811e8457316c461821d88d20674253415f803602340f6815f18b6006c29286250a7a00d423481ed182a078c15184f9033a129c2638b4719061bb20cec469092a178a0afc035018f0c5c18f8bcb0ea9023600d82c903da078c02580c7054613f460a841502be) (q (ReplayFast.packedGroup 6 0x95c11b80f5131e21ca055c10b0b3a088c01282b8814f0c8c050c31b030102660fd836f0751022e00a8390811310ac0bf842680ab03f4208811a804700d4038802306460c6c231857d011200f41d8802b089a1b2465a80548113001403880890047008c01a405d8406058a01dc00506c1008e23180a100e2001401d805d12f6008c01b86c916d2171c2908b8d0c4a183c29e8395181a131c64187868047017401d84630092176c011405d814201c4002826900b100ee03884630afa001404c803b029a00f410786c90066029c165805d015609dc2268439011500ee002803b00e103161d8899f00550306191831b005602f6097861081630c8c1d840a782e202aa050c035014201c40028269014e01244bd82df0f821ebc2fc87b8815719240a78155087204c403e851d052600aa053c0050eda01243ad8771115e1da2050c03500e20014050808986c20c8c18d857d0ba205ec231887500920222050c0a10a16147c30f85d3000a2202050c0710afa001404c8360807715f404c8463009202245b485db0436025c051887f11ea31cc1ca803b03f202b4165409982660974307828f0b6d02262318b4103aa072412c4071806a0124044805708c601c4049c36519961b9448b83a7027101c601a846300ae01c4046c215022d022e17b8aed15e6105c19d859e811300d4042c05700e201de043803f0eed01c600280f480b71f0c5b587c480af0014222405587c21034352405388a20ea44b0403d8426053201cc7e90af21f9a01bc213022d00c6280819312bd00be01e80bc800b22f400240238436028c177401f8396073c10d401b94f229c41a588c480270e9c48b4005806200d441b8031004600dc17b80130366006c018803511c200e41198011151a007c31d8473052a00bc1128855000a07cc0f181f70b0624f44988add156224345d1807d0496274428883270c120c1c1a58b10803f00dc0188035003d00e61408012806300c441b80311072006c00981d90b8e06cc5fc8031006e0bdc231803303e60b24290861d0b4e2d3431285bd10561e543de86950dc21a5c63a82ed16fa09fc07882b109120d340498ad68063006c01b8039002607640d98bf903ee078c0f982c90062038415f403191c20bdc231803300a60afc49e88ff126230a403e8327181a245c18583a7020210945c68c1709f2102c20a8031155a05e45444053857e24f46148c0d0832051c5f4404b8cca0d9448b4039806e0bdc00981d908c600cc00d81b317f207dc0f982c90b8e148430f85d30072012c31d88df127a23fc4988c2900fa0c9c606891710060c2c1cd83a702022dac60b84f90816105420b83dc8097004c01b80530036004c0ec81b317f200dc0f9857d0e0224f4614803f181a10645f483190ea900e600d801303b2171c0d98bf90a4218745a686250a7a00dc231803303e60b24025863b054613fc27c8285050e015449e89311852303448b84c7074e2d3c080840b084a00e420b405588c60fcc190874b02c215cc1d781908097012c029c0e10e01012e2318701127a051c614825517d100de2e18012805f00d415f4023806a20ea00fc7bf05c61c82009c01b0592004c255801f006a00440758233050630544ed81eb03562d9c371802f1251007e00f801b0592008c5c7815502e60022011c4ad003e006c00984ab0592251c01b81a5035606c414e8023009605ec02982fd061a0c2402b85030a3a0ffc1fb83e518b621bc192838f06e61134086815d0e7e1b8c1ad85230b8a187c2d985d30862017c36c40378956305415184fd004600cc01b8449089e30e4162403785ee102402b8397089a043424d814e80470bdc25587a3004610241de862f0896055200fc01b002612ac00f8035002203ac1198037125207ac60a40378026006c00f80eb05060b2401a8233002212ac60a89db03562d9c371802f8936043c512401f80360b2400f8013095600bc0d58c1505460bdc27e80330f46102422483bc806730b45ae84bc805f006c00984ab059200dc0d281b103ce075c14e802f0182014c17b87a302460ef4485844b0065014e00d829d034a004c4668053064a0e7c62d82a880a723341da837b0892245c3e884f5119100be0258037053a12ac02b8055119a014c1bf808b010a14fc04c8349087e181c48b840900ee126c27d84f5081600ba02ac2f70f461022029c04b0956015c4b48c5b089a0654050810d0dc6171c63086da809707ec62d862c806f12ac60a82f70f46242c4e1802308120ef4060844b12e629bc0a481130d6a1aec00386b28047008c0fd401380360b24242801303ee2e3c0f881eb03c200dc0258035182a0a8c17b88e1093e029c1d284dd048e2abc56d8a8b015625ca025cb8f02aa0a8c4a3817312d6127a01bc01b0592004c00fc1f103d62e3c12281768027006c009801f0356251c60a82a305ee13fc27c84fd006e00d402a88e1064a316c025813b00b6014c46c85bb0736102202dc01900fa236c2b8404b803e004c0d582a309f213fc60a803700aa0c9400d8c5b006a238427e894703e6078c122807d00a6129c263804b10ba21ac434884708ae22b2025c64b0a5618e429e87f3190620da01bc01f0356004c151828709f2006c60a8947059200dc1ce804b064a23dc62d844d089204145de80c48097259c49840378026007c0d582a3050e0a1427e84f904f6) (ReplayFast.packedGroup 6 0x21fc113401185122fdc60782f500fe004413b83a280ff11bc0978949035a01f43bb407b85122fda009cc0b06ca004a022c28b0e6100de1448044805b01f40454009806a00cc004807b005a30e42278713063e01b41b283b1034611c401b402d80660024041803518f630e4227835f005901ee0198009010611340aa402d92c2259c1078c908013002404c8317006a00cc044807f08d22f2c002831f076200940e682cb006a00cc080807b0102186c016407b85ee2bb444f88e305ca1d5a004c03500660224239807f08d22f2c00282cb01320284226831f02aa01ec4a6831706fe05ec04f81cd0011028604c803500660224239807f08d22f2c00282cb063e0284061817312d6076c2348005097e039c0fc831f014902860aa8469171e25341bf81a104022f9203fc005059611cc492807f089a103400282cb095611240aa8b8f04b501fe2268005059611cc255844902aa01fc5c7862d036d027e0dd8189175500061c184bd098601ec0004089806a00cc23980a1191e31ec05380ab076a0edc04f84690111027e23980350066323c05583b507560d9461184ab0a4a18942de80b1122e13ec04882f7013e2c72058cc8f089202ae1b28862814f097421140a1806605c401a80a1179611a404c8b7b1132104c18b84f7130207342b8852901d902960c481ba814300cc0b8803508e6026444c841309f602841da8b5b122d0286228815506fe004a04fc417167e167a04cc005012d004e00984bc812f149430f8c1f090100f6321803c805b00b425f82190055002600481f881230d942a5408986ca332c4b58916810b065417584ed08ed0206044863e806700140194075842a008c0428053052206b2019c075006a03d4019809e80470854007877700a60204048823b004500ce11b850b0a42189429e844504920854029808f169e139c175826d17ee00cc16d408f888a131c267889d10e5022610c8090810f131c44e403b86ca1b942af84fb0075021610a889d09ae154203ac06700e70654006c00d08f5019e002800312ea0014033406f885e106a033c0f5088a019c0378257084208da037c2890eee021c6078bf7001e008c00a8137074210dc1b3898480d311a443b4067800a00d422280f5001e0854136800710e6039411b84c70aee092202dc3e502d5014e2378342809300143b6404380d6250a01ecc81114d00ee27988be8073028c47a403380d20f9a011c0bf0229008664c8ba110c1006e37283a106d5004610a8bfb12d60962001c049004602140198003000a00ec01e8021008600443ac800512f601cc290861d169a189429e80050772132c64180388023008c0198003010a006c01d803d0042010c03985210c3a2d3431285bd0c3e17fc2e481fb06460c6c1468011000a056c4b1802b03961684101820b05f202ac047824500de01e461280a5089210fc1d4835300a6016c4bf816301c20b7c3ee405b8ed60b7c1bb87ca80a701cc290861f0bfe1e0441884870ef9010e18d8323078a103407f80a0804300840338274807b0a2446883230636031423382111115006e0b88b7b191e226420983cb06460554033807508ca053c5c681cb0319000e0428005004600cc01e803b00a6000c2ed827500de01cc290861f0ba609442e4804300b5000e1128011027e0a9c0ad89510bb607ec001841504ea01f403c8b8f18520f542128103088e10dc2218967014a08fc0e782610bfa006c05a82c2800705c44a8815b0bb607ec4c1839507aa120c2158425087e110c1638275025207940014053814e00f420a803b00660214011828911a202241b7801103f6025c0b9844f088e026402982b712ce073c2b3409780e6055403785210c3e174c12885c9012d029e0428033007a01cc290861f0ba600ec011828911a2022412885c9015a01bc04bc0430409022609982dd0422022430783d48077001401d8360807b00f40118033010a00141b080970a362da41c8807d064e0c2c1838b8d029e11342238400812f2634597844d037900f604284d90076008c28d8033010a008c144801117c601f43078243048a0554169844d088e1b0c3d381f310f900ee0118289006600142a385250c3a2d3430f85ff0a7616242b0403388c615f40428023000a00cc0538323063601cc29086250b7a025c01d803d016200ac21f864301b20b7c05940d980e6148431285bd0ce21484312861d0bb214f430f85c901b203c43e487c701d210bc0b340d98fa61f6c1f687d68077008c0428033012e00ea060c43706ce3002059c0db0ec5025e2be831b06460a34231826901b20302019c085012e03f40758447089a00f423185250c4a14f430f85d30b92008c002803316d203dc231857d0a5e325c1c884ff016503f600280eb06c1025e075808501fa021423180eb0bb6086c04b8c7302a903ae0428023000a09a408285250c3e174c075410584d20a24292861f0ba6118c28d850107760f6424040fd96d2118c0aa814f00fa30a41938c0d122e0c2c1d387a881ef25ec078805b80b60b7c3af40f199060dd4263889a81d7151c24086410ac2017c5b5830319ba2012053c57d07a2029a074c77305be1f12070c7750efe1aa43bc40dd800a08da06dc76d0ebe1aa43b440d9839621d2063c005028902160118005010a149430f861d0bfe2d3406340d587be017c38380dd0d6102ce01f80b2818f)))) (q (q (ReplayFast.packedGroup 6 0x3c66683a080a7005414a80f500e2005414a80830eee01d44bd403b81ea0a2401d805c802b149430f85f3000a005464c876a802b01e40028009002a220c07a4015800a01e400480f500921494312853d0c3e17cc03882150512156416e803b00a602ac5a5801500d209642298477032a08fc13684e7011e08da03cc04900eb1494312853d0c3e17cc0388083013611ec0ca8931014e09b427583ab06be25840aa4071800a025c002844506c202dc011854716fe0d842398c5b075a0abc144803280bf04cc42f80d7197e085c4b0405980fe1b92028c31f0189013e407804f100e02740278051100d013e02780050ec60b94012874480a303b4407805119a2202a028c80f009e1a1417285250e8a187c30e85f3169a2044017807912f9013e38a800505ce1d8a017c001000a00cc01781af088900e60d78000805f00cc0008035000a15f40d780a306c1004e18d857d0082028c01781310071000601a8001004600cc001809f009e00640028125090100060198463013e2fe4001804f0032001400083650da608a40c7801307760f342cb85210c3e306c30a401399961244009404f80e200ca01fc7450e720abc21780ef0e7900ce03a8033007e014405b80050eb201d4019803f00a202dc03a8033007e01446478b7f0c3e037c01a80c113260bdc02c863115da10b4206804f180228145af8aeb07d225f43b140598be6182c172847b11c606544b3823f048a083c0e1405180ea0024192403f804600fc005805f0bae189c357403f80ea00cc01a803f000a016201fc413113202b40b88151038213ec1bf803f0c5e053c261846508a20864028405980ea008c62d8033006a037c004805901ca026c083801b07c611341cf80cf0056025202ccc5b0b2e147c30e85d90786316c1d680590296151a03ac0050c6601ec3c780db0d1a00d462d81c1100e041c06f86db104e071407982b30892283450487b7095601d41c6407b800a00d43fc80e90c6625bc013807b0232008a03dcb7f0f4901e610a807b00f20214121406180f21dda011c81b01ee018401280bd1036008c292861f0be600143b58c990ef502f640c881b103a141401180350a4a188416f80bc815f074c28c80ae817b204c40b87b509960a2406640618a920182011c8191036038405e881d16fe187c03082e50e8e03f4011816d169e0c0c318800b098e205462d889d05be1972011c78d0d12206c1758023178903f607b806105ca1d1c344801106b102f605e881281c303dc0ca881b017a0184344881308aa0b9440a83590e8e11a43728011042a0c2400480e0817b001440d80f7004a18aa051c31b063a02f44c5403988c6038463180a30071003e4b3800e81ef001409e40db854e00cc0028974804700d410a82db00461ddc016806680f301e403e807b05120adc60783a1025e252206ac4cb019b180431b8158818706d406640b9800a25ba032c00500c9027615d800a80cb07d43af4061800a1d9202ec61d169a187c2ff8873046e162412b400b800a1d843ff80d510021494312853d054e19f416f8387100601742bb84e5169e002c12680b907120594030405d80ca01743fd87ff098e132c07b405d8ffe0174267880280bb200440180d5054e1ffc33e8525169e1894175853d013a0b3414480c30e862fdc16b805d0ff9030e0b38165018615cc126826f0712018603082f281ab200401a8065000a035406d87f881ab1ffc3c4850b00121f94290862501aa00d207bc89d0ff9036e1c382690289033619080028197209c0be8820810f336c1b040618b5a021a023c061008d022603088a4810f01842ae4065800a1202031c1af013d018604480cb00c21a5c34c806500c603f430f861d0bfe2d3434d84b50d26036c03d82eb169e058404340618112032c14a8699006a018434580cd05ce1982066c2690199018634c86750a1600d403080650066148430f85df01ee009c3438beb083e19fc1e08c5b0d0503f62928698810f021c34740f7819a19ba06dc67705be0226002866e805b01e403e8083004e04bc10a800f016a039406d8088805700ac1bf88a30eed00ae10a855f0c36130200dc4fb07960f1c1e480e5003600b401540ed800a1d8a04ec005070d026e035806d0136027446b40eb969a17a4295864710d103a6180803312e90396014847101c9039e03580e081cb084c07040c98056174406440e1897e122c261405b8c96016c42c40df800a0b2a05fc507017d0116163804481b711a406f40d988ba28a206ac53d0b9617ac23a845301e1028e051836a8187133c2bb40938126035205fc50d0a26216205ac96b1139009600c8024812301f4120404d85a6188a013c133125900960d78002803330e400c857d0106113c0a6835f041e258200cc0250052009c00c844f0099009622781af01220094041833704e9024604183830642321405a835d01222d844a7893f02a502d60b98371088e190c0c18091037d02ce1e483cb035902c64a48012811b143c265856c80ef118c1348215011a1b4c03b40af8512136c4bc40ab842a103a048c1b9035200aa01bc883006d00061b28091015e13ec2218000814b115c5a985550bc100e65e3803918c5024e36484630da6332c1b28093041e029438940a7841e090a052c39b09bd028618c832108fa244a04fc31d000502662318cca81170c64190828c8113) (ReplayFast.packedGroup 6 0x340248023001a0b54024812b11a2005c2f0801f003601641a98beb0015007e30685e116a6009c648826d005e00cc20f804509d1005e00c8283003e0a2400080210036115c00b40218bde169400c8283003e09ec00680010042065414d800b01c630dc020803b02e21924023402191a200b43bb4017802a195400b400d80320004006802105b632cc16c8203042a09ec148801b08ae067c01b86010086316c01a814e808700fc2ee803d8782013a01ac171020209ec2268447080a00d401f85dc80430084090819f00320c9201bc4b3096e0152010c4ff181e0b7410184fb09ee0bac00c860700860f3c1888021006e131c21940378002006c10183928043006c000803b006e02fc01e816f0be20082021c4ff11a2010c00c82dd0422054c03e80c912be0cb2021c4ff05ba183c021400980260134004404b8122256a00cc6c9003100ce01784cb0029006602582690036006401d8037004e117400a806f0066013c62d800a80970124006c5630019008e1df800a801b0124025800d004601b418a860f0191012e024804a80ab0094265801280a70f04052404d877e0292011c4270045012e2148022809304cc0114047979602d2008c883002101161d583530e2500ce22e850d01b20d541df86010c7a0aac2a94005800a00ca01cc005007100c6002803080030004412404180021b8a01fc00100b500f600080ea80770004416403980020e1201bc001046500d6000869e80670004271403180020c02017c001106d00a60008840804f00043f940258002211200fc0010edd006e0008832802f00043cb4015800220ea009c001108d003e00088588013000442840078002213a001c2d305f100060018001000a001c4ba80630889000e0008005000e00bc00180090c6625bc441806903460142006c64300450026001831d0001000e0018001000a0024012809f034e004a004c01500062344000802f002200140038633000200bc00188d10022001404f80170025000e00480010006001400380b712dd0026001815b0002264c0028025013e069c0204003804600240018001005e0014012888306c10026000802f000a0024012809f034e06d44af800d001e0d841448500801f00240128001005e149430e8b4d0c3e17fc00284f90a3215841b085470b1214ea006c001013e0094002818a8013008c001c007000200bc292800512de316c1448807055e209a000c01b001200940638009003600340d785250c3e174c001802500721b24000800501c60f6c01d8022801b002400d85250c3a2d34312853d004a003c1128001003e0b9c00680dd0c8a011c004801b035e149430f85d3000600940078001000a0b9c04986b6803f006c0048025001e1ae4000401b801e001c36d801b000a001c4ba80010a0a007c19e80230012001c00a8027026600d465982eb0196208a00fc0070ff1006e0038826801f002400781af0072000c4a8801b008a015405080fa8037013c292861f0ba62dac005400f800a001c4ba800f00020b7c00480070f6e1a340088032801f000416f80070f6e209c4108035051214145bf82c70c3e18742ff8b4d0b12207c23682eb1862208a006c009004a031a004c00d000a0d84222800105ca002423180c30afa003c0058b7f0c3a2d3400d85d101020bac5a786310152131c21681df0b0a017c0f4803f0045006e12e8125004500260078505000200145bf86250c3a14f45a682e50c82116c3338008801f1514000c001000a001c4ba8001000a03d400d81af0a4a18745a6861f0bfe00e4364800f000a01dc144876b0b121da200dc00100ad005e10c888c801f0374000c001001e00140128546800300140078025090200040c280228003003c0028049000210b40b381870ed6005c2638005001e00942318ccb181a252c2b04017801e1cdc000c0050092000400b876a8003190c640802508c6017c061803d0052069c0ef80030002022c058804b003e02641b284f708522e941608bd301a5005e5bf861d169a14140128005095a30c417580870069005600380b8801f00140038766801b001400386328013162c61885b1001e161a003c0090a4a187c2f9800704be019a003c071001a06544a8800700e2027400a84f709fe019427d824300fa257c0e58030802b01c404e800709fe080c00d82a3001a0054292809d000e0f1c01180710012005c30f85ff0c3a0f1427f83bb006e115c3b58bbf009e0abc41a4037896e1dac14b804f0a1214e200dc06b0165005e1e383c909f6039c00d400780ca01c403980530012019c00380610a4a189429e861f0b9217cc002801508ea114c078897a800f149430f85f3013a01c4004807300ce316c0028015000e005c03e860f19322e843b5803704da08f402682df105202bc3dd40378a4a189429e80bb1061001e292861f0be6001464c876b000e0024239839f177e00dc414405380e201cc4a8401580a6002403a8079006a1494144862100f600543fa407b80121fbc03cc009013a316c3f384730a1200cc038809b00220024033819518c101d600487f080cb11cc01940538012019200ac50501a9003e12681650111002604e805300e2002444185250c3e00540b4819500d217cc64c800f01f101a64a7805d8422014618b805080a7149430f85f31932003c5df8014801f01cc00485250c3e17cc03880531106)) (q (ReplayFast.packedGroup 3 0x115c0044007801a004c1688003025e012446882f5002a316c28d80170016001c1df801e802f253c18681ac8017005462d80190002115c00680490256002600484cb004e0d5431e800a802b013c00982eb001a0124095852d0029004e0068049002e316c01e801718b6003409780490256234400c800100260b5c00e827b051200fc02880210056006a010c4570bba17845a980268027316c00680490256234400c80010406085400d845700ba00dc30285f70bca18e45a98029002602340124017801a012400b8bf705ae006c1068023003f00640008457001a012409588d1001600cc258863d004e0d4c34e8712802f) (q (ReplayFast.packedGroup 1 0x4446881990c36012a000c00d0026000c175804902560064000800703323244017800918b600fc01383550016014c007400b899630c45ca80d08013) (ReplayFast.packedGroup 0 0xa00e4018800d025e004c00180010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19197 : (runProg 6 (evenMask 217) (s19197,get4 s19197 0) p19197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h79 h84 h96 h98 h100 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have good : Claims4 f s19197 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1022 84),Z7243,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2236,Z3805⟩,⟨⟨Z292,(R Z6733 u74 74),Z292,Z292⟩,⟨(R u121 Z1265 121),Z7505,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u98 Z2602 98),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R Z540 u79 79),(R (R Z6846 u28 28) u52 52),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u1 Z1674 1),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z7038 u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u98 Z1963 98),Z3475,(R (R Z5416 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5639 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1074,(R Z7285 u52 52),Z1074,Z1074⟩,Z2334,Z3860⟩,⟨⟨(R u71 Z329 71),(R Z6754 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z7583,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,Z2662,(R Z4610 u120 120)⟩,⟨⟨(R Z594 u74 74),(R Z6876 u52 52),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R u98 Z1757 98),Z7818,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4989 u32 32) u96 96) u124 124)⟩,⟨⟨(R Z890 u20 20),(R (R Z7078 u44 44) u74 74),(R Z890 u20 20),(R Z890 u20 20)⟩,(R u71 Z2019 71),Z3550,Z5476⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5723 u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7398,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u112 Z2487 112),Z3939⟩,⟨⟨(R u71 Z364 71),Z6787,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R Z7627 u44 44),Z1393,Z1393⟩,(R (R Z2769 u118 118) u125 125),(R Z4782 u124 124)⟩,⟨⟨Z653,Z6910,Z653,Z653⟩,Z1805,Z3339,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z932,(R (R Z7141 u44 44) u74 74),Z932,Z932⟩,(R u57 Z2095 57),Z3661,(R (R (R Z5520 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5865 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z7441,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2535 121),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z454,Z6812,Z454,Z454⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7714 u44 44),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R Z2877 u127 127),(R (R (R Z4835 u32 32) u96 96) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6968,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1902,Z3412,(R (R Z5342 u32 32) u96 96)⟩,⟨⟨(R u84 Z1004 84),Z7195,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u98 Z2164 98),Z3737,(R (R Z5585 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5620 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z7252 u28 28),Z1046,Z1046⟩,Z2240,Z3826⟩,⟨⟨Z296,(R (R Z6738 u28 28) u74 74),Z296,Z296⟩,⟨(R u121 Z1274 121),(R Z7535 u44 44),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2632,(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R Z545 u79 79),Z6853,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z7777,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u57 Z3021 57),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R (R Z7043 u28 28) u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1986 7),Z3495,(R (R Z5433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5643 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1078 30),Z7298,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R (R Z2345 u110 110) u125 125),Z3864⟩,⟨⟨(R u7 Z336 7),Z6761,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,(R (R Z7593 u28 28) u44 44),Z1352,Z1352⟩,(R u84 Z2696 84),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨(R Z598 u74 74),(R Z6883 u52 52),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z7823 u44 44),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,(R (R Z3232 u61 61) u64 64),(R Z5034 u124 124)⟩,⟨⟨Z897,(R Z7088 u74 74),Z897,Z897⟩,Z2024,Z3579,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z7404,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u128 (R u112 Z2497 112) 128),Z3986⟩,⟨⟨(R u1 Z392 1),(R Z6791 u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1434 84),(R Z7658 u52 52),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2826,(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z663,Z6925,Z663,Z663⟩,(R Z1815 u100 100),Z3353,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R u84 Z944 84),(R (R Z7154 u44 44) u74 74),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u121 Z2117 121),Z3672,Z5537⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5871 u124 124) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z7449 u28 28) u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2544 121),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z459,(R Z6816 u52 52),Z459,Z459⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7727 u44 44),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2902 u54 54) u64 64),(R Z4857 u124 124)⟩,⟨⟨(R Z780 u48 48),Z6987,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1914,Z3422,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R u84 Z1009 84),Z7203,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z2207,Z3754,(R (R Z5600 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1054,(R Z7261 u44 44),Z1054,Z1054⟩,(R u112 Z2275 112),Z3830⟩,⟨⟨(R u7 Z316 7),(R (R Z6744 u44 44) u74 74),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),(R Z7548 u44 44),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2640,(R (R Z4453 u32 32) u96 96)⟩,⟨⟨Z551,(R Z6865 u44 44),Z551,Z551⟩,⟨(R u65 Z1700 65),Z7781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3031 57),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R Z7051 u52 52) u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1993 7),Z3505,(R (R Z5438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1087 30),Z7325,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R Z2423 u48 48),Z3880⟩,⟨⟨(R u7 Z340 7),Z6766,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z7604,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2740 u54 54) u61 61),Z4743⟩,⟨⟨Z632,(R Z6890 u74 74),Z632,Z632⟩,⟨Z1765,(R Z7835 u52 52),Z1765,Z1765⟩,Z3319,Z5193⟩,⟨⟨(R u84 Z904 84),(R Z7102 u74 74),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u36 Z2049 36),Z3620,(R (R Z5511 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5788 u124 124) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z7416,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u112 (R Z2502 u110 110) 112),Z4018⟩,⟨⟨(R u1 Z402 1),(R Z6796 u28 28),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1485,(R Z7671 u52 52),Z1485,Z1485⟩,Z2836,(R Z4812 u127 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6937,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z3373,(R (R (R Z5245 u32 32) u96 96) u124 124)⟩,⟨⟨(R u84 Z950 84),(R (R Z7163 u44 44) u74 74),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u121 Z2125 121),Z3707,Z5547⟩⟩,⟨⟨⟨Z268,Z6716,Z268,Z268⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z7470 u44 44),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u121 Z2551 121),Z4274⟩,⟨⟨Z499,(R Z6835 u44 44),Z499,Z499⟩,⟨Z1572,(R Z7740 u28 28),Z1572,Z1572⟩,(R u57 Z2947 57),(R Z4874 u124 124)⟩,⟨⟨(R u112 Z797 112),Z7002,(R u112 Z797 112),(R u112 Z797 112)⟩,Z1923,Z3428,(R (R (R Z5351 u32 32) u96 96) u127 127)⟩,⟨⟨(R u84 Z1013 84),Z7210,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R Z2213 u44 44),Z3775,(R (R (R Z5605 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,Z7275,Z1067,Z1067⟩,Z2306,Z3839⟩,⟨⟨(R u71 Z322 71),Z6749,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1305 30),(R Z7559 u52 52),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2651,(R (R (R Z4463 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z6871,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u98 Z1744 98),Z7788,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u121 Z3059 121),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z882,(R Z7071 u74 74),Z882,Z882⟩,(R u71 Z2010 71),Z3545,(R (R (R Z5442 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5651 u32 32) u96 96) u120 120) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z7368 u52 52),Z1108,Z1108⟩,Z2438,Z3884⟩,⟨⟨(R u7 Z344 7),Z6780,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1388,(R Z7616 u52 52),Z1388,Z1388⟩,Z2758,(R Z4748 u120 120)⟩,⟨⟨(R Z649 u79 79),(R Z6896 u74 74),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u36 Z1771 36),(R Z7846 u52 52),(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z3327,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨Z909,(R (R Z7128 u28 28) u74 74),Z909,Z909⟩,(R (R Z2079 u100 100) u120 120),Z3649,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5816 u124 124) u127 127),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u71 Z1158 71),Z7427,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2515 57),(R Z4042 u124 124)⟩,⟨⟨(R Z436 u74 74),Z6807,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7701 u44 44),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2872 u120 120) u127 127),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6944 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1893,Z3385,Z5318⟩,⟨⟨(R u84 Z999 84),(R (R (R Z7168 u44 44) u52 52) u74 74),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z3716,(R Z5575 u124 124)⟩⟩,⟨⟨⟨Z287,Z6726,Z287,Z287⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7479 u44 44),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨Z518,(R Z6842 u28 28),Z518,Z518⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z7759 u28 28) u44 44),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u121 Z2957 121),(R Z4893 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z7020 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z1950 u34 34) u46 46) u54 54),Z3469,(R Z5389 u127 127)⟩,⟨⟨(R u84 Z1017 84),(R Z7223 u44 44),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2222,Z3782,(R (R Z5611 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z7244 u44 44),Z1023,Z1023⟩,Z2237,Z3806⟩,⟨⟨Z293,(R Z6734 u74 74),Z293,Z293⟩,⟨(R u121 Z1268 121),Z7517,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2608 u118 118) u122 122),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R Z541 u79 79),Z6849,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1675 1),(R (R Z7765 u28 28) u44 44),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3018,(R Z4935 u124 124)⟩,⟨⟨(R u1 Z825 1),(R Z7039 u74 74),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z1974 u110 110) u118 118),Z3488,(R (R Z5418 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5640 u32 32) u96 96) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,(R (R Z7288 u44 44) u52 52),Z1075,Z1075⟩,Z2336,Z3861⟩,⟨⟨(R u71 Z332 71),Z6757,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z7586 u52 52),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,Z2663,(R Z4614 u124 124)⟩,⟨⟨(R Z595 u74 74),(R Z6878 u44 44),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u98 Z1758 98),(R Z7819 u44 44),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4990 u32 32) u96 96) u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R Z7080 u52 52) u74 74),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u71 Z2021 71),Z3564,(R Z5479 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5749 u127 127),Z88,Z88⟩,⟨(R (R Z1127 u94 94) u118 118),Z7399,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u128 (R u112 Z2488 112) 128),Z3955⟩,⟨⟨(R u71 Z365 71),Z6788,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1422 84),(R Z7630 u52 52),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2770 u118 118) u125 125),(R Z4783 u127 127)⟩,⟨⟨Z654,Z6912,Z654,Z654⟩,Z1808,Z3341,(R (R Z5237 u32 32) u96 96)⟩,⟨⟨Z935,(R (R Z7143 u52 52) u74 74),Z935,Z935⟩,(R u57 Z2097 57),Z3663,Z5532⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5866 u120 120) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z7442 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2538 121),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z456,Z6813,Z456,Z456⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7723 u44 44),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2888,(R (R (R Z4836 u32 32) u96 96) u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z6969 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1903,Z3413,(R (R Z5343 u32 32) u96 96)⟩,⟨⟨(R u84 Z1005 84),Z7197,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3738,(R (R Z5586 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5621 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1050,(R (R Z7253 u28 28) u44 44),Z1050,Z1050⟩,Z2241,Z3827⟩,⟨⟨Z298,(R Z6741 u74 74),Z298,Z298⟩,⟨(R u121 Z1276 121),(R Z7537 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2633,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z546,(R Z6854 u52 52),Z546,Z546⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z7778 u44 44),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u57 Z3022 57),(R Z4964 u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z7046 u74 74),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1987 7),Z3498,(R (R Z5434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,Z7300,Z1079,Z1079⟩,(R (R Z2346 u110 110) u125 125),Z3866⟩,⟨⟨(R u7 Z337 7),(R Z6762 u52 52),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,Z7598,Z1355,Z1355⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨Z599,(R Z6884 u74 74),Z599,Z599⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z7828 u44 44) u52 52),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,(R (R Z3233 u61 61) u64 64),(R Z5045 u124 124)⟩,⟨⟨(R u84 Z901 84),(R Z7090 u74 74),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2030,Z3591,(R (R Z5507 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5759 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z7406,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u112 Z2498 112),Z4006⟩,⟨⟨(R u1 Z395 1),Z6792,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1443 u96 96) u124 124),Z7659,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2827,Z4804⟩,⟨⟨(R u30 Z664 30),Z6933,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u36 Z1825 36),Z3355,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u84 Z945 84),(R Z7155 u74 74),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u121 Z2119 121),Z3675,Z5538⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,Z7454,Z1177,Z1177⟩,(R u121 Z2547 121),(R Z4248 u124 124)⟩,⟨⟨Z462,(R Z6819 u28 28),Z462,Z462⟩,⟨Z1553,(R Z7734 u28 28),Z1553,Z1553⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4860⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z6989,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,Z1919,Z3424,(R (R Z5348 u32 32) u96 96)⟩,⟨⟨(R u84 Z1010 84),Z7204,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2209,Z3756,(R (R Z5602 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5626 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,(R Z7263 u52 52),Z1056,Z1056⟩,(R u112 Z2281 112),Z3833⟩,⟨⟨(R u7 Z317 7),(R Z6745 u74 74),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1282,(R Z7550 u52 52),Z1282,Z1282⟩,Z2644,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨Z557,Z6866,Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z7783 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3032 57),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z859,(R Z7059 u74 74),Z859,Z859⟩,(R u7 Z1995 7),Z3517,(R (R Z5439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z7346,Z1088,Z1088⟩,(R Z2426 u48 48),Z3881⟩,⟨⟨(R u7 Z341 7),(R Z6769 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z7612,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2741 u54 54) u61 61),Z4745⟩,⟨⟨Z635,(R Z6892 u74 74),Z635,Z635⟩,⟨(R u36 Z1767 36),(R Z7837 u44 44),(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z3321,(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u84 Z905 84),(R Z7121 u74 74),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2054 u48 48),Z3627,(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z7418,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2507,Z4026⟩,⟨⟨(R u65 Z424 65),(R Z6802 u44 44),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z7680 u52 52),Z1487,Z1487⟩,Z2838,(R (R Z4813 u32 32) u96 96)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z6939,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,Z1871,Z3375,(R (R (R Z5246 u32 32) u96 96) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z7164 u74 74),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2126 121),Z3708,(R Z5556 u120 120)⟩⟩,⟨⟨⟨Z269,Z6718,Z269,Z269⟩,⟨(R (R Z1207 u20 20) u32 32),Z7471,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2560,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z503,(R Z6837 u52 52),Z503,Z503⟩,⟨(R Z1574 u32 32),(R (R Z7750 u28 28) u44 44),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4881 u124 124)⟩,⟨⟨(R u112 Z799 112),(R Z7007 u52 52),(R u112 Z799 112),(R u112 Z799 112)⟩,Z1924,Z3430,Z5364⟩,⟨⟨(R u84 Z1014 84),(R Z7211 u44 44),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R Z2214 u44 44),Z3776,(R (R (R Z5606 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z7276 u52 52),Z1070,Z1070⟩,(R (R Z2316 u46 46) u61 61),Z3854⟩,⟨⟨(R u71 Z325 71),Z6750,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7561 u44 44),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2656,(R (R (R Z4467 u32 32) u96 96) u127 127)⟩,⟨⟨Z590,(R Z6872 u52 52),Z590,Z590⟩,⟨(R u98 Z1746 98),(R Z7789 u52 52),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u121 Z3060 121),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R Z886 u20 20),(R (R Z7072 u28 28) u74 74),(R Z886 u20 20),(R Z886 u20 20)⟩,(R u71 Z2013 71),Z3546,Z5460⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R (R Z5652 u32 32) u96 96) u124 124) u127 127),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1114,Z7377,Z1114,Z1114⟩,(R (R Z2453 u79 79) u127 127),Z3895⟩,⟨⟨(R u71 Z361 71),Z6782,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,(R Z7623 u44 44),Z1389,Z1389⟩,Z2761,(R Z4749 u124 124)⟩,⟨⟨Z650,Z6903,Z650,Z650⟩,⟨(R u36 Z1773 36),(R (R Z7849 u44 44) u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z3328,(R Z5221 u127 127)⟩,⟨⟨Z915,(R (R Z7130 u28 28) u74 74),Z915,Z915⟩,Z2083,Z3651,(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5835 u120 120) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),(R Z7432 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2516 57),(R Z4046 u127 127)⟩,⟨⟨Z443,(R Z6808 u28 28),Z443,Z443⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7703 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2873 u120 120) u127 127),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),Z6946,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1894,Z3386,(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R u84 Z1000 84),(R (R Z7172 u52 52) u74 74),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3719,(R Z5578 u120 120)⟩⟩,⟨⟨⟨Z288,Z6728,Z288,Z288⟩,⟨Z1235,Z7480,Z1235,Z1235⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z4416 u124 124)⟩,⟨⟨Z519,(R Z6843 u28 28),Z519,Z519⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z7760 u28 28),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u121 Z2961 121),(R Z4899 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z7029 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u98 Z1951 98),Z3470,Z5391⟩,⟨⟨(R u84 Z1018 84),Z7227,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2223,Z3789,(R (R Z5612 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5617 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,(R Z7248 u28 28),Z1032,Z1032⟩,Z2238,Z3808⟩,⟨⟨Z294,(R Z6735 u74 74),Z294,Z294⟩,⟨(R u121 Z1270 121),(R (R Z7527 u28 28) u44 44),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2613,(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z543,Z6851,Z543,Z543⟩,⟨(R Z1680 u34 34),(R (R Z7768 u28 28) u52 52),(R Z1680 u34 34),(R Z1680 u34 34)⟩,(R u57 Z3019 57),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u1 Z827 1),(R Z7040 u74 74),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u7 Z1981 7),Z3489,(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z7292 u52 52),Z1076,Z1076⟩,(R (R Z2342 u110 110) u125 125),Z3862⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z6759,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z7590 u28 28),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,Z2664,(R Z4618 u127 127)⟩,⟨⟨(R Z596 u74 74),(R (R Z6879 u44 44) u52 52),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R (R u98 Z1759 98) u100 100),Z7820,(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5013⟩,⟨⟨(R u84 Z892 84),(R Z7082 u74 74),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2022 71),Z3566,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5750 u120 120) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7400,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u112 Z2489 112),Z3973⟩,⟨⟨(R u71 Z370 71),(R Z6789 u44 44),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1423,Z7636,Z1423,Z1423⟩,(R Z2771 u125 125),(R (R Z4786 u32 32) u96 96)⟩,⟨⟨Z657,(R Z6913 u44 44),Z657,Z657⟩,(R Z1813 u100 100),Z3351,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R Z938 u20 20),(R Z7152 u74 74),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u121 Z2112 121),Z3666,Z5533⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5868 u124 124) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z7446 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2541 121),Z4082⟩,⟨⟨Z457,(R Z6814 u44 44),Z457,Z457⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7724,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z4837 u32 32) u96 96) u127 127)⟩,⟨⟨(R u7 Z725 7),Z6975,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1905,Z3415,(R (R Z5344 u32 32) u96 96)⟩,⟨⟨(R u84 Z1006 84),(R Z7198 u44 44),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2189,Z3739,(R (R Z5598 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,(R (R Z7255 u28 28) u52 52),Z1051,Z1051⟩,(R u112 Z2269 112),Z3828⟩,⟨⟨(R u7 Z309 7),(R Z6742 u74 74),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),Z7538,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2634 u52 52),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨Z547,Z6855,Z547,Z547⟩,⟨(R u98 (R u65 Z1695 65) 98),Z7779,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u57 Z3029 57),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z7048 u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1990 7),Z3500,(R (R Z5435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1081 30),(R Z7305 u52 52),(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2401,Z3868⟩,⟨⟨(R u7 Z338 7),Z6763,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z7601 u44 44),Z1358,Z1358⟩,Z2719,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z609,(R Z6886 u74 74),Z609,Z609⟩,⟨(R u98 Z1763 98),(R Z7830 u52 52),(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R (R Z3234 u61 61) u64 64),(R Z5052 u124 124)⟩,⟨⟨(R u84 Z902 84),(R Z7096 u74 74),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u36 Z2036 36),Z3611,(R (R Z5508 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5785 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R Z7409 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u128 (R u112 Z2499 112) 128),Z4010⟩,⟨⟨(R u1 Z396 1),Z6793,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,Z7667,Z1447,Z1447⟩,Z2828,Z4805⟩,⟨⟨Z680,Z6935,Z680,Z680⟩,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),Z3357,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R u84 Z947 84),(R (R Z7156 u52 52) u74 74),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2121 121),Z3689,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6713 u74 74),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z7457 u44 44),Z1182,Z1182⟩,(R u121 Z2548 121),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z466,(R Z6829 u28 28),Z466,Z466⟩,⟨Z1566,(R (R Z7737 u28 28) u44 44),Z1566,Z1566⟩,(R u57 Z2939 57),Z4864⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z6994 u28 28),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,Z1920,Z3425,(R (R (R Z5349 u32 32) u96 96) u120 120)⟩,⟨⟨(R u84 Z1011 84),(R Z7205 u28 28),(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R Z2210 u44 44),Z3757,(R (R Z5603 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5627 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,Z7273,Z1058,Z1058⟩,(R (R Z2292 u100 100) u124 124),Z3835⟩,⟨⟨(R u71 Z319 71),(R (R Z6746 u52 52) u74 74),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1288,(R Z7557 u44 44),Z1288,Z1288⟩,Z2645,(R (R (R Z4457 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z6869,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z7785 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3034 57),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z864,(R Z7068 u74 74),Z864,Z864⟩,(R u7 Z1996 7),Z3519,(R (R (R Z5440 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z7355 u28 28),Z1103,Z1103⟩,(R u112 Z2428 112),Z3882⟩,⟨⟨(R u7 Z342 7),Z6772,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),Z7613,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2743 u54 54) u61 61),Z4746⟩,⟨⟨(R Z646 u79 79),(R Z6894 u74 74),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u36 Z1768 36),(R (R Z7844 u44 44) u52 52),(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z3325,Z5198⟩,⟨⟨(R u84 Z906 84),(R Z7122 u74 74),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u112 Z2058 112),Z3642,(R (R Z5513 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5810 u127 127),Z141,Z141⟩,⟨(R u7 Z1148 7),Z7420,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2509 57),Z4030⟩,⟨⟨(R u65 Z430 65),(R Z6804 u52 52),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,(R (R Z7693 u28 28) u44 44),Z1490,Z1490⟩,Z2863,(R Z4824 u124 124)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z6941,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,Z1879,Z3382,(R Z5284 u127 127)⟩,⟨⟨Z969,(R (R Z7165 u52 52) u74 74),Z969,Z969⟩,(R u121 Z2128 121),Z3712,(R Z5558 u127 127)⟩⟩,⟨⟨⟨Z270,Z6720,Z270,Z270⟩,⟨(R u84 Z1209 84),(R Z7472 u52 52),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z514,(R Z6839 u28 28),Z514,Z514⟩,⟨Z1590,(R (R Z7752 u28 28) u52 52),Z1590,Z1590⟩,(R u121 Z2955 121),Z4890⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z7017,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,(R (R (R Z1945 u34 34) u46 46) u54 54),Z3437,(R Z5372 u127 127)⟩,⟨⟨(R u84 Z1015 84),Z7220,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2217,Z3778,(R (R (R Z5607 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,Z7278,Z1072,Z1072⟩,(R (R Z2318 u46 46) u61 61),Z3858⟩,⟨⟨(R u71 Z326 71),Z6751,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1316,(R (R Z7562 u44 44) u52 52),Z1316,Z1316⟩,Z2660,Z4518⟩,⟨⟨Z591,(R Z6874 u44 44),Z591,Z591⟩,⟨(R u98 Z1755 98),(R (R Z7792 u44 44) u52 52),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R Z3069 u124 124) u127 127),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R Z887 u20 20),(R Z7073 u74 74),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2016 71),Z3547,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),Z7378,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u112 Z2485 112),(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R u71 Z362 71),(R Z6783 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,Z7624,Z1391,Z1391⟩,(R (R Z2766 u118 118) u125 125),(R Z4750 u127 127)⟩,⟨⟨(R Z651 u79 79),Z6905,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1791,(R (R Z7851 u44 44) u52 52),Z1791,Z1791⟩,Z3335,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z917,(R (R Z7132 u28 28) u74 74),Z917,Z917⟩,(R u57 Z2086 57),Z3656,(R (R (R Z5518 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5862 u124 124) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1165 71),Z7437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2518 57),Z4058⟩,⟨⟨Z452,Z6809,Z452,Z452⟩,⟨(R (R Z1498 u94 94) u125 125),Z7704,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2875 u120 120) u127 127),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u7 Z714 7),Z6964,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1899,Z3388,Z5330⟩,⟨⟨(R u84 Z1001 84),Z7181,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R (R Z2161 u34 34) u46 46) u58 58),Z3733,(R Z5580 u127 127)⟩⟩,⟨⟨⟨Z290,(R Z6729 u52 52),Z290,Z290⟩,⟨(R u57 Z1239 57),(R Z7481 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u98 Z2589 98),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z529,(R (R Z6844 u28 28) u44 44),Z529,Z529⟩,⟨Z1659,(R (R Z7761 u28 28) u52 52),Z1659,Z1659⟩,(R u121 Z2962 121),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u1 Z819 1),(R Z7031 u44 44),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1954,Z3471,(R Z5409 u120 120)⟩,⟨⟨(R u84 Z1019 84),Z7233,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2224,Z3801,(R (R Z5613 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5619 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R Z7250 u28 28),Z1044,Z1044⟩,Z2239,Z3823⟩,⟨⟨Z295,(R Z6737 u74 74),Z295,Z295⟩,⟨(R u121 Z1271 121),Z7532,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2629,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R Z544 u79 79),(R Z6852 u44 44),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7776,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u57 Z3020 57),Z4944⟩,⟨⟨(R u65 Z840 65),(R Z7042 u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1984 7),Z3491,(R (R Z5432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z7293,Z1077,Z1077⟩,(R (R Z2344 u110 110) u125 125),Z3863⟩,⟨⟨(R u7 Z335 7),(R Z6760 u44 44),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z7592 u28 28),Z1341,Z1341⟩,Z2665,(R Z4716 u124 124)⟩,⟨⟨Z597,(R Z6881 u52 52),Z597,Z597⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z7821 u52 52),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,Z3231,(R Z5027 u124 124)⟩,⟨⟨(R u84 Z894 84),(R Z7084 u74 74),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2023 71),Z3572,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5752 u124 124) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z7402,Z1129,Z1129⟩,(R u128 (R u112 Z2490 112) 128),Z3974⟩,⟨⟨(R u1 Z389 1),Z6790,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1428 84),(R (R Z7648 u28 28) u44 44),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2825,Z4791⟩,⟨⟨(R u30 Z658 30),Z6923,(R u30 Z658 30),(R u30 Z658 30)⟩,(R Z1814 u100 100),Z3352,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R Z940 u20 20),(R Z7153 u74 74),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2115 121),Z3670,Z5534⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5869 u120 120) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z7448 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2542 121),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨Z458,Z6815,Z458,Z458⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7725 u52 52),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4855⟩,⟨⟨Z758,Z6985,Z758,Z758⟩,Z1911,Z3418,(R (R Z5346 u32 32) u96 96)⟩,⟨⟨(R u84 Z1007 84),(R Z7200 u52 52),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2204,Z3750,(R (R Z5599 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,Z7260,Z1053,Z1053⟩,Z2272,Z3829⟩,⟨⟨(R u7 Z314 7),(R Z6743 u74 74),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),Z7547,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2635 u52 52),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨Z548,Z6864,Z548,Z548⟩,⟨(R u65 Z1698 65),(R Z7780 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3030 57),(R Z4977 u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z7049 u44 44) u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1992 7),Z3501,(R (R Z5437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z7313,Z1082,Z1082⟩,Z2413,Z3875⟩,⟨⟨(R u7 Z339 7),Z6764,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1361,(R Z7603 u52 52),Z1361,Z1361⟩,Z2735,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z631,(R Z6888 u74 74),Z631,Z631⟩,⟨(R (R u98 Z1764 98) u100 100),Z7834,(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,Z3317,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z7100 u74 74),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u36 Z2042 36),Z3613,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5786 u120 120) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z7412,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u128 (R u112 Z2500 112) 128),Z4014⟩,⟨⟨(R u1 Z401 1),Z6795,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1473 u61 61),Z7668,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2830,(R Z4811 u124 124)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z6936 u28 28),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z3372,(R (R (R Z5244 u32 32) u96 96) u120 120)⟩,⟨⟨(R u84 Z948 84),(R Z7158 u74 74),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u121 Z2123 121),Z3696,(R Z5541 u127 127)⟩⟩,⟨⟨⟨Z247,Z6715,Z247,Z247⟩,⟨Z1198,(R Z7459 u52 52),Z1198,Z1198⟩,(R u121 Z2550 121),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z496,Z6834,Z496,Z496⟩,⟨Z1571,(R (R Z7739 u28 28) u52 52),Z1571,Z1571⟩,(R u57 Z2945 57),(R Z4866 u124 124)⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z6997 u28 28) u44 44),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,Z1922,Z3427,(R (R (R Z5350 u32 32) u96 96) u124 124)⟩,⟨⟨(R u84 Z1012 84),Z7208,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R Z2212 u44 44),Z3763,(R (R Z5604 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5628 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z7274 u44 44),Z1064,Z1064⟩,Z2295,Z3837⟩,⟨⟨(R u71 Z321 71),(R Z6747 u74 74),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1293 30),Z7558,(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2646,(R (R (R Z4459 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z6870 u44 44),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u98 Z1743 98),(R Z7787 u44 44),(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R u121 Z3058 121),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z873,(R Z7069 u74 74),Z873,Z873⟩,(R u71 Z2007 71),Z3521,(R (R (R Z5441 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z7366 u44 44),Z1105,Z1105⟩,(R u112 Z2429 112),Z3883⟩,⟨⟨(R u7 Z343 7),Z6779,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,(R Z7614 u44 44),Z1373,Z1373⟩,(R (R Z2744 u54 54) u61 61),Z4747⟩,⟨⟨(R Z647 u79 79),(R Z6895 u74 74),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u36 Z1770 36),(R Z7845 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z3326,Z5204⟩,⟨⟨Z908,(R Z7123 u74 74),Z908,Z908⟩,(R u112 Z2071 112),Z3645,(R (R Z5515 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z5814 u120 120) u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u7 Z1149 7),(R Z7421 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2512 57),(R Z4038 u120 120)⟩,⟨⟨(R u65 Z431 65),Z6806,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7698,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2864,(R Z4825 u127 127)⟩,⟨⟨(R u7 Z707 7),Z6943,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1883,Z3384,(R (R Z5314 u32 32) u96 96)⟩,⟨⟨(R u84 Z998 84),(R (R Z7167 u44 44) u74 74),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2136,Z3713,(R Z5563 u120 120)⟩⟩,⟨⟨⟨Z286,(R Z6721 u28 28),Z286,Z286⟩,⟨(R u84 Z1220 84),Z7474,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z515,(R Z6841 u28 28),Z515,Z515⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z7755 u28 28) u44 44),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u121 Z2956 121),(R Z4892 u124 124)⟩,⟨⟨Z811,(R Z7018 u44 44),Z811,Z811⟩,(R (R Z1947 u34 34) u54 54),Z3439,Z5374⟩,⟨⟨(R u84 Z1016 84),Z7222,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2221,Z3780,(R (R Z5608 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5638 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1073,(R Z7283 u44 44),Z1073,Z1073⟩,(R (R Z2320 u46 46) u61 61),Z3859⟩,⟨⟨(R u71 Z328 71),Z6753,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7581,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2661,(R Z4582 u124 124)⟩,⟨⟨(R Z593 u74 74),Z6875,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u98 Z1756 98),(R Z7796 u52 52),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z4988 u32 32) u96 96) u120 120)⟩,⟨⟨(R Z888 u20 20),(R Z7075 u74 74),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u71 Z2018 71),Z3548,Z5469⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5721,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z7381 u52 52),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u128 (R u112 Z2486 112) 128),Z3931⟩,⟨⟨(R u71 Z363 71),Z6786,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R Z7625 u52 52),Z1392,Z1392⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨Z652,Z6906,Z652,Z652⟩,Z1802,Z3337,Z5225⟩,⟨⟨Z928,(R (R (R Z7133 u28 28) u44 44) u74 74),Z928,Z928⟩,(R u57 Z2089 57),Z3658,(R (R (R Z5519 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5864 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z7439,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2524 57),(R (R Z4069 u32 32) u96 96)⟩,⟨⟨Z453,Z6811,Z453,Z453⟩,⟨(R u62 (R u30 Z1507 30) 62),Z7713,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u7 Z716 7),Z6965,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1900,Z3390,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u84 Z1003 84),(R Z7192 u28 28),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z3735,(R Z5582 u124 124)⟩⟩,⟨⟨⟨Z291,(R Z6731 u74 74),Z291,Z291⟩,⟨(R u57 Z1248 57),Z7494,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u98 Z2596 98),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z535,(R Z6845 u28 28),Z535,Z535⟩,⟨(R u1 Z1672 1),(R (R Z7763 u28 28) u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2963 121),(R (R Z4903 u124 124) u127 127)⟩,⟨⟨(R u1 Z821 1),(R Z7034 u52 52),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u98 Z1957 98),Z3472,(R Z5411 u127 127)⟩,⟨⟨(R u84 Z1021 84),Z7241,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2225,Z3803,(R (R (R Z5614 u32 32) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19197 ok19197)
