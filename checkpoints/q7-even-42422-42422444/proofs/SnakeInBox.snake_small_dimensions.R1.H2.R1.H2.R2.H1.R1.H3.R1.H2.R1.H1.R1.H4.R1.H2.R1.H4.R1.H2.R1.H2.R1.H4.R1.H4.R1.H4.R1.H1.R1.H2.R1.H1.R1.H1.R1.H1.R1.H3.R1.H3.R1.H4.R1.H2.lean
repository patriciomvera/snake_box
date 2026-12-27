import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s27499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855193845887406506012) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 8265006135112823734324) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495239061920055308) (lf 1103503965637296166) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1085498367919587536)) (node (node (lf 112711552835717) (lf 126454307012636) (lf 112711552835717) (lf 112711552835717)) (node (lf 1958055) (lf 123157516910646) (lf 1958055) (lf 1958055)) (node (lf 9003002018649834406084) (lf 8781397851398063046664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3482023)) (node (node (lf 14429905047) (lf 105564391079976) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161174) (lf 9150548936441364922432) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321431) (lf 8560262109091584475156) (lf 15101321431) (lf 15101321431)) (lf 3178821)) (node (node (lf 2617548835) (lf 9150404810258172526636) (lf 2617548835) (lf 2617548835)) (node (lf 4362477601) (lf 9150621006130030886998) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642341) (lf 8560262132181328658494) (lf 66528037642341) (lf 66528037642341)) (lf 3506545))) (node (node (node (lf 1597587) (lf 6862999529118679597084) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957412) (lf 7896125296833490157620) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132620) (lf 1103492972668338246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859795)) (node (node (lf 3288473609) (lf 8634040082585348653084) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 7822284280641524072506) (lf 16174686381) (lf 16174686381)) (node (lf 135804116066455) (lf 7674755336560062316552) (lf 135804116066455) (lf 135804116066455)) (lf 3195157)) (node (node (lf 118757323341960) (lf 131952670539816) (lf 118757323341960) (lf 118757323341960)) (node (lf 1405189058732671028) (lf 136353133035596) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1013431976714698912) (lf 8560036935707285307424) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391821)) (node (node (lf 55528894308389) (lf 8486367059599694495788) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 1103472077786349576) (lf 13624729795) (lf 13624729795)) (lf 1117024664621465768) (lf 3383707))) (node (node (node (lf 11074084997) (lf 7896026204447548293148) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 8855401024664405458996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750395921) (lf 5903633718300100444168) (lf 53331750395921) (lf 53331750395921)) (lf 7986798647)) (node (node (lf 14161207443) (lf 9150359772062875484200) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 7896161328929044070458) (lf 12550856883) (lf 12550856883)) (node (lf 16711885015) (lf 7231790286609372577804) (lf 16711885015) (lf 16711885015)) (lf 3293473)) (node (node (lf 2214830101) (lf 9150593959243499175976) (lf 2214830101) (lf 2214830101)) (node (lf 532539) (lf 128657893703776) (lf 532539) (lf 532539)) (node (lf 1603336999258325028) (lf 7969849213937586257956) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277145)) (node (node (lf 810742502202318980) (lf 8634085127377715462188) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 116561924366468) (lf 1103492968776024076) (lf 116561924366468) (lf 116561924366468)) (lf 16175177933) (lf 864785690750451719))) (node (node (node (lf 9740061023700435124228) (lf 9150422815860589019164) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 102266795671606) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 7969714090555602108424) (lf 14295916691) (lf 14295916691)) (lf 136905574121688)) (node (node (lf 14295474325) (lf 100066832859176) (lf 14295474325) (lf 14295474325)) (node (lf 134152566636692) (lf 131954281152576) (lf 134152566636692) (lf 134152566636692)) (node (lf 1810645) (lf 7969732107153134878732) (lf 1810645) (lf 1810645)) (lf 3211569)) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 963886875201421396) (lf 4228341815) (lf 4228341815)) (node (lf 127008828350631) (lf 7969786166841337839658) (lf 127008828350631) (lf 127008828350631)) (lf 3309929)) (node (node (lf 1384489) (lf 9150404814656219037748) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 1103496268653133856) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194343) (lf 15435874315)))) (node (node (node (node (lf 548871) (lf 6862963500321660567580) (lf 548871) (lf 548871)) (node (lf 7046766601) (lf 8855301945472603127860) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082829) (lf 1103490772168654896) (lf 114912724082829) (lf 114912724082829)) (lf 1085497268139327664)) (node (node (lf 112161729912964) (lf 918820092602056732) (lf 112161729912964) (lf 112161729912964)) (node (lf 35737416605737) (lf 131953610063926) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 7305703361494888349704) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227913)) (node (node (lf 10134659209) (lf 864783494143279144) (lf 10134659209) (lf 10134659209)) (node (lf 4362526773) (lf 9150593972437638709312) (lf 4362526773) (lf 4362526773)) (node (lf 53332690018337) (lf 7969849206241004863510) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 11476967587) (lf 7896044227642150830124) (lf 11476967587) (lf 11476967587)) (node (lf 12953567392) (lf 1117015860944076896) (lf 12953567392) (lf 12953567392)) (node (lf 13282160193960349040680) (lf 8560262135479863541828) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473779))) (node (node (node (lf 872488965) (lf 7822230220953321111580) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 8633995059783214399540) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1103512764146368586) (lf 5436465223) (lf 5436465223)) (lf 2040053)) (node (node (lf 5436219409) (lf 1035913683048103964) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766697) (lf 8633941019886220738618) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076770979996205891734) (lf 8560262102494514708488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227927)) (node (node (lf 10404224882845061103626) (lf 7896161319033439420456) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 126458065109076) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 7969885240535582031904) (lf 7181475939) (lf 7181475939)) (lf 3211601)) (node (node (lf 95119098552483) (lf 116559775957036) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 1103489669972656136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630363545429098570) (lf 3506559))) (node (node (node (lf 13221601413) (lf 8855256896282189807644) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 8634085131775761973300) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 6493929528659879837704) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130743)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8265105217603160948794) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570708) (lf 7969660049559096819724) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309861)) (node (node (lf 88521223397517) (lf 1116985074618499112) (lf 88521223397517) (lf 88521223397517)) (node (lf 532533) (lf 15704342628) (lf 532533) (lf 532533)) (node (lf 61029942616103) (lf 6494019617145101828134) (lf 61029942616103) (lf 61029942616103)) (lf 3490145)) (node (node (lf 10847144904496058220550) (lf 9150620983040286703660) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027736546106338197510) (lf 1103472078591655956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1957999) (lf 918833285130780683))) (node (node (node (lf 11275411588) (lf 7896071240443822080028) (lf 11275411588) (lf 11275411588)) (node (lf 1062946280693907620) (lf 9150422830154240180278) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728707) (lf 8560027915313891016712) (lf 1728707) (lf 1728707)) (lf 16376496348)) (node (node (lf 99516339626117) (lf 819747497869492264) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405335) (lf 7896161332227578953792) (lf 3691405335) (lf 3691405335)) (node (lf 15101305037) (lf 7969786150348663422988) (lf 15101305037) (lf 15101305037)) (lf 3326257)) (node (node (lf 6375596055) (lf 8486313016404165951532) (lf 6375596055) (lf 6375596055)) (node (lf 12953575607) (lf 8855446078252865290324) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266394278) (lf 8781623050071129653290) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441003)) (node (node (lf 57727112241189) (lf 7822257255745224917044) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206375243971) (lf 1103478676735262756) (lf 129206375243971) (lf 129206375243971)) (lf 62129856913489) (lf 6346436651858344083484)))) (node (node (node (node (lf 286739) (lf 7822194192156302082076) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 117659824472116) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 1103489673596534846) (lf 114912724033677) (lf 114912724033677)) (lf 1666396739890462770)) (node (node (lf 647179) (lf 8265096193911231774748) (lf 647179) (lf 647179)) (node (lf 62126769446929) (lf 9150548930943806783542) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106488855) (lf 8560081958509419560968) (lf 48934106488855) (lf 48934106488855)) (lf 3178765)) (node (node (lf 14563860617) (lf 9150449844055423057960) (lf 14563860617) (lf 14563860617)) (node (lf 8120705079) (lf 9150620994035402981440) (lf 8120705079) (lf 8120705079)) (node (lf 1585320401457315872) (lf 6125057707475405668378) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 15235080355) (lf 8633913990591875072044) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 1080990361923141732) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803303) (lf 8781695123058330501190) (lf 136905372803303) (lf 136905372803303)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 8486313007608072929308) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 954862083760619572) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 5682227753418909384712) (lf 6375989323) (lf 6375989323)) (lf 991351)) (node (node (lf 1812127763) (lf 9150638988642703196188) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564863656) (lf 116560715481146) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526426882133) (lf 5534689831825006821388) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 12550627475) (lf 9150539916047970631720) (lf 12550627475) (lf 12550627475)) (node (lf 11584834533905444192282) (lf 123159664394326) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15772475619) (lf 6494001601647080685604) (lf 15772475619) (lf 15772475619)) (lf 3375445)) (node (node (lf 95119098552453) (lf 126455380754476) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868503918561476612) (lf 1103509461182251016) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1071986469458690250) (lf 837755296490422279))) (node (node (node (lf 7231862348606289805445) (lf 7527109337371195686940) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288703013) (lf 1053941275965554740) (lf 3288703013) (lf 3288703013)) (node (lf 16107839692) (lf 6125012661583527231496) (lf 16107839692) (lf 16107839692)) (lf 2039929)) (node (node (lf 10182836931262867980292) (lf 8264952085320225423400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 434213) (lf 1008908577824047162) (lf 434213) (lf 434213)) (node (lf 14967005339) (lf 5903633720499123699724) (lf 14967005339) (lf 14967005339)) (lf 3260711)) (node (node (lf 990879889489084564) (lf 8855491090059883266088) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 434205) (lf 131956831289446) (lf 434205) (lf 434205)) (node (lf 108203214782563847118798886) (lf 8781442903887011250214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 100616656707747) (lf 7084369478396991160372) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023044291) (lf 1103473178505953306) (lf 127008023044291) (lf 127008023044291)) (lf 7584211047) (lf 12885426187))) (node (node (node (lf 614411) (lf 8633941003393546321948) (lf 614411) (lf 614411)) (node (lf 1450155) (lf 7896071254737473241142) (lf 1450155) (lf 1450155)) (node (lf 48933972254741) (lf 7010510420318724866056) (lf 48933972254741) (lf 48933972254741)) (lf 210014640521278)) (node (node (lf 1237015) (lf 9150404808059149271080) (lf 1237015) (lf 1237015)) (node (lf 7986405415) (lf 8634031095177303195712) (lf 7986405415) (lf 7986405415)) (node (lf 14832738461) (lf 7969903243938975268876) (lf 14832738461) (lf 14832738461)) (lf 3277113)) (node (node (lf 53330676293661) (lf 6863008545114027376684) (lf 53330676293661) (lf 53330676293661)) (node (lf 532543) (lf 9150621005030519259220) (lf 532543) (lf 532543)) (node (lf 9076870067985174806694) (lf 8560226095687728234544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 2751782921) (lf 8486340042399976734772) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 1103500666968145956) (lf 1679437) (lf 1679437)) (lf 1657386792662138960) (lf 7084306414808068325404)))) (node (node (node (node (lf 1204357) (lf 8633850931400998748188) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 128654940913716) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886822541) (lf 1103492972534120516) (lf 130305886822541) (lf 130305886822541)) (lf 2007219)) (node (node (lf 2214731789) (lf 8855392004271011168284) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333628944) (lf 1116992771199893558) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 122610110881991) (lf 7305793433487435923464) (lf 122610110881991) (lf 122610110881991)) (lf 3244303)) (node (node (lf 14563942537) (lf 123156577386536) (lf 14563942537) (lf 14563942537)) (node (lf 8120606761) (lf 13691027532) (lf 8120606761) (lf 8120606761)) (node (lf 123710025113761) (lf 8560172040397571784730) (lf 123710025113761) (lf 123710025113761)) (lf 3244363)) (node (node (lf 1351717) (lf 7527136367765052981292) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9150639029324633423974) (lf 13356277955) (lf 13356277955)) (node (lf 136355549880550) (lf 8781695128555888640080) (lf 136355549880550) (lf 136355549880550)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 6863008536317934354460) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 9150539922645040398388) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 6272559592575707807752) (lf 7449862223) (lf 7449862223)) (lf 974951)) (node (node (lf 10403094675) (lf 6862963506918730334248) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 126456320278586) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 6124985642184786214924) (lf 123709622509781) (lf 123709622509781)) (lf 3178785)) (node (node (lf 18143888236557) (lf 8634040089182418419752) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 131955757547606) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772442787) (lf 7969759141945038684196) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 810742502202319010) (lf 954857685714108460) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 116561924366530) (lf 1103469879031496716) (lf 116561924366530) (lf 116561924366530)) (lf 1071985919098699946) (lf 954848888546885643))) (node (node (node (lf 581639) (lf 837755299309240348) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8855491096656953032756) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 7674539163777948139528) (lf 5839151123) (lf 5839151123)) (lf 1121531563521933528)) (node (node (lf 12147925139) (lf 8855247895680004816936) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 123158187999296) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060556353690) (lf 7969714092754625363980) (lf 122060556353690) (lf 122060556353690)) (lf 3195179)) (node (node (lf 2214846491) (lf 6862999537914772619308) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244511) (lf 136355548954736) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407277777095) (lf 8560226090190170095654) (lf 131407277777095) (lf 131407277777095)) (lf 3424615)) (node (node (lf 127005875314855) (lf 8264961099116549947444) (lf 127005875314855) (lf 127005875314855)) (node (lf 15436792007) (lf 1103473178908606496) (lf 15436792007) (lf 15436792007)) (lf 7449960527) (lf 15033171975))) (node (node (node (lf 81000833945388945089052676) (lf 116558702215196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400999) (lf 9150449851752004452406) (lf 1400999) (lf 1400999)) (node (lf 1531270608053633044) (lf 7674593206973476683784) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139)) (node (node (lf 10256777044239291965446) (lf 7896044225443127574568) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 963875880085143616) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338127) (lf 8560036929110215540756) (lf 6510338127) (lf 6510338127)) (lf 3277119)) (node (node (lf 15100813469) (lf 8264961094718503436332) (lf 15100813469) (lf 15100813469)) (node (lf 4362592289) (lf 8855446079352376918102) (lf 4362592289) (lf 4362592289)) (node (lf 57731273498665) (lf 8781695110963702595632) (lf 57731273498665) (lf 57731273498665)) (lf 3408241)) (node (node (lf 26940786647049) (lf 105565196386356) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1103486373450989606) (lf 44535388872717) (lf 44535388872717)) (lf 132507192074417) (lf 8264898035527627112476))))) (node (node (node (node (node (lf 155653) (lf 9150341751067296202780) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 864790091213045812) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 1103509463195516966) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367919587504)) (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (node (lf 1958079) (lf 12214632502) (lf 1958079) (lf 1958079)) (node (lf 9003002018649834406036) (lf 6494019600652427411464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3514795)) (node (node (lf 118209782145171) (lf 7822284270745919422504) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 1008911876358930496) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15034212566) (lf 8781695095570539806740) (lf 15034212566) (lf 15034212566)) (lf 3195205)) (node (node (lf 2885984291) (lf 7084387488397454164012) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 9150639020528540401750) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454227497) (lf 8781623061066245931070) (lf 62129454227497) (lf 62129454227497)) (lf 3359091))) (node (node (node (lf 1597603) (lf 7084360458003596869660) (lf 1597603) (lf 1597603)) (node (lf 1044928033423917192) (lf 8265060178308352278580) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 1103509465343000646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859763)) (node (node (lf 5435957257) (lf 9150548916650155622428) (lf 5435957257) (lf 5435957257)) (node (lf 12953460905) (lf 7896071256936496496698) (lf 12953460905) (lf 12953460905)) (node (lf 9076798002144061571270) (lf 7969930263337716285448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227925)) (node (node (lf 118757994446984) (lf 136350717116456) (lf 118757994446984) (lf 118757994446984)) (node (lf 1405189058061565992) (lf 117661971955796) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1013431976446263456) (lf 7969786161343779700768) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440973)) (node (node (lf 55528894341157) (lf 8855301941074556616748) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1103473177297993736) (lf 14161600707) (lf 14161600707)) (lf 136355549880488) (lf 3408255))) (node (node (node (lf 13221568645) (lf 8264961085922410414108) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 9150548929844295155764) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 6051207670890045292552) (lf 62128917192721) (lf 62128917192721)) (lf 7986667575)) (node (node (lf 12013756563) (lf 6715425583125804515368) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8265096210403906191418) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 7305577262904345001996) (lf 15101272277) (lf 15101272277)) (lf 3178789)) (node (node (lf 2214830093) (lf 1035920280117870632) (lf 2214830093) (lf 2214830093)) (node (lf 483381) (lf 131956428636256) (lf 483381) (lf 483381)) (node (lf 1603338648727093284) (lf 8560226089090658467876) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3318163)) (node (node (lf 1368103) (lf 1035922479141126188) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1103500665357533196) (lf 1630279) (lf 1630279)) (lf 16175177901) (lf 12080021511))) (node (node (node (lf 1188972292462395396) (lf 105563585773596) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304007577741) (lf 8264979114614571089974) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761491) (lf 6125057697579801018376) (lf 1761491) (lf 1761491)) (lf 2007277)) (node (node (lf 12147925125) (lf 7822239234749645635624) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 1810637) (lf 8560036924712169029644) (lf 1810637) (lf 1810637)) (lf 3244337)) (node (node (lf 4228112411) (lf 7896017206044386557996) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893935570974) (lf 8486466160781729382484) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 131407143297191) (lf 7969849217236121141290) (lf 131407143297191) (lf 131407143297191)) (lf 3342697)) (node (node (lf 26940786663461) (lf 7084387492795500675124) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328513094859710474) (lf 1103509462792863776) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16040943847) (lf 112156897542151)))) (node (node (node (node (lf 155659) (lf 7084324429206577840156) (lf 155659) (lf 155659)) (node (lf 97318121824421) (lf 9150449850652492824628) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 1103492971191943216) (lf 112713566560397) (lf 112713566560397)) (lf 974947)) (node (node (lf 112161730035853) (lf 8633995046589074866204) (lf 112161730035853) (lf 112161730035853)) (node (lf 62125695672361) (lf 136351656640566) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 7453277314084833198088) (lf 1761367) (lf 1761367)) (lf 3260681)) (node (node (lf 14563860629) (lf 8486367057400671240232) (lf 14563860629) (lf 14563860629)) (node (lf 3691421737) (lf 1080969471202197568) (lf 3691421737) (lf 3691421737)) (node (lf 53332689952801) (lf 7969876227838769135638) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 12013838499) (lf 8264979109117012951084) (lf 12013838499) (lf 12013838499)) (node (lf 106115624206496) (lf 9150621011627589025888) (lf 106115624206496) (lf 106115624206496)) (node (lf 13282196222757368004648) (lf 8781695121958818873412) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 7896017197248293535772) (lf 1409359877) (lf 1409359877)) (node (lf 10994520700901422022666) (lf 8855355988668131672116) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6376005711) (lf 1103509466550960216) (lf 6376005711) (lf 6376005711)) (lf 2007253)) (node (node (lf 1204243) (lf 1053928081826021404) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 8855301948771138011194) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061472918) (lf 8781623031379431981064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079)) (node (node (lf 102814874558611) (lf 8265096200508301541416) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341811) (lf 128657088397396) (lf 4228341811) (lf 4228341811)) (node (lf 7181492323) (lf 8560262115688654241824) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 99517145063587) (lf 117659287601196) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 1103490769484300296) (lf 1613893) (lf 1613893)) (lf 1630363545429098538) (lf 3539327))) (node (node (node (lf 11074183301) (lf 9150404801462079504412) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 8855446060660679245876) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353741) (lf 8781325793804024987656) (lf 132506252353741) (lf 132506252353741)) (lf 16577781975)) (node (node (lf 46732801122323) (lf 7527082322370501181480) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 963872581550260282) (lf 1482805) (lf 1482805)) (node (lf 14967087307) (lf 8191020978444014092300) (lf 14967087307) (lf 14967087307)) (lf 3162407)) (node (node (lf 86322065875085) (lf 8634112146776456478760) (lf 86322065875085) (lf 86322065875085)) (node (lf 532525) (lf 16107044964) (lf 532525) (lf 532525)) (node (lf 57731273252903) (lf 7453277330577507614758) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 9150638997438796218412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 1103472078725873686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129856929895) (lf 12214255623))) (node (node (node (lf 106507) (lf 8265006121918684200988) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 105565330604086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728659) (lf 8781388844198808289288) (lf 1728659) (lf 1728659)) (lf 7449862207)) (node (node (lf 117108525670533) (lf 8486322021404397453352) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309031) (lf 8265096213702441074752) (lf 4228309031) (lf 4228309031)) (node (lf 15101304989) (lf 7969849200743446724620) (lf 15101304989) (lf 15101304989)) (lf 3178809)) (node (node (lf 6375858207) (lf 8633886968994110799916) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 1080980466318475348) (lf 12819325111) (lf 12819325111)) (node (lf 8781695141208057757862) (lf 7969849220534656024624) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457387)) (node (node (lf 3288670247) (lf 7896044232040197341236) (lf 3288670247) (lf 3288670247)) (node (lf 15772262603) (lf 1103489671851704356) (lf 15772262603) (lf 15772262603)) (lf 62129856913457) (lf 6641584557038233780252)))) (node (node (node (node (lf 548883) (lf 7895981168451274506268) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 123157382692916) (lf 128104984289447) (lf 128104984289447)) (node (lf 121510062301325) (lf 1103490773108179006) (lf 121510062301325) (lf 121510062301325)) (lf 2023669)) (node (node (lf 647199) (lf 954848889621086236) (lf 647199) (lf 647199)) (node (lf 11215908654132547092496) (lf 1008906378800791606) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232641372183) (lf 8781442887394336833544) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 10805747849) (lf 112161460944936) (lf 10805747849) (lf 10805747849)) (node (lf 8120623145) (lf 9150639008433912496192) (lf 8120623145) (lf 8120623145)) (node (lf 1585320401054597152) (lf 6272640667264605274138) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342663)) (node (node (lf 12013887651) (lf 8855274919476792344620) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 1117019159478976612) (lf 5033730115) (lf 5033730115)) (node (lf 132506789404841) (lf 8560262138778398425162) (lf 132506789404841) (lf 132506789404841)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 8633886960198017777692) (lf 2483134469) (lf 2483134469)) (node (lf 12550774955) (lf 8486457135990288580660) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 6124949611188743929864) (lf 7449731147) (lf 7449731147)) (lf 8121147495)) (node (node (lf 5570224147) (lf 9150666010240467468316) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 5682263784414951669772) (lf 66526963769431) (lf 66526963769431)) (lf 3277083)) (node (node (lf 102265051635858) (lf 8265105207707556298792) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015911276699) (lf 14362116182) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 7231871364596804927524) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 99517145063557) (lf 128654404042796) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940561512599404548) (lf 1103512759717183496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1071986469458690218) (lf 918820090991050759))) (node (node (node (lf 73735) (lf 7822257242551085383708) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1080962874132430900) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107962577) (lf 6272586614173472079880) (lf 16107962577) (lf 16107962577)) (lf 8121032793)) (node (node (lf 10182981046450943836164) (lf 810740298614734888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 434197) (lf 112163071557696) (lf 434197) (lf 434197)) (node (lf 14966939803) (lf 6125012663782550487052) (lf 14966939803) (lf 14966939803)) (lf 3309863)) (node (node (lf 990879889489084556) (lf 9150638995239772962856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 368669) (lf 136354877866086) (lf 368669) (lf 368669)) (node (lf 108203214755541699262988326) (lf 7969849215037097885734) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457381)) (node (node (lf 127004935774371) (lf 100067638165556) (lf 127004935774371) (lf 127004935774371)) (node (lf 14362927298) (lf 1103490770692259866) (lf 14362927298) (lf 14362927298)) (lf 7584211023) (lf 1008911876090232839))) (node (node (node (lf 1155085) (lf 8855301932278463594524) (lf 1155085) (lf 1155085)) (node (lf 1450151) (lf 8265006136212335362102) (lf 1450151) (lf 1450151)) (node (lf 1531272257522516036) (lf 7231871349203642138632) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 210014103650366)) (node (node (lf 10256632915856606773254) (lf 7084387486198430908456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8855392024062220468288) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 8560226075896518934540) (lf 1826911) (lf 1826911)) (lf 3326265)) (node (node (lf 10625612834976808796176) (lf 7084369473998944649260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592305) (lf 9150639019429028773972) (lf 4362592305) (lf 4362592305)) (node (lf 1908841) (lf 8191327243009885143088) (lf 1908841) (lf 1908841)) (lf 3309935)) (node (node (lf 7046766631) (lf 8633913994989921583156) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 1103509463061299236) (lf 44535388921925) (lf 44535388921925)) (lf 1657386792662138928) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 8855211860285916020764) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 131953475846196) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 1103503967650562116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023651)) (node (node (lf 3288473613) (lf 8265105201110486532124) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645356941328) (lf 8855491097756464660534) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311441649815) (lf 8560172030501967134728) (lf 119311441649815) (lf 119311441649815)) (lf 3260687)) (node (node (lf 87970997764232) (lf 11275108392) (lf 87970997764232) (lf 87970997764232)) (node (lf 8120705065) (lf 126457528238156) (lf 8120705065) (lf 8120705065)) (node (lf 123709890896033) (lf 8560262112390119358490) (lf 123709890896033) (lf 123709890896033)) (lf 3293515)) (node (node (lf 55528894275619) (lf 7822284272944942678060) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 9150666050922397696102) (lf 13624713411) (lf 13624713411)) (node (lf 1117024664621465768) (lf 8781695132953935151192) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 7084369465202851627036) (lf 4630814725) (lf 4630814725)) (node (lf 12550758563) (lf 8265105214304626065460) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 6493920521460625080328) (lf 1712209) (lf 1712209)) (lf 974935)) (node (node (lf 14161191059) (lf 7084324435803647606824) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 128655343566906) (lf 12550840499) (lf 12550840499)) (node (lf 14564384981) (lf 6272559594774731063308) (lf 14564384981) (lf 14564384981)) (lf 3211553)) (node (node (lf 15944730714125) (lf 9150548923247225389096) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 136353804124246) (lf 104466155389082) (lf 104466155389082)) (node (lf 57731139018789) (lf 7969786163542802956324) (lf 57731139018789) (lf 57731139018789)) (lf 3359063)) (node (node (lf 774711505958748292) (lf 963864884968865836) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 954875284410613892) (lf 1103473177566429196) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175177963) (lf 1053928081825431559))) (node (node (node (lf 1122313) (lf 8486340029205837201436) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 9150639001836842729524) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 8191047997842755108872) (lf 14430150867) (lf 14430150867)) (lf 136905708437736)) (node (node (lf 14295408787) (lf 9150395800859894513704) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751396) (lf 12885721152) (lf 134152566751396) (lf 134152566751396)) (node (lf 120960373571738) (lf 6125057699778824273932) (lf 120960373571738) (lf 120960373571738)) (lf 3244331)) (node (node (lf 2214846487) (lf 7084360466799689891884) (lf 2214846487) (lf 2214846487)) (node (lf 4362592315) (lf 1080976068271964236) (lf 4362592315) (lf 4362592315)) (node (lf 135805324288199) (lf 8560262118987189125158) (lf 135805324288199) (lf 135805324288199)) (lf 3457383)) (node (node (lf 127005875298467) (lf 819754094939258932) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200121538) (lf 1103478676466827296) (lf 126458200121538) (lf 126458200121538)) (lf 13503521126143666995278) (lf 15033171979))) (node (node (node (lf 81000834017446539126980612) (lf 117658213859356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564843) (lf 112162400469046) (lf 1564843) (lf 1564843)) (node (lf 1531272257522401300) (lf 7969741112153366380552) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 8264979106917989695528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 8486466149786613104704) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338079) (lf 7969876226739257507860) (lf 6510338079) (lf 6510338079)) (lf 3309887)) (node (node (lf 123708011454621) (lf 819749696892747820) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 1080981565830103126) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642343) (lf 7969876249829001691198) (lf 66528037642343) (lf 66528037642343)) (lf 3441009)) (node (node (lf 57727649128485) (lf 7527136372163099492404) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495239061920104516) (lf 1103489671985922086) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507057856721) (lf 756690506016423964))))) (node (node (node (node (node (lf 286725) (lf 6641602571436743295004) (lf 286725) (lf 286725)) (node (lf 7046832169) (lf 8486367063997741006900) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301387) (lf 1103489672254357546) (lf 121510062301387) (lf 121510062301387)) (lf 1085498367919390896)) (node (node (lf 94568470126724) (lf 131951865233436) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071961176731369638) (lf 126456051843126) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9002984002601856041108) (lf 7674611221371986198536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178761)) (node (node (lf 117659959222418) (lf 7896071247040891846696) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107989974220062870) (lf 8634085138372831739968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 7969741119849947774998) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 2886000675) (lf 102266124582956) (lf 2886000675) (lf 2886000675)) (node (lf 106115624206496) (lf 9150666042126304673878) (lf 106115624206496) (lf 106115624206496)) (node (lf 66527500738601) (lf 7969930296323065118788) (lf 66527500738601) (lf 66527500738601)) (lf 3391859))) (node (node (node (lf 106663500726404) (lf 98966515908636) (lf 106663500726404) (lf 106663500726404)) (node (lf 1044931881915957384) (lf 918833286741590068) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854109071898083468) (lf 1103512763877933126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1728691)) (node (node (lf 3288604689) (lf 1008892085149630492) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 8265006138411358617658) (lf 16174686377) (lf 16174686377)) (node (lf 8191327264458147414166) (lf 8560226073697495678984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162391)) (node (node (lf 118757994430600) (lf 8265060171711282511912) (lf 118757994430600) (lf 118757994430600)) (node (lf 1405189058732671016) (lf 123159530176596) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1013430876934635680) (lf 7969849211738563002400) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490125)) (node (node (lf 55528894275589) (lf 9150449846254446313516) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 1103475376321282056) (lf 15235342531) (lf 15235342531)) (lf 1925227) (lf 3441023))) (node (node (node (lf 10000375941) (lf 819740900799725596) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1008905279289163828) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 6124994647185017716744) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16712130791)) (node (node (lf 14161240211) (lf 6862999535715749363752) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 954865382295502906) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 7453151215494289850380) (lf 16711885013) (lf 16711885013)) (lf 3195173)) (node (node (lf 1946329101) (lf 1053934678895788072) (lf 1946329101) (lf 1946329101)) (node (lf 483373) (lf 136354475212896) (lf 483373) (lf 483373)) (node (lf 1892455) (lf 8560262117887677497380) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 56628540153895) (lf 1116987273641754668) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687883331) (lf 1103509461450686476) (lf 56630687883331) (lf 56630687883331)) (lf 15906480301) (lf 12080021515))) (node (node (node (lf 1188972292932182022) (lf 7527136358968959959068) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 130303739076749) (lf 837769592960401462) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 7231862342004387381256) (lf 14430134467) (lf 14430134467)) (lf 2007261)) (node (node (lf 14295408773) (lf 7896026211044618059816) (lf 14295408773) (lf 14295408773)) (node (lf 4228309043) (lf 7896125303430559924288) (lf 4228309043) (lf 4228309043)) (node (lf 1810589) (lf 7969759128750899150860) (lf 1810589) (lf 1810589)) (lf 3260721)) (node (node (lf 6375596059) (lf 8264952087519248678956) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 8855401042256591503444) (lf 106115691405495) (lf 106115691405495)) (node (lf 135805189808295) (lf 7969876238833885413418) (lf 135805189808295) (lf 135805189808295)) (lf 3359083)) (node (node (lf 2751782949) (lf 102266661453876) (lf 2751782949) (lf 2751782949)) (node (lf 12175328513094792527882) (lf 1103512761327796256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131957436268774) (lf 112156897542155)))) (node (node (node (node (lf 286731) (lf 94568469331996) (lf 286731) (lf 286731)) (node (lf 92919941079177) (lf 112162266251316) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 1103509463866605616) (lf 121509793849485) (lf 121509793849485)) (lf 974931)) (node (node (lf 253969) (lf 8855355975473992138780) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 8634031089679745056822) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 7674638242969750470664) (lf 52232775721031) (lf 52232775721031)) (lf 3293449)) (node (node (lf 10805764233) (lf 8633941009990616088616) (lf 10805764233) (lf 10805764233)) (node (lf 8120623157) (lf 1116998268758032448) (lf 8120623157) (lf 8120623157)) (node (lf 53332287299617) (lf 8560262110191096102934) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 15235063971) (lf 837764095402262572) (lf 15235063971) (lf 15235063971)) (node (lf 12953452704) (lf 9150639026026098540640) (lf 12953452704) (lf 12953452704)) (node (lf 13282196226605860044840) (lf 8781560015069509140550) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 8264952078723155656732) (lf 2483101701) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 7896161325630509187124) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (lf 2007221)) (node (node (lf 1543675923) (lf 1080949679992897564) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 9150449853951027707962) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 8781650052977196253192) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 10537361555) (lf 954855486690852904) (lf 10537361555) (lf 10537361555)) (node (lf 4228341803) (lf 131955623329876) (lf 4228341803) (lf 4228341803)) (node (lf 6913024067) (lf 8781623044573571514400) (lf 6913024067) (lf 6913024067)) (lf 3293521)) (node (node (lf 99517413499043) (lf 123156845821996) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 1103492968507588616) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545428901930) (lf 774704900767711239))) (node (node (node (lf 13221666949) (lf 7084387479601361141788) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9150593965840568942644) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430988) (lf 5903651732698609958920) (lf 131956429430988) (lf 131956429430988)) (lf 16577781943)) (node (node (lf 46732801187861) (lf 7822230227550390878248) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 8634040099078023069754) (lf 3557187621) (lf 3557187621)) (node (lf 14832787611) (lf 8559955859918876213260) (lf 14832787611) (lf 14832787611)) (lf 3211559)) (node (node (lf 88521223348365) (lf 8855473075661373751336) (lf 88521223348365) (lf 88521223348365)) (node (lf 532509) (lf 16643981412) (lf 532509) (lf 532509)) (node (lf 61029808136231) (lf 7969786164642314584102) (lf 61029808136231) (lf 61029808136231)) (lf 3375461)) (node (node (lf 10847144912192706764806) (lf 9150666019036560490540) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12027736550504854511622) (lf 1103509462121775126) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7584211051) (lf 12214255627))) (node (node (node (lf 221195) (lf 864776897073512476) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 7527136373262611120182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 6272640657369000624136) (lf 1744981) (lf 1744981)) (lf 210014640652382)) (node (node (lf 117110136348821) (lf 8633895973994342301736) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309015) (lf 954868680830386240) (lf 4228309015) (lf 4228309015)) (node (lf 14832804045) (lf 7969876222341210996748) (lf 14832804045) (lf 14832804045)) (lf 3211577)) (node (node (lf 86441664369572614550798358) (lf 8855247897879028072492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105565935583414) (lf 1117009263874310228) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076843046387410583718) (lf 7969876242132420296752) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506539)) (node (node (lf 26940786663433) (lf 8264979113515059462196) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772246211) (lf 1103490771363348516) (lf 15772246211) (lf 15772246211)) (lf 62129856716849) (lf 6715371533333206204444)))) (node (node (node (node (lf 548899) (lf 774704904525938716) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 12080414772) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323533) (lf 1103509464806129726) (lf 130306155323533) (lf 130306155323533)) (lf 2007267)) (node (node (lf 9961593097067841011718) (lf 8486457122796149047324) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11216124826914660876304) (lf 8634085132875273601078) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151174) (lf 7969849198544423469064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 14563942549) (lf 116559507521576) (lf 14563942549) (lf 14563942549)) (node (lf 4362510377) (lf 9150666030031676768320) (lf 4362510377) (lf 4362510377)) (node (lf 123710025179345) (lf 7969786158045244817434) (lf 123710025179345) (lf 123710025179345)) (lf 3162443)) (node (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 1117021358502264932) (lf 5033746499) (lf 5033746499)) (node (lf 136904835915945) (lf 8560262142076933308496) (lf 136904835915945) (lf 136904835915945)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 8855247889082935050268) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 8634031088580233429044) (lf 15772000427) (lf 15772000427)) (node (lf 6375989319) (lf 6493884492663606050824) (lf 6375989319) (lf 6375989319)) (lf 8121147479)) (node (node (lf 5570256915) (lf 6641602578033813061672) (lf 5570256915) (lf 5570256915)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 5903624713299868942348) (lf 66526963769429) (lf 66526963769429)) (lf 3293467)) (node (node (lf 1286173) (lf 963862685945610280) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 126458199326806) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 7674593222366639472676) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 99517413499013) (lf 131952938975276) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289283) (lf 1103463281961631756) (lf 117111747289283) (lf 117111747289283)) (lf 1071986469458493610) (lf 918820090991050763))) (node (node (node (lf 188423) (lf 7896044218846057807900) (lf 188423) (lf 188423)) (node (lf 3288702989) (lf 1116991671688265780) (lf 3288702989) (lf 3288702989)) (node (lf 1728595) (lf 6493947543058389352456) (lf 1728595) (lf 1728595)) (lf 1693419988264484952)) (node (node (lf 10182981059645553156100) (lf 8486313014205142695976) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3557072917) (lf 116561118134336) (lf 3557072917) (lf 3557072917)) (node (lf 14161633435) (lf 6051252709085342334988) (lf 14161633435) (lf 14161633435)) (lf 3326247)) (node (node (lf 990878240020267148) (lf 9150666016837537234984) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 131957099724906) (lf 1564735) (lf 1564735)) (node (lf 128108608643271) (lf 8560145025396877279270) (lf 128108608643271) (lf 128108608643271)) (lf 3506533)) (node (node (lf 12282306727) (lf 7527091336166825705524) (lf 12282306727) (lf 12282306727)) (node (lf 15436669122) (lf 1103512760925143066) (lf 15436669122) (lf 15436669122)) (lf 7449960551) (lf 1008911876090232843))) (node (node (node (lf 42334217805837) (lf 9150449837458353291292) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564849) (lf 864791190724673590) (lf 1564849) (lf 1564849)) (node (lf 1531272257522515988) (lf 7305658325498614562824) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162371)) (node (node (lf 10256777031044682629126) (lf 102265856147496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 9150539929242110165056) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338135) (lf 8560262104693537964044) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 10625756967207516225552) (lf 100067101294636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592289) (lf 9150666041026793046100) (lf 4362592289) (lf 4362592289)) (node (lf 62129454243941) (lf 8560262124484747264048) (lf 62129454243941) (lf 62129454243941)) (lf 3342703)) (node (node (lf 57727112241161) (lf 8855274923874838855732) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 1103512761596231716) (lf 44535388921869) (lf 44535388921869)) (lf 1657386792259289136) (lf 7527028272577902870556)))) (node (node (node (node (lf 1597573) (lf 9150359765465805717532) (lf 1597573) (lf 1597573)) (node (lf 128104984289417) (lf 136351522422836) (lf 128104984289417) (lf 128104984289417)) (node (lf 8117504253868195217548) (lf 1103509465208782916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023635)) (node (node (lf 5435957261) (lf 963856088875843612) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 105565599039546) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 8781532959386884407304) (lf 118211661586583) (lf 118211661586583)) (lf 3293455)) (node (node (lf 972865490509791368) (lf 126455112319016) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1405158271735988264) (lf 128656551526476) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1013431976714764496) (lf 6125057710773940551712) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342667)) (node (node (lf 29140078370853) (lf 8265006130714777223212) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 9150666053121420951658) (lf 14161584323) (lf 14161584323)) (lf 131957033582760) (lf 3416479))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 963869283015376948) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192783) (lf 7674512142180183867400) (lf 62128917192783) (lf 62128917192783)) (lf 974903)) (node (node (lf 10403111059) (lf 94569274638376) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 131953878499386) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 6493920523659648335884) (lf 136904298930391) (lf 136904298930391)) (lf 3244321)) (node (node (lf 1946378253) (lf 1008898682219397160) (lf 1946378253) (lf 1946378253)) (node (lf 102816283967642) (lf 15033204832) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603338648727339076) (lf 8560081973902582349860) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424599)) (node (node (lf 810740302977712260) (lf 8634040091381441675308) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 112163408068740) (lf 1103489670241091596) (lf 112163408068740) (lf 112163408068740)) (lf 15906726093) (lf 864783491727163403))) (node (node (node (lf 9740061023700435124228) (lf 8633913981795782049820) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 9150666023434607001652) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 8781343808202534502408) (lf 1745107) (lf 1745107)) (lf 136905708437720)) (node (node (lf 10537312389) (lf 6863008542915004121128) (lf 10537312389) (lf 10537312389)) (node (lf 134152566751380) (lf 126456722931776) (lf 134152566751380) (lf 134152566751380)) (node (lf 122059885199514) (lf 7231862344203410636812) (lf 122059885199514) (lf 122059885199514)) (lf 3309867)) (node (node (lf 4228128799) (lf 98967589650476) (lf 4228128799) (lf 4228128799)) (node (lf 4362592311) (lf 8634112166567665778764) (lf 4362592311) (lf 4362592311)) (node (lf 128108608413863) (lf 8781623047872106397734) (lf 128108608413863) (lf 128108608413863)) (lf 3178857)) (node (node (lf 15503646887) (lf 8633895980591412068404) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1103489671583268896) (lf 1663051) (lf 1663051)) (lf 132507192090855) (lf 819207))) (node (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (node (lf 1958059) (lf 116560447045686) (lf 1958059) (lf 1958059)) (node (lf 119311307530389) (lf 8191102041038283653128) (lf 119311307530389) (lf 119311307530389)) (lf 3318163)) (node (node (lf 12282159251) (lf 837761896379007016) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 8634040102376557953088) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054863) (lf 7674755343157132083220) (lf 6376054863) (lf 6376054863)) (lf 3350935)) (node (node (lf 15101075617) (lf 8633895976193365557292) (lf 15101075617) (lf 15101075617)) (node (lf 532529) (lf 1117010363385938006) (lf 532529) (lf 532529)) (node (lf 62129454243881) (lf 7969885257028256448574) (lf 62129454243881) (lf 62129454243881)) (lf 3457393)) (node (node (lf 2751766537) (lf 7822284277342989189172) (lf 2751766537) (lf 2751766537)) (node (lf 1495239061920104460) (lf 1103490771497566246) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507057856689) (lf 8486258964412544385052))))) (node (node (node (node (node (lf 548869) (lf 6715389547731715719196) (lf 548869) (lf 548869)) (node (lf 57727649128457) (lf 8633941016587685855284) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 1103509463463952426) (lf 130306155323595) (lf 130306155323595)) (lf 1085498367650955440)) (node (node (lf 112160656171140) (lf 136349911810076) (lf 112160656171140) (lf 112160656171140)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 7231916385199915925512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211529)) (node (node (lf 10805764245) (lf 8265006128515753967656) (lf 10805764245) (lf 10805764245)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 7969786155846221561878) (lf 53332690018385) (lf 53332690018385)) (lf 3293509)) (node (node (lf 11208532131) (lf 7822257251347178405932) (lf 11208532131) (lf 11208532131)) (node (lf 12953567408) (lf 1080987063388242016) (lf 12953567408) (lf 12953567408)) (node (lf 66528037642281) (lf 8560226106682844512324) (lf 66528037642281) (lf 66528037642281)) (lf 3424627))) (node (node (node (lf 1089541) (lf 7527082315773431414812) (lf 1089541) (lf 1089541)) (node (lf 1044931881915941000) (lf 8486421107193269551156) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465227) (lf 1103509465611436106) (lf 5436465227) (lf 5436465227)) (lf 1108019663920054450)) (node (node (lf 5436088337) (lf 8486511165991677591580) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 864793389747929146) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002144061571222) (lf 8781587002582412951560) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211543)) (node (node (lf 1269787) (lf 8633995053186144632872) (lf 1269787) (lf 1269787)) (node (lf 1405189058732654632) (lf 14227898452) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6913040483) (lf 8560172043696106668064) (lf 6913040483) (lf 6913040483)) (lf 3178833)) (node (node (lf 88253503491431971867082756) (lf 112161729380396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 1103478674856214536) (lf 14161633475) (lf 14161633475)) (lf 61030076604459) (lf 3473791))) (node (node (node (lf 11074117765) (lf 8486322014807327686684) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 8486511179185817124916) (lf 3288703019) (lf 3288703019)) (node (lf 12396716465226540220432) (lf 6272568599774962565128) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 7084360464600666636328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8855392020763685584954) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 7674512144379207122956) (lf 16711950553) (lf 16711950553)) (lf 3227941)) (node (node (lf 88521223397525) (lf 1080956277062664232) (lf 88521223397525) (lf 88521223397525)) (node (lf 483357) (lf 15435874404) (lf 483357) (lf 483357)) (node (lf 61029942616135) (lf 8781695104366632828964) (lf 61029942616135) (lf 61029942616135)) (lf 3440993)) (node (node (lf 10846928731713944436742) (lf 8634112148975479734316) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12027664488512300269574) (lf 1103512759985618956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1080994218401956012) (lf 918833285130780679))) (node (node (node (lf 11342520453) (lf 7822284264148849655836) (lf 11342520453) (lf 11342520453)) (node (lf 792728653582860428) (lf 8855274924974350483510) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 7969732104954111623176) (lf 14430134419) (lf 14430134419)) (lf 1941725)) (node (node (lf 14295670933) (lf 8264961092519480180776) (lf 14295670933) (lf 14295670933)) (node (lf 3691405351) (lf 8486421113790339317824) (lf 3691405351) (lf 3691405351)) (node (lf 15101305045) (lf 7674638245168773726220) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 4228112407) (lf 810742497637990444) (lf 4228112407) (lf 4228112407)) (node (lf 12953575611) (lf 9150548947436481200212) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394310) (lf 8560262121186212380714) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391851)) (node (node (lf 22542605918217) (lf 7527109350565335220276) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980291) (lf 1103473179177041956) (lf 13758980291) (lf 13758980291)) (lf 1974385) (lf 131948912345099)))) (node (node (node (node (lf 548875) (lf 7527046286976412385308) (lf 548875) (lf 548875)) (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 1103512762401538096) (lf 130306155323589) (lf 130306155323589)) (lf 811091)) (node (node (lf 647185) (lf 7896161312436369653788) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 9150539923744552026166) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775720983) (lf 7969786148149640167432) (lf 52232775720983) (lf 52232775720983)) (lf 3326217)) (node (node (lf 14563942551) (lf 8855301938875533361192) (lf 14563942551) (lf 14563942551)) (node (lf 4362526761) (lf 8634112159970596012096) (lf 4362526761) (lf 4362526761)) (node (lf 1585320401457315920) (lf 8781695096670051434518) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260743)) (node (node (lf 12013854883) (lf 8486340038001930223660) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 9150666047623862812768) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 8560262136579375169606) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 810733701544968220) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 8265096207105371308084) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302214727) (lf 5534653800828964536328) (lf 5302214727) (lf 5302214727)) (lf 2023543)) (node (node (lf 1812111379) (lf 1116978477548732444) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607913) (lf 112162668904506) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348821) (lf 8781695088973470040072) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 12550643867) (lf 8634031081983163662376) (lf 12550643867) (lf 12550643867)) (node (lf 34638576050203) (lf 136353669906516) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 8781695102167609573408) (lf 6913024035) (lf 6913024035)) (lf 3342673)) (node (node (lf 99517413531813) (lf 11543543852) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042021381) (lf 1103500665089097736) (lf 55531042021381) (lf 55531042021381)) (lf 1630361895557480490) (lf 774704900767711243))) (node (node (node (lf 13221798021) (lf 102265050841116) (lf 13221798021) (lf 13221798021)) (node (lf 3020251149) (lf 1035926877187637300) (lf 3020251149) (lf 3020251149)) (node (lf 15034097868) (lf 6051225685288554807304) (lf 15034097868) (lf 15034097868)) (lf 16577650871)) (node (node (lf 46732801122309) (lf 7896017203845363302440) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187605) (lf 8855401027962940342330) (lf 3557187605) (lf 3557187605)) (node (lf 14832722075) (lf 8781316788803793485836) (lf 14832722075) (lf 14832722075)) (lf 3227943)) (node (node (lf 121506572181645) (lf 9150620980841263448104) (lf 121506572181645) (lf 121506572181645)) (node (lf 434221) (lf 128658296356966) (lf 434221) (lf 434221)) (node (lf 108203214782563847118798918) (lf 8560081975002093977638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391845)) (node (node (lf 10847144912192639614982) (lf 6863008549512073887796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 1103469879971020826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929871) (lf 12885426183))) (node (node (node (lf 352267) (lf 8486367050803601473564) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 7822284278442500816950) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369429) (lf 6494001586253917896712) (lf 48933972369429) (lf 48933972369429)) (lf 210014640652350)) (node (node (lf 7822230220957683957892) (lf 8855256902879259574312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691307031) (lf 8486457142587358347328) (lf 3691307031) (lf 3691307031)) (node (lf 14832803997) (lf 8560172032700990390284) (lf 14832803997) (lf 14832803997)) (lf 3227961)) (node (node (lf 1318945) (lf 9150395803058917769260) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 8634112170965712289876) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 7969930285327948841008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162479)) (node (node (lf 57727649128487) (lf 837768493448773684) (lf 57727649128487) (lf 57727649128487)) (node (lf 128656552321218) (lf 1103492970386636836) (lf 128656552321218) (lf 128656552321218)) (lf 62129454063665) (lf 6862945485923151052828)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486276978811053899804) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 126455917625396) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 1103490773510832196) (lf 121509793800333) (lf 121509793800333)) (lf 2007251)) (node (node (lf 1140957193) (lf 8634031075386093895708) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 9150593966940080570422) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215151126) (lf 8560145008904202862600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 14563844233) (lf 117659019165736) (lf 14563844233) (lf 14563844233)) (node (lf 8120705077) (lf 123158993305676) (lf 8120705077) (lf 8120705077)) (node (lf 123710025179297) (lf 7969849208440028119066) (lf 123710025179297) (lf 123710025179297)) (lf 3195211)) (node (node (lf 8338730055520019054755) (lf 105564659515436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644359235) (lf 1117024657037197412) (lf 6644359235) (lf 6644359235)) (node (lf 136905372803241) (lf 8781623070961850581072) (lf 136905372803241) (lf 136905372803241)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 9150395794262824747036) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 8855392017465150701620) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 8781280757807751200776) (lf 7449731143) (lf 7449731143)) (lf 8121147447)) (node (node (lf 10134659219) (lf 6715389554328785485864) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 12483067962) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297302) (lf 6051198665889813790732) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3522847)) (node (node (lf 18143888236565) (lf 8486466136592473571368) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 128657222615126) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772442819) (lf 8560036937906308562980) (lf 15772442819) (lf 15772442819)) (lf 3473749)) (node (node (lf 6641602578041397330052) (lf 136350985551916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 1103466580496564236) (lf 117111747289221) (lf 117111747289221)) (lf 1062978719843958954) (lf 954848888546885639))) (node (node (node (lf 319495) (lf 8264979100320919928860) (lf 319495) (lf 319495)) (node (lf 3020201997) (lf 8855473082258443518004) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 7305604282303086018568) (lf 5839167571) (lf 5839167571)) (lf 136905775456473)) (node (node (lf 10537312403) (lf 8633886966795087544360) (lf 10537312403) (lf 10537312403)) (node (lf 3557072917) (lf 117660629778496) (lf 3557072917) (lf 3557072917)) (node (lf 122060556353738) (lf 6125039685380314759180) (lf 122060556353738) (lf 122060556353738)) (lf 3162411)) (node (node (lf 990879889489035404) (lf 6715425585324827770924) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356244535) (lf 136355146301546) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608643239) (lf 7969876236634862157862) (lf 128108608643239) (lf 128108608643239)) (lf 3359079)) (node (node (lf 15503532199) (lf 7822239241346715402292) (lf 15503532199) (lf 15503532199)) (node (lf 126458200121538) (lf 1103472079396962336) (lf 126458200121538) (lf 126458200121538)) (lf 61030076833871) (lf 13690830855))) (node (node (node (lf 80999653353768227677749252) (lf 112160655638556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1958065) (lf 8855301946572114755638) (lf 1958065) (lf 1958065)) (node (lf 12544182333624451366932) (lf 7453232278088559411208) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3187075)) (node (node (lf 10256777044238822162438) (lf 7822257249148155150376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 8265105220901695832128) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001951) (lf 8191048004439824875540) (lf 53332690001951) (lf 53332690001951)) (lf 3244351)) (node (node (lf 12953329821) (lf 7896026213243641315372) (lf 12953329821) (lf 12953329821)) (node (lf 4362592305) (lf 1008923970986836054) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755045) (lf 8781623053369664536624) (lf 66527500755045) (lf 66527500755045)) (lf 3375473)) (node (node (lf 3288670245) (lf 9150422829054728552500) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 1103478676869480486) (lf 42336231399437) (lf 42336231399437)) (lf 132507192074449) (lf 7822176177757792567324)))) (node (node (node (node (lf 1335443) (lf 6715425576528734748700) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 7822338320538517733428) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707800064226900869260) (lf 1103512763743715396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023603)) (node (node (lf 2214731785) (lf 8486466129995403804700) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 7527136375461634375738) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 8781541966586139164680) (lf 122609976533143) (lf 122609976533143)) (lf 3326223)) (node (node (lf 118757994446996) (lf 128654135607336) (lf 118757994446996) (lf 118757994446996)) (node (lf 11511308769138041061416) (lf 131955086458956) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1013431976714764448) (lf 7969741125347505913888) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375437)) (node (node (lf 55528357437477) (lf 864785693166534700) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235326147) (lf 1103458883646619656) (lf 15235326147) (lf 15235326147)) (lf 136355080093864) (lf 3359103))) (node (node (node (lf 10000343173) (lf 7822239228152575868956) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 8486466143189543338036) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192781) (lf 5682272789415183171592) (lf 62128917192781) (lf 62128917192781)) (lf 7986798679)) (node (node (lf 12013723795) (lf 774711501595705384) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 7010429357724455305228) (lf 15101272279) (lf 15101272279)) (lf 3277089)) (node (node (lf 18143888187405) (lf 8634085125178692206632) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1603338648727339044) (lf 8781442902787499622436) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490135)) (node (node (lf 810742502000967812) (lf 1008900881242652716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 116561454579844) (lf 1103490769752735756) (lf 116561454579844) (lf 116561454579844)) (lf 15906726061) (lf 1080956277062172683))) (node (node (node (lf 1188959098322862084) (lf 8855274910680699322396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 7084387493895012302902) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 6125039683181291503624) (lf 14295916739) (lf 14295916739)) (lf 1121531563521933528)) (node (node (lf 12147990677) (lf 7084369471799921393704) (lf 12147990677) (lf 12147990677)) (node (lf 1098977826827436180) (lf 128655746220096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843421) (lf 7674584201973245181964) (lf 1843421) (lf 1843421)) (lf 3178801)) (node (node (lf 6375612447) (lf 7527082324569524437036) (lf 6375612447) (lf 6375612447)) (node (lf 4362592287) (lf 8265105231896812109908) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526567) (lf 8781695105466144456742) (lf 131407143526567) (lf 131407143526567)) (lf 3228009)) (node (node (lf 1035927981128999074) (lf 8855256909476329340980) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12175202411205714526218) (lf 1103490771094913056) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194347) (lf 819211))) (node (node (node (lf 112710479093893) (lf 10469802012) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564839) (lf 117659958689846) (lf 1564839) (lf 1564839)) (node (lf 119311307415701) (lf 8560036922513145774088) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 14429642899) (lf 8855274917277769089064) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220161190) (lf 8855401031261475225664) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376054815) (lf 8560226080294565445652) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 123158188531868) (lf 8855256905078282829868) (lf 123158188531868) (lf 123158188531868)) (node (lf 532513) (lf 8634112172065223917654) (lf 532513) (lf 532513)) (node (lf 66527500754985) (lf 7969903271426765963326) (lf 66527500754985) (lf 66527500754985)) (lf 3482023)) (node (node (lf 7046766629) (lf 7896071253637961613364) (lf 7046766629) (lf 7046766629)) (node (lf 1495237412451287052) (lf 1103492970520854566) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132506789224625) (lf 8633832917002489233436))))))
set_option maxRecDepth 524288 in
private def p27499 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3c347598f261d6239ec7930e791d463c987508e431e74390475f8f161d7a377c78b0ddd1b1e3c586c68d471e2c351474b8f3239c233ac7990ce91c563cc876e8dff1e6438a416d8dfe05b23a4c74b0e911ce63a587388e4b1d2c39247658efe1daa3adc77f0eb51d4e3bf87528cf31e8433c47638f421d923abc7a10ead1bf637e87748ec31bf43b1472f8dfa1cba3a1c7430ee51d063a187608d931d0c36447038ee21d02378c7710de11afe3b886be802f1e6c00b46c58f361c0a35bc79b0d8918463c486108cf31e0c308416d8d6e05b200bc679002d19d633a80169ca3027c0298e509d5b0cbc0b183629bfb015c6fe4e21816201547104dbd8c5236f216fc62d05bd120e3158482891318ac24444858c561212240c62b0901121e315848685bb18b416e42e18c5a0b8232dc6290cb5197e314865e8cb3191432c4dc38c5a370a755c3a107a51b5e36b822c9ca3394402e4ea98a6e0092753c5bd0cd13a9620a851a9d4717141344ea1814a0dec1494e3385d61b3a36cce330db1398e0b1805705e6398a74fc02107a939be0f68e6e9cd7140c23184da8df71d0c37d46cf80ae058c73586cf1bf9322e0f58c8a9d3b058474dc2ef0da51b3e367878b0ded322e0f88c8a8e3b1bf438e4e9986b625c274bc01900d103ce05680f29d2b006c0344db7808236da063c0fd018d3a4e0c381ba9d23141434dc5e708a5025634d80949d1f0c4c5564e8d83c201a2745c21d00d13a262f684469d0f1c243424e73872a39ca715ce2b01291c5e38586978f361c5a030c053012a1a5c3cc868500c200140e04e2d812a38b407a4951929a17544a84e8582fa0e2a741c54507a93a0617986d29cff0bcc727437386e60a6273ec02900f538a621380531c5139ee02983c89cf307b46fb4e77805e37da73ac0950d2e1e6439384468d3f1a7c04a4e738b4e0f926d9c50b1b6539c634b809480cb014c03241c1838207223c2c79d0f0a1842737c0a10da539b61ad88dc9cd70cbc1b1405f80a6017a734c053005e017a733c37b0531384628584488da7014c71d87430da6071c00880051c2138ee029868d0d5a38ea715ce2b03991be63b886f88dbb1d0c36e47058f161c12389c6fd0e2536ce04a84491b661a5a728ce5102e5399634486949cc702c4079422b865e08aa730c06f0455397e1a1834915511bd63ce86f49cbb00fc0344e458aba0f6212fc25f1c89396e0be85249b8f05bc1c446838d061ce234ec69d01291cfe39f874b0f511cce3ce87328daf1b5c6e382929cb318ec27a86709bd705dc0ab479f8f421e7c6f546a18d421e6c3434e578f321b5a72ac1850a9a073a729c78b0d9d394635e86898f161a22727c055012a38b407d4e4d8dbe0a62725c6d91c660a52349c79b0d2539266fc82949c8f2da43a64e0d8a7e1844706874c9c8b011c0424e438f361b62715ce2b0d9d38f60bd838c9c4f015c71e46cb8136094c14a467f807a021233ec713012a19fc34f46778d961b4c33b867d0d0a1c4471346998d320252713ce2700c139061c8809507921a64386c78b0e1938fe36987430e2138f60c281c89c530e541e446a980aa38a233dc0550142080c04a86970d3219dc33d86850d5238ee02e800301e536d60208db4852f0a5c04a4e39808201a271bc077052638d63498e338f361b82718ce2d012938a671480949c5f1e2c3544e2d8d5238ae3c586989c531a6c6e280f2852f1a7414b86e78cfa1b9a713c007079138960a6877c8d4b1e643524df780ba02546fb86848d671dc43594e2382ee0e32710c16101e5387e10680689c3b0e041494e1b8f321b2a357c79b0d5d386613d826a8e131e643844e15814a385270bc05703d60e040e381730d961e6435c4e1582e602546fb86b89c2700f403446ab8d561dc43684e1181e6017435287990d091aee0b980d10d76383e3cd86a09c1b1e843c14e0b814a37ea704c05501e5381e33e86d29c0b09fc1814e038b5238063d187678f3a1d9a6ffc2750719070636980950cfa1a720dcc1b9003607026fec185038d37ee1498df9812a1b7c6fbc7990d2d1df602280848d031a043be4df58c6219bc5bccb790ca937ce02180689be305f41c6418f831e06443134def898a1972341c6830f2d37b608083029bd718c43384de981be379e31682b905b93796324865c9bbb377428846598c5219626f1c63d0ce1378606f8ddf8c520aec16e4ddd8e661e743a24ddb8c56116c25d84ef01c2120a6ecc62b0576039c16e4dd78c8e130432ec6290cb91e1e3c386108e6b1e4c39a4dd58c521644322865a8cb3164432c473b8f421cea6e9c5bd09c60fac20d4dd18cda17c46e7c79f0f421dda6e6c50f0f231e443c987469b970ce413d833c85b718b416d4dc9852a1b2c6e3c7990dbd37163b886aa8ab715542ad86269b870aec16d4dc18316063431344a58c960f542524dbf8c0209dc3044dbd8c8a197a6ddc5c50cd1198631486609b73168c2ce86450cb936de10b80689b6b086c0344db38f321c9a6d8c0d9035a0092255c4ab0c3a129228dc51b0cd136be1cc83d49b5b171430b8dab89e219a26d4c78f0e9f1e743a74da789d219a25bcc78d16d31e843cf4b6596ca2da42588b7896cb12cc25a8b6493470d341a989a290e721cc1a5881a9b4b117c23080249b472b5c2598ad89b4329fc6cfc4b315013676188831b11dd) (q (ReplayFast.packedGroup 6 0x23e63178647114e039c30f82db06560d4c1a382e50aa614140cc80c90c9219140d781ad03be23e41c683871dce04541aa86610ae61e1c28188430c8e18bc30e8acb14c61d345b4866f0baa2b341f684dc91f3032414382ad11fa210c47c8acb0af2262c53148fd81920d541c48107022a19842b9898b14c6299456584af14ce071447e4a6785da3412531c5270a7d262e3aa874f0e721de447b8acf11f717442f948f788ae12bc23a455383322b044c381af09ea23dc56285790a4e14fc3a68b691cb219b41aa85d1070e0ab456342e586560d1c1a9861f05b6066407388a70c5e262c0d782e511ee2b1456185790a4e05f429f8389071a1d341aa82ad16d2154c56342e58c5e1924453861f05b60664195834706a6262c0d788fb0c8e0b944488ac891f7298c46e8a6502fa15e42938389071a14fc1aa82ad0e9a299c5b485538ba219ba172c457035e066406485531ece05f447d8ad10af20b94706498b931622460be8f668aa7115c0cc81af1ece05f447d8ad1038a15e4293853f0e9a1d545b487570e7219c42a9848d08e90cae1958f66911f149c2e8853f0aa221163ab874c9087115c7c0432b81ce187c7bc88a70192191c0b7817d1dce045433085730656215442988571027115c25784f51bba11d2195c61f05b606640738f790c92191c195888f107e22441b08e5911261e8c293874f0a7d0cae1a2861f05b606647bc86490c8e18bc30e832b1082204c3c38361113a149c29f874d16d219c433784f30baa13741f688a08657115c0cc8f7d10863e24422832b1c193df622b819906c20adc7c488a51c1b149c70648a78c92191c322861f1efa0d041a38f831ef2039c423886f113e22541b08f6702de05f44538f89895e13d472c8f878a223e163a487a89f070d0c1a38341140a3dec4184f81895e396423a87350f493dfe26384eb0a3d3df63228ab89ef705dc7b34f7981be0b72791c4ef1e453dde30f8f7581ce0b727b9c61f05b93dc605c81329edf17343374f6d88ba12027b5c5bb0cd13da61d083d49ecf0e347b2c27507113d8e29e8f618ea21da27afc19905b50f0602683bc87730ee400e83c088170124205839b07753d76323865c9eb7138422e84829eb306641704f578e661d3c29e860f08e53d5622b873308e53d4e22e84869ea30aec16f4f4f85760b727a6c64f06013d2e15786029e931cd42394f4788b6120a7a2c2b905bd3d0e327810106013d0631686689e7f08e419e45ad8b9a16b279ec17b07113cee27183eb09ad3ce62728f329e6f1d8c38f4f358c9e040425d84a69e6704bc26c4f31855e0e32797c1af1da903ae07584869e5b12d423a847301920eac0ab842502de10ec2894f2b88ba135a794c6130cd13c9e30b86689e4b03b416f4f2381c2120a790c2ad07193c7e11c85b29e3b08e419b4f1b84723c6615d83369e2f0ab4302406b80e201ac1fe4f1580e201bc7884f1381da0b826e3c2a9070d0ff621f83fc8e8b1d146e385109e2314a42d74f0f80ae1c443868e070d323c3600681c89e1701c4219874a9e13138c26d46118aa21d6c3084f078092021a673c0a3012e02846734f0587923c0e743805c9e030dec1b14eff805e0284103805c9dfb14c42d84efb89d6055a77cc02f07923a1c02f4ef7807a021a77ac0bd02653bce2e284229de317a42a385da9ddf0bb47044eed81860aec0994eeb80863a2a774c46309be140426b4ee78172051c0994ee5837206ec15e82dc9dc7027401a83f900f5392e12281831c953b86342805c9d5314e47544edf89de19a276ec3a50746189a731c2f31cc61aac0e34edb85e602b46fe86ab1c113b660f88dfc9daf116c2404ed585720b6a769c1f100c93b4670d8eca9d9f00a41fc805f1cca01e2766c5bd0b6d3b2e1758dfc9d93025c014805e9d8f14640bf4ec589da19a2761c391078d1b1e01886c69d8302dc0824ebf80560172363c24d0d8d39461ce83be8d4700a409c8e508d2b072400a83c881a30e641e9407780ee034435186949d7b1aac0e64ebb893e0f6275cc3991d65395672a8dfc9d6f1bc43684e2185de388275ac5e70b393ace24f83d29d6317ec334414f829e104c0434eaf80460ef2752c6290cd137262a485eb1b92072273ec49301f539ee1cc83da9ce7122c2a283da9b8337040df479d8f3a1b6a738c3910791395636886f10639392e725822c9c6f007c05f82dd037d38ae1778dfd0d56388270bc6a51c4138461cc83be9b6316fc13546d780de09140c186d69347021c752817e873b0e7c1ce862684cb099433448738d120172363c18305aa08b40d386c70db51e863a4850e8f3b394c6fe43059c0e1a3403242fd85fa187c182479b9c7e0f223ccc65306491e4e0528e168f1701ac71b41c180ae07023c4c0571c5519de02c8676894b1294253478781c636c2115c06f04551e0e2158e108eff01c4739477580b23952079c15b01e51dce2148e7a8ee301ac73e405d80a60172031c05300c5071e02b81c680f701ac03d422d80de08b2094c06d02510f2e02c83ca879301641e4407780d601da1f0c07107c10f1e02c83c6879f01641e743cd80b20f320e5c0570395073e02b81ce8393015c0e441cd80ae073207dc05501f503d602a80f481ef015407b40f980aa03e21efc07107bd0f8e03883e280f301ac03c422f80de08ba1f2c07107c91dbe4d188728ed7) (ReplayFast.packedGroup 6 0x20ba829c7e90ff6068c3f5505189d64092827c02b209b028402e504ba0962bac2588b08a09712bc2598af4a09308e413450478092021233ec06d00b212340b2867d1d8541162a681c8a08713c40ab504189da121a81fc149010d408e0c09022a07b398436e8f9a8777100c7ad83baa077138c2105037827e40da81cc06f030a005a81bc09900f140d6129807aa06706040e350318ba2153a817c5d106ba3e32341c6830ca940b62a68ff6a05733d409c8d1aa05306140e041958c9e065235bc6b70dc1409e00983cea04b170c334502383c607027fcc12f1ff14086387870d1b8a1a6400580f4a03f122c281501d8c5a36aa2b7c6970d9915ae2b7861b0ad5406e2768f46a03332d40ad8cb0a02f18c4336501587d616c27cbc5c50106109238bc3951f2e1c5c1ef5013872a0f7a7c9c1611f2540462e085bb07dd403e00a80051e0940361aa8842a017149c29e500989c63d02803c6470cb511ce22b84729df30e4477c5005839e1aac07d50038ce21e863d087a8a003192432d4fff89ca04bc0a84ffd8332298a780c15d1e0119de33b81c89ff7188431281969ff30b0419c4ff7830207227fac8730e55121600e80231b4a12127f9c377040a0a62058c161016203ea7f8c14901093fbe0b380fa9f5f3ebc2ed4fed8c5a36ea7f5c6330ca93fa632786269fcf117c1de4fe58a5214f27f1c6310ca93f86333815302a201140444fdf87d6108a7eec7250ea93f6e2e68f638a523d8c2d44fd98b9614ac2d44fd78b8a020c1354fd5870e0a1c2f94fd38baa15427e8c7510ef53f3e1d584849f9b0b847e5c113071935462d38d509f931cec24b4fc7833e150a351c1590d453f16322865a9f87131c32e44bd897a3d727e0c2af1be13efe0be83889f7b2da43374fbb819211e27dcc3ad0a793ede39c84729f6b13c42104fb3855e18227d8c5c90cdd12e627384b91e8d3ebe3a1869c9f5b14a429f4fab805201727d4c19f14c53e9e6db838c9f4b345c692813919d5017e014805f1cca1dc27d1c17707113e8634184749f3f1dac3d2420b84163a4a7cec04901110656080845b090236bc2544193832606543134f9b80de1a727ccc42f072a0f3c38b83e48a2f145c2814f9788660e542a683ce9f2b15341e64f93816238b27c8c07108621d2a0f3c1e70302069a7c7c0e305c13e3631c866e9f1717fc2284c919f1632440f88d4e9f1708140f5820318fd3e0e2c08b509f0315ec2bb8b4a8f3f1e7c3c64f7f88c63cca2a0c5290a810fd61fa83f319813df62f98e318d021e52350c5bd0b65034e238805f0d42034a716c0551c59383612481851cc1378e02780249bbb14cc32686268db30a4c36c8e60959f060c122822c959b10dc2a383c8959717b414c4ac9817a0412560c49907b12ae60ad8e3101f127ae2d5898986aa08a419b48f984c60222453c36505820cda40fc4f10106055a2a9c553103e236c2c18a54903f161c2c088d28aa7297446c858514a50b9630f82e505ba154c1a38343103e229c4488f7b1059229e1a28343068e0d0430f82dd0c92191c322862f0c26187450289ff104627444ad8a0109d60d8415b84c702f2147c241866909e627f42df8de308ae281c3d1852b0f09207e172861f05ba154c1a0834706860d1432386450c5e184c4538a0513fe208c4ad84f509ca19a42e185c5141227ec40f8a02914f0d1c1a18f7b1049154e45383510aa63dec42748a785ca187c16e89e48aa719141728ab90c3e0b74323862f0c26154c1a5834d0692256441089eb114e27b427a88f9158523f61bf8f8891f3170c2e289f513ce207c4f748a78c3e0b9416e855306920d34410834b12b2191455c862f0c26131c27581791efe19a429284f30b8610ec4fa88f913dd154e30f82e505ba278c45385531549229e1a7898306a221343238aa30c8a2ae4317861309ea139433485c30b8a2aac54f8aa7103f15d447e45538c3e0b9416e89e3069e260c1a8884d0c8a2ae430984eb0cd2170c2a942e58c8e18bc06488a7103e2b04172898906a20d244268aa3155603842e88aa10e622b24552473191ee13d43988b690cd92b26453881f15820b944c483490aa72aac2e88351109a18bc26384eb02f23dfc29284f30876154c55342e585ca207c56080c90c92191c3098ac913d6273c4f1835d06960d344ac88210b86038433489e909d6210c4f64ac9903e2b043098351069e0d2442689830b862b0e272866895833dec40f898914cb0d44427498b898e19824c4c2e5103e279247ec5d114c9207e17288a70c92191c1a38343068a23f44c480e1098a2014415881f0cc20d842b98891105a39643d1874f09c2262a532c43f1ba1262e309861d0cd212042df83ab106620bc295853c9313229c17288fd06860d1c06486490c8e2624415881f10520d8442188911059262645382e51ef623f61a28343068e0d0406486490c8e18bc309895b13a2208c4ff836101c227f44218a01098e13ac0bc86690a3e14942e184f30876282450188f98ba2154e2ba8dd085cb229c32486470c5e187c7bc80e705b60664172855306820d1c1a28867107621a440582b708ae06bc3f8886d0af238322a9c553109a20e41a58809035e0c3c3f74553869a2a72195c853069a2a82172c61f05b6039c45380c90c8e18bc1958353068e0b942a988f913121d1642184af09ea23dc1aa87330e89))) (q (q (ReplayFast.packedGroup 6 0x3c44272812f02aa1da426c80c90e6a115423c515584e209f4302844f09be3a928a9c18b069a0d44889c35312b5442626c83a707dd425e01083ee95eb442451c909715e944268899108a29f0c5c56a4a9786122a5a0c5c18b225e08cc8a751518632241a5c9c3171725453e15083ef04d60074043514d84d2452e1359149808e021a502c5d51409451e18b8a18a28b06c404351438a7a45066d48fe2a27f15047eecfdd07fd44f618988c6921b0c5c486513b88d604c426c51338e421ccc89950b78b2242da89cc2ab0c1144de2588b36a26b0eb42394aab904e20bc1d68aaaa26711ec0a283fea0970b046ee49ed93f6280c4ff8a07075a3c4422b904b13d92946528858511ad44c61d083eea25f1394793c12f1e4d44b618b8a8ea12f0c245474b93862a25024f0c8db061e2782118c6310c722e4a0c5c23109c6425c09883e7054244b4134826b0316102419b82830c0944b61508025010209aa895c6690c320d9c19b51298c8a15c2893c64b0ae1449630282ab0b3d448e1a38824a24318ac334511f861a0c6447748ed863223b2863c5811435031e06d80c68b5b16b458947918a221e4432a50c1a18e430288ec58116ad446688c89e5068227e2075c4ed076e03aa88dc7690ea23f9288cc34906862a7288bc34906862ab288ac1770715444e18b9111861a29ba85fc317217d443e154826e8957041c255510d88ca0092885c7630eed44264fe831113ad436e86d8a02a1fb43f45004127824e0552796c4f10f1e1e5c39987491e59441e0f28550a20b11e439cc7390ea9440e418834d1409440625a8b40a1ff17442bd8df4a1fb0c444ec50fb86a20d2443a50f98b0217ca87bc837069a282a87ac73505a611d2879c7790be143b631c85d10cd9435e85385f303c6154285bc6450acd2d462e685d516a1295e2e685d514ad3d862598b229cbf119c3134dad86262762555c5291ec214f24f9c04f077d27be18b8b4c8b5b0c5418b895284630f9c27190b7010636b487690d7046204b44f780831cbe27cc11483dd0332062401281b106860d2455588f30b5a2a9a4fac4b508f527be1f384e3010627bc11849f384e209ba118c15509b211ac11849efa1ae36b487683e7025a020c4f9827104de08a41ee8199031200940d889ef0682282446385ad140527be4fa89ef118a16b62d685290b06433a878d00f024527ce503834113e543be2298f96846308c41388025009609ba6d6d0ef1b5927a64f4834306922a824f4c9e9068227f26d6c4e31b5943be1f390ed0106138c09690ef004a09ec138826f03620e1c334862921e20d0c1a488f306322ab2878c9f90682231418d89f69ec33d842d750ef83120a8413750ed89c604bc6d6cdad09b143ae2e6858116f1438e8558a3aa16f42dc87150e98e721e5c7f150e7a0e62d52872c3d30ae1438e2718f279e4e1362870c5cd1be9437e18b8afca1bb1d943d3866ea1b70c444ed50b7a1b608cc2718ef504f209ec33486190c260c1c314834306a242da86dc23321ae42b286cc5d11f19435e13d90d584e20e1a869cb8d062e2c12549c30d15252a565c6830d15292ae602a8ab8a16712cc85950d1906a0d1c4fa50cf9ec214fa866c5811109432e25a8886a19312d45a6490d86322432863c351069221c2858c78f0ca942b685690b0a18b43141a8834910cd4316414834d13f9430e1a68824a18320cc1a68a06a17f0c3453a50bd895e2b5a85dc2ad070d2a361868a8c9e9312d42578b3a93db3d243b4485793da0d441a1885693db27b41a3882c90a70d0c1a88852a17320a41a389e8a16f21841868838a16b0d0c1a88349109942ce2e884f516f142c6411834713c542be4f78347105d42b61a68341104142ae25a8a1ca153274c1888a1c9d3b07c474e4e37816e38da3c5c09b0f15223e2ba888e8cfb10d433e50318c7240c274dc1f11d352b2e0548aca8e6318ec39841958976065270ec0a51c393bc621b8ef09db7059c76d4dc983de3722824c5bf209140d60199034a073015c81c4fdf89c63f7a0f3c02d03cd3e5621b8f949f0715dc7c14eef82ce3bba767c09d1d9d1e0e05387829ccf0294733477f885e1dfa848c4e121210f7e21383dea06f00c481b4f9789e23e5a853c57514c53dfe2728f7e81e701540794771812e1dc20a7c045029d429602783bca147164c1ea4f3387de008c1d38f33048142862a68676a13f022484ec01d07dd426e3339099825e425e26c86250679425621f850ea12705f428f5091825e4182847c2c105fd4236143838ca117187432f50898b2a3f127d4c5791f51421e0c381dea10b0bbc83f50838c4615b2840c6250605403e76081248cef403c33b507f830207940e3507d830a073a83dc04b01dd0cae1958341068e219a83cc341068e21a22a0c3ad0a8141de1a8835312dd41d62738482a0e717442e68b4e8afb15f42bd8587123915f6491857d16a541c650a8b27019a21fa837c64f093e0c0a836cb4d0b0e246a835c3ad122541a62ba858116a53e065a68f81168d419e04981c70d5603e20e5c54b03961b4436a8dc50e2603e404983cca0cb203c40a83ad1021418e0c481baa0c3117426c505f8a6a00925bcc63116f219b21efc39307e60f7a82ec55907a9416e1758788a0b3027c02e5057807614ec1d950558b7a14dc1f485b0a0a7414c82a88050342205282ac19d033e) (ReplayFast.packedGroup 6 0x23e647c838ca33b17345bc519b86720b2616382c9004923c6478831514f142761a4909ca333173480b5197898a19824f5c52b0baa27ac7c647a189ea12cc3d090169bd703846f5519586ca3e8a8c9c5d10af617c2539ca97061a0c5c539519187a615b28c7c4f509662de22a0c365114e193c2a0518d8b2a36f28c5c0c902de05428c4c6251b9542461b2838893db04541c4496b8c3a37ba419cb550b022d220c9c5c11d4904f609e84e12122064c31586690b8627b44b5883293db18ac27086690b8642441a889eca30f0e6c1f7518589662cda8c1c2a5043d064e09e8193230613141e051839d8a04f289fc349227d460632685350c4d2a5e54b8b08919f0c6c467517f92ca0d2c500517d8622274a23dc35108f545ee186831911d145e627780e1090d458e6d486549d8b18ac2e08ec49557188c19b4193827a18ac27090910cd2170c0c98aab227741dc41b4aab832604f4270862b0cd2170c84883510ed30d3c40e4193827a42440c98825032604f4270862b0cd2170c5554193a2f204f41a8862b09c219a42e185c122760f74848847b0ed2064c186883c8ed31da41a788168ed30b443b443c189c211741e047698aee1da4438476da2c61db28bcd179027a45ec8489162878312047ad839b078145ee8bc813d21221db28bcc5c3027a45de2709120a2eb138422e804f0096121a8b9c34f135145c631482c10c92189a8b7c2a7070d45b62e082a70c093c5e2e18f169b9b37347f1516b8b52380480b5169855609ba8b3c8711c02456a8b2cfe51f6f3edc3aa48238346068445d476d8eda20141a58822a2c70d241a8834f101545861d68b1ca2bf0eb4506515d8c32372a4f9c39b13e5456e2ea86390cd925e61868978a2b30eb47ab515786ca44260ec91089e2314a47f1878f0e9e1d9c29f824b1e214556469831313b544fe1a789a4a13b0d3c4ce4f33869625ba3a0c34915c51c961868974849f13a4392413d8e8204f42e185c11e66093c84e85c3102142761a887408ed31da43a88a628e83093c5074257862e4552127c13d0b82170c799824f19ee170c1a8896a849f093c1a7825689ab1d043884257827a170c2e08f33049e170c1a8880c849f04f41ee9157142a13541d682571e22093c125913e84af0eb412b44d58b8228320c9c64d22a6229c26a909d0326412c0125157a2ae04f28a1c4b12285426e27a866c9e67199c799909aa2af170c4ae5155861a25ca899c365225f0abc1c351138582425e32683029e4f191c32f418b89aa189a09ed113212e04f40c584e31e4e138c897834f1d4a2072897cea5106d444e899912f212e04f4271818b1e4e138c1a7880b0cd2184c8898734a2670c5c897d097027a138c7938824a227229c1b28540a16f193c08084a6a1330abc30250978316423e1a88aaaa0cb0abc7eec367070d3ec6153838c9c0719247014aab86a62572392c44b0a39180622586008e471934391454184f2423a267c5d5142d0fee1888a028287255c188895a827b04f47d8818b02860fec408882887f7050c0c583510e49050e09e8fb10316050c1fd89ed031604f47d8814307f62aac1fd9131069e0f744078815103a41941a48ea51016133c4538541067a0cec40387a30c460d5431e866f0b92175485b881695570d3c5554fb3862e21b2555cfb1062e202c45387348a8314a43a787670a823f942d490530ae617247a543fb900a0f7441983fb106e2aac7528573099e0cf479bc61f0cb50fee413882f075a14a41a58823155615cc2c287eb055e3d2c30485c9087616a479b83fa9557209c41783ad0a522aac29e824f1fb93ec6272909892fb0c344be414382860d4450c414386a2050a701c5970cb52dde25884b516ed21c629585d50b51050e09e913103160f740a18fb1099e0cec19e83550c460b04438852906a641dc4ab863d1c0617242ea90b712d13ec60a1818b1d4a41da391c5910cb5050e09e818b07ba050c26f84cf06760d543b688710a5228341d6835312ca18c439184b507f644cc8a1843b0f4615cc7d88600828704f40c583dd0eda19a430c833710e214a41aa8a0d075a0d4c318872307fe0fec0a1843b1f66380e701866e9f671724302838307722f72391c6310e461c7c3a88b690a7a19bc2b985850b923d2c45a487186a6259a3b6c34d222504f60c5813d0eda283c8978811869e20423b6c351031604f4392c35312c104f60c5822907ba21c409e912f19ee44bc84b847b1e221da43b6834f0ea21c9440790650a823f941fd90530ae610ec7d95097904e201441783ad1e22095e3b4876d0ea21c942a0825707fd33de41989ed869e206239ac30d100d11ee1a78814828b09f42b5413d90e2062c84b909d045204d407789ed06a225ac1ee835320ee259c4af8ea51e220eb426f84cf0ed21db44b287350e4a0ffc1fd813d028a33dc283847a93db08a41ee835113d9454e160836506714426326908e93db27b44b5c35312d527b61a9896712be0eb478887690eda1d443928fe507f615cc2c2843b0c120abc45a48718316427c11483dd22aa454c43889ed1626455c50549ed8692456452d4871a2a6062c8aa909f04520f748ad89ed22ae44244385157869e26644cf9157101527b641184e5025e3dfc0a9817913d9456e8a9818b213e08a418b83dd22b220cc884c4e5025e44228acc34b12ce257c4029157875a)) (q (ReplayFast.packedGroup 6 0x24028fac2b91bb947ce2ef85b29cbf0d044ac4d3995aa12c456b4ce58bba16ca670c64b1cbd094e1298d6119d2093469d425399c209141298ce499c333841248d389d330d7474c50cf825a433a7f4c4631fd147c613882770b6547be0c48240a3db0e6c0124ab5956a12d455840f581ea002c3a551eb855a09ba8f4c62505b9479e1228996a3cb112c0444f4d8202478413f8f4ca3c7124c7c951df922a210c48c51c794fa2a0425a8a8a94d319348b98626949b29a452651c586b629828b5c317119139b68b58e6d11bd46de49d83151601467e18c8904a31735ac6a082451ac5462615e82bf004945ce1619172a2ff03f408e5173858a00928b5c35d06c223ca8b3cd671b020cbc68d414b8292052c09248cf862e233a526caad06c229e2502ca05140d28065268a00a2a342ac18b90f49f6b020c7da514782020bf289fc0df05c144f631282fea26f42ac87a912d862e0c2454550f595c643ce56a84b515b143ae0bc852299230ddc1bc8d2294d30d741ad8a6898df3244104820503e631ba86dc4eb1d492e4e2788ef29613139426b4a4d972645445844a01949a234418d8a00a19f11ac26c48f19ec223c24f0c5bf0cd123c647889e09ec33d8489e50bf862e286a846d14715bd417e89b8b2aa087101c3344fe18c9615a27e4c3170b022b827bfc5811369296e1148a5a9efb04bc26d4f1182862dde275866894b70f742d745ad8b5a296a5b0c1a30342230254ac1790a492a4e30f865c951b14a42d449d98b0a160449049d1950e0c3450c47258e4a25722e3d1c50b8e050c27586190cd245fc4ec45c7a38a18640a184eb13a2171a524c311062e274a51ac98105b528a62e68f7d1fc527761d68b2093a318940a184eb13a127660a1812f02f23f824e8c12f23bd26fe15383670715171e2e3866892ff26dc1a78a1c92fb1d3c879433b813e10bc77c43398c76282c3364155a11a17ca0a1c14302aa46dc5c4833905760b045498a448673050c0aa89bf069e3de4522415582aa0b0415d833a82ab05548ca833906770cec0a1897c8673467c0aa83390a820cec0a18f7912fb25e44bd834f13b525e61868a1491f309e478c433982860cec47c812f09ca471c19c845506aa46fc4bc834f137226ec87a912c92f328c48c58a3c82ab0cec0a18155238923e65bb84b316c1055616082bb217e436a0a1d1b7238a0aec160814302aa2a54524415582aa0d3c8e281550676050c160897882ab0cec0a191c505820aec4b289d9062623441258a4b235a410a0a1d1c5028618946ed91c68287050c8e282c105760cec0aa84b5151a28d20aad1c502860cec0aa82c1069e25f20aad1c50576050c51a833b058227741888a070c4a04bc27284db02ee05544e88a2904af433c7f14143a312376c8e291891efe13cc0a1833b04ae23e425a917291f30b040bb834f061a43ac18c897e84af04bc27291c50c4a136c1ee91891efe13cc0a1833b0a520b0415d825712ae45ac18985cd116a46b44b64257a38a0cec15d8257096a283a12bd1c505760cec09784e50c4a136c1ee8619028605dc0a880dd02a63c44863917f11f219a20a1c14306764714160834f04ad050e19d91c505820aec0a14f398c96189c29ac53320bd074e29a81d30ad938068c0802494b30ed42434a51804606ea505c73f092d25fe4bf8f31116d092e2e6824a93a316045288f3114b1050e0a189d1062227e24e8c34b13a1272e0548dfa93933f243c64981835606cc012433ba36e0cec4e289c9057626024e4d1b7067627147bc8981869e295219dd1b7141644fc8e286250c32187c31182c1130246dc4e58529025e139479c84db09e60f748b389c906ce0cec13e822904f238042b889cd22fe44c289fd1bf069e46dc50e4a0ba37e46dc505913f12dd282e8db91bf141547863278dec941744fc505512d8f4a3962700c5cd235e38042d54a97952e2932125c58104951a4637f8690a19f45643c7424ba19e1de43a787671f5a092c8e45111a2220c4489689d6a22344444fe511ba23647228efc15509b5477632a8da91f5947463a787331f5a474423a517f8b8236aa84ec3ad163d3ef67de8776a08742748bf407f80fe410a0aac4e5025e0f9c0aa4f879f0e19c28dbcf7b236d476e2e685830cda47667238faca3af12bc89a51d589e2064a8c5cf892316210a8e9c34f132d0dd672c83750a21474606491cf83320b7a8dbcde1236e265c6f0834f13f1433e29485f3048e094486791c8a39b17348e451cb81c2131424150dda1ba472629485aa82ab05541645189825e46248e3415581ba01fc0aa51c78a063ce26acc1c51ab147160978dcaa38707142a851c188f21ce47f251b7869246da3c0c7810a1d46fe15d8f78a37b0a2c2f951bb88ca189a8dcc3dd0756106a8dbc34b12b946d627a90ec8f031d243c051b39dba15b28d8c28d0be5282e1a58a0aa35f173431e866c8e031e543ad8550876719d438083b2a35b05dc79851ab86122b8a8d4c08902a93cce89f8f33141544f68d48311227946a6461831b13a1469e1638336951f2a3c1858930a34b0c6418688e291cf0c3447350ab942642ac50748f191e20c2418589109ec30c5c18c830d11bd2cc65988f491ec22cba11dc23b032d2cc65928b4509622cc24b5c4ef01c213144b58482a34712cc50851a192ba0d2c4fc519f81da0b724f0c9e11415) (ReplayFast.packedGroup 6 0x2efc04b80af0276034a60ac62b0c5230547988be321ea198c1528c0d0c060dec60d4c1583c2198c1528f9f0c06043413e828105062f346038c031db630527cfc6632321306e1418c1496bf49ec89b446f967a4324593411d823a2d7c329846f0ae6306a6dfc62b1c21306e314862b0c5a2cbc50e80cd110e306c0bc8f310e81306e31486190cc636fc152844f0c0609f414183371fae2afc5f0c345136d11be2568573019218a4315862d0c2e4a4c94a847108de2d6450e8b4d20d20334443929b168a306c27985090a0e42dc2298be102ee44da60dc4ad0c2618ac30b8f9f0946306c1e883bf00ce013c0eb82229f3f18a45a6862d143a1854309861903ae15b47f0849f04fa0a0c2f18307066e2d5c5458abf0a520ad431e83611f3d4a6e314862d143a19940bc85251df61144204841117264a661a789b6a52b18a43158b2ea5274a4c25680c90cca18ac31684b5252a2cf48388a1502f2149477d8451081210445c99297869e26ba94ac6650c5a431c2c080cd110a2d0c0bc85010a3d4a4e3158b270b022cb2948c17702492d7e3298b5e96c70a940ea822496bf18a459d411d823a245c3148b3b0b0a2cca08ec4ad16be047494884b516c62d7c31688c9019a1fca5b1c0c916c62462948c11d0c52248a5b1c17916c504762b9811d0af216142c186150c2618a43318b5316b2178430182730ad12d8e33281571c26049208ec629169a12b45af80c90cca18ac31684b50afe161c5b19291093e2cf4838817902ae384c08e5291895a1994315862d167a41c40bc851e96c715cc30a8613168e2d2c2f0856696bf18ac5af8b270c5218ac2c28b2e96bf18ac48a489f8c5618b444f8a3f019a2d8a44dc62b0c5a226c51d80cd16bd21a6315862d15d227fc06688689bf302a46fc51d9a3b23dba947c5bf0a6216ca91ec239047e06ea8e1c64123853f662e5923d1fb11d961438764a2533aac8944edf8c563b7a946c27f0ae14a2e15982daa5133d5c8584eaf80363aba943c2bd05b54a160b0815918811ade0508183005a09140fc82930d6e069a063c45d058204c40634a0b88b6193c08084a88ce318ec5058670a507115c31d8e5909ea12bc50552818cce09aa93fc03d011149f602380889e6b116c79a527b820204820c5c18b067933962988ce4a4f313bc2434dd18aea174431c8dd0a4ef177477e513d85d60732850c61d2279353e2a592549a6310dc8504bcf979e08140ff81f31a612f3e5e781e503ee353a5e7cd3d03d634da5dcc5970cc12ede2a5854d1a0504de09b8bcf027e2eda09bc13b026e2ee2905c3d3003a01a41b4920aa4eb330465c8cc3086e06041c8879aa4e70fbc2808021020949c609d847110f115f64a1857c97230a8c034494d9292236c0d188c0833b06740cf8a5492872e444a689470af6250a4edd27113b606744bd52718342067c4ab494d8aee16044a64b918afe16142c38b908afb15f45ac526f840e0192372c6bf0dc949b63738292a4d7092414952698d7e05d2933c30b12e9498600c92609bf337e456552658306091436c5263997a32dc36b8cbaa4c300841de525f85460e3292ec5bf21b5496e1d083daa4b306e474992578572012c16e52559e1e0f24929c00f002a0702928c439085a143a927c5c304d149361f58f088cdb174c27c866ca1ab0d9c86a8f1893ab4934536831713a94936188830d13f511660808122802f116400b524b884e111a924c04f037d3cde79b82daa48f462401280d905b9491629983d10ad943a622b84b121d211d27a6c2b91e99490e31985d50cd93e7e7cf8670a483139475251f58c5a47d27eac5cd12fa3eb275bc5d114c6391c3a783550ef23f5218fc2eb242e3adc18f523f81ce0b8290cd2191edd48f61f985f0a4770da41c352398ba2429c7e8cfd121f148de2988568939710ac0b589caa46b0d540e182fea4671d6c3d3521986aa4862918c2a9209148be1f684d6a45b0a041104e47a1b2391c853521d815210ac6fd47658a521d4c3b2921d0a7d05562e6863107120d547b787a70d02055223cc04f23d90b5e3a787330a860b5c23c4e8981523a226fbc0531bed063e0c781dea45715746d74ed985de3b62914c42f072a0f1a069c02b01a539f60b48e7ca44f1454227506189c24182912c5311e3d02b60568459092d488e21b81810f3502ce05980ad08e9488622b84948cf30acc33c4fa19f42195290fc74f0ece298c90ed1c9033208a4134521b8b860ab43015219850e0e1a86bc5270f461e943d3874f0eb21a0486b4f1f8b7e3c7a87dcde7037943de87d90f6911f18e44474e6f85de39ba672c5bb19c92e4e0418b929efb13947be51cb89de472a81ac09b20693f7e2de8fdea19f13948674f6d89c23db2810c6491f85072e24881ca883f0154810441d883e199c20e521785d640ca90ac69d0dce3fca3cdc54d0f3641127c9c06d1f25484e0d782daa423041415f82dca41f06642a15075898641d2906c1af1b85482e1518384a413417c2809101a2022caa3cfc79f1fc5481e08183d50951481607e8302a3230a9411282810c0543f632681d9232132466488d6b07023492539ca7321f9480e524920193f20c3453551ff95ba175456f51fd8c46186c180419783a2065a8fdc64d0ad9466e012812b233547e616091e0a377193c8dd51f7828e372a8b5d1f7063645aa8fbc9f90632)))) (q (q (q (ReplayFast.packedGroup 6 0x231c411890897630d341a0884e975b0d2c1a6880c974b10fc2894ba388ae12c423a4b9f815249925b3c5c51b552d7e30f86230acd2a3e30f908294ab198408b8f730cb5292665b853b1981290e08b82dc947331b42d38c8091c707642b6862305fd233e0d7913e9147170c752489f804211a40998f089137458c7f2486982ee038440f48538472021c1364741835e09a2385cdc31e9e012c91e47038ae23aac2d846c7875a3f9212cc2590cfd19f673287708ccb13cc5bc466382fa1322251cda9214d097618988c8826f043c1804039a36e0c5c8cf402b805600e4251825d026d1476314862b0c5a14745478a388a3b18ac8d2862b0c5a12de4eb83131199104618c8dac84bb10440bf84b70c5218ac31690ab1836097225bc61906d23d0a208c6130c3218a4316817711e229247a14137894600e401586290c5a104425b813702ee280425a91b6826f00ac20884a3026d12de314862b0c5a438c5164137913612d409b44a3807205f401586190c5218b425188f1182e3d0a251c03902f205f4015862d026e233c43444718c5218b44784039895a032401c8124823b295446d819f12dd00e6064811d00711046314862b0c5a24a45b383191459102e18c88e2807312b408f8f67007109768e3830b061a24c208ec02b023a11c46f98bdd183a11c425680c90cca18a4331862d1c2609742d18157183614946f985ff17d6102c5de413f827e414a205c13f04de414a12ec62d008206f40c481b90cc6384c6db826a81a7102422840cd8472229a015c02b01a6047430c86290c5618b420580cd112242ac598825d0b3215746da821d23c20e348e3810d05aa2f9c1778bca84bb033444880671b7e097460e84710c3218a4315862d21562cc48f08bd5238d033625680c90c5218ac31680cc881700ac25680c90c5218ac316840b019b4a4409280cd02fa42ac598830d24f6471a205c02b023a10441c68db7043a102c5f94411895a184c314862b0c2e05f408684a91661102e08e802b04ba18a4315862d03320b5411090ab02fa3d9212ec6290c5618b4106821117e60e3416a817d215500ae08e862b0c5a00ac033840b077236fc1df83f100460e3c1cd84b71846309c914870b04ba08341088bf3181a0b541be89f884bb1a4c08e862d1806128c208810d00720b545f180cf01962fcc81b9039037e2f1412e8c06896f034c0158067081636fc31583bf071e078431485991b6a08542a2841105aa2f9c5f683cb0e22381c0e6830d2355104630c86290c5a1042251cc03095a184c30c86290c2e2f34254830305de3054548440b8056047430c86290c5a102c60e8db5042a2fac16a84118cfa28744fc91e122f9102e314862b0c5a11c4597914f141d00ae25180c9023a0784069802b0816104425681210072147409286290c5618b403186850d16386c38184b7182a49ec89b81790d8e30742cc855d0a8a2fec89e8e27182209ec60246c78c5a36fc6d7804f03ae087c14e876c89470784069802b0816018c06484ad024218ac34587030c5200e428e84ad0c5a12dc60a927b094644da28ec4ad0c5218ac316850516be3d22208c0c9095a1042205c4ad0192102c5d4841188e200e4090440b8c5610445d0811d1762034c25680c90c5218b409082d5215619f428e840b1dd1147631583b9174218a42cc81e10cca2e7c25185590aba3ae45d9821f0a3a09c42018ba5175a169c36344a38c26185c28084a28cfb18a43168c15148510460698629023a2ec42cc854503c212b406486150c2618ac1078121174600e42388ba9009e38441df8bab0ae20e3c1cd8bad085e0f3c3888e071c4e09f45d240398c5218ac3168af5020230545b3402b83c20474314862b004e00140158031007200dc5d88ba9173e2e842cc8e110816083c2a28bab175a2e8c21783cd1c7e072211ece8700c505262088f06826f18a4316885281a705247e080d30c5a4462066c6290c5618b45978a1d019a221a069c13701a6052430c83370a0219943168617047a04f426b4137982a18a43168ae30692290a069c4ad02921d0460b86130c3218ac331836b04f60a9413f82830c060c0c302859301fa112c1ec83b9026e05e428c810d0266227c8c1914901a62f4c2a68ba317f630045fb8bd1014219f209bc0c90c52198c316812500ce36d413491e51df621a4099813711460c5c4154c178c261864524c27f1bd91d060a486150c3218a431586630c5a1d04888847106da372c19a82a50506180c30285b30b26112c1dc8c1f149247fa60ac62b0c5a34e418b8a108e83052425680c90cca1854314862b0cc618b460a851f0a4a0a0c13a844b0c0609ec1dc827f0b26047c2d98ebb24e6305c2388a390c521d0260bc6630c2a16cc3148c0517f6306460b8c1f0b4e15345cc4c158c5218b40bc8c1510a7214c5214c158c2a1864331862d06da372c19a82a5050616cc3028519027a3ba2429c6290c562d9c06688a28293047425680c90c2618a43158617166230542c98853094e12a41ea8f6900420e6408f86651cd605240bb912f06ce04ca0a4c2a50c5618a433286130c32198c316817f0292108c227860505020a0c17f913690a718ac3148b31020218b489b862b0c5218b48558f3102ee44bc1b38853183718b4314862b21560334865887c97ab0c345974bd38c562f1c60f927117a9034e5d58bd3182e) (ReplayFast.packedGroup 6 0x32ec7cd87430bb6169c3358cc50996332a008c16700aa0bcc80286991c9e394c00881cea00b002c00690049f5f3a1c65c4c6387a2318a7c9c06f030a408c0e08cb703c207b471c8c2c89970f441148659199e122c2a2806f093e14042698cb1196601540b0901b197a132c22783ef198e16942f680a91f5d132e2a284d31966406c65e84cb176a3e4c8218cc6a03709cc13a8cb9197e061417980b09f2702a47c940b1839e1aac0584659999e10b421b84390866331c6618ccb198a1264664865919ca14042294659893244c480d850108a619642ec920916ad467e2f385ed08a6331a8c8c49f199536ce2158db2a30f331466380a9197a3bac10e841d07ea244a8c1c48b230e460c2a48ccd1b6a421465b51878da2371417780f8a3070bbc0e64c6d83c238e46365163808231b207ac72b0e4e38bc07a514f83c236d40348cb7003a44440f28cb8a22315741ea50e382ba1d2a864c06f0d313c1e17182fb185a3c1c661843721922b365668cce9e0f04041ec82fb185a023c17190e3199e10cc6628f0703ba32e2871c54504fa158c65d8cb920fa07c418246cf8d9e332a17dc11105f53c1e0808f0705c64322367c5150a050bee0808bb5021a1b3c65f82f505f6432c66184372051432e76e83d28d9f1b3c09250c9811e10dc667827d04ee32ec65e818503da0c140e346cf996a04041718cc906f21214661842f086a10dc6628ccb199e0a0413e8277197232ec65e81eb0d9e16ba242d20b07a603441ec801d090a01a469c918d15c5378e1ce8de2a14b056c0888cb0879b029c02c842700e2429465e83cd0e561a640ae815b197e32c485b8c03207142de2f69028a14b10ec1ee8eeb083a0fd410e8db5122632dc0f28588a07b40f466543cd884e0e5438683c92452122c1e6815d02b6056465f8cb119662b2417c8cb90a9a40a61418cce879b40a402c8071084e0a1c1ca8e5302de0f341c081f71bf22404667828307090f360f08215079a32e4667921721070a0c65f50678d72414e1c08174a07b124c2468cb120730444664400f801e112245fccbb196e32f4133824503f622fa81bc4370e1d0eee2568ec31982010c91483c7198a0e3c1dd5027a03e32e46f98cc103d6409c814cdb5196d409e177818120fe419c36a87131d85407e1cb870f8502333a1cbcdbf021a32c480f8cbd204e32e410a8dbf021a32c480f8cbd204e32e421b8df319823b0c3878dc520520bb41cb502981f2059c1cb5027886e3fd42a682ef039a1b4436a8dc50e26409c07b501f9b7e10dc7758cc11d861c3c3888dc51c0e09cc65c854d05de073c00880f69e93078c60e854d0e22381c7fb4e2984e632e463f92749b7f3f8424883fe9b53028c02e4acd850232e22c4c273197113de05485ef08910ffe08c8cc8879b36a46df8c2c86e7080c1b9400f886e1dcc71483cd001e331427b83ff199513562a38a49159a13542c44f079d56330a3cdc06f20510a5e6da8ccd0bd63fd42a68437052e029465a81191992194c2c6875d0e12386c7a442979b6a33342f584370a9a3fd47f986e3050e495414c835f197e3c1c3cd839504f60a5c6624ff583de078c0f68ccd196e36d46164e8783d617b40548ff30dc63a1c5654ff38a9a10dc3868e531e930f2400a9044852f32f414b8c2d014234c238fc403230d0a5e65e8cbb030a15340e486d50b92070c6da8ccd050a1c4c2a68437052e332c38f8cb50232332424683cc8e3f02940af8f72852f3d2414b871f19690a5e38982969e9306142a581ef03921b54389806f0e2a10dc7a48cc7014a32d414bc519052d3f860868cb09f3f023478385eb0a9207bc6e481c91ca61b8c1a582989ee715240f78f491ecb01bc7784f4983823c1e0c28ef184f632ea76dc16b02c63a662d78cca9d0339bc6584e759d0232c238fc1590b5f134c65943ff89a632cc0b18396852f407c7ca400f87223304007838f0bda02a421480590d3e1a7473a86fd0dba0fc414b85db0a9a32e48528cb7159e36b21cbc27f197d0a5e1ca8391072e005400780a9085201641ff871f0ec616bc1238297068240f238ac7151d3208145654e99840a1c542f680a91d0f0d2c14a471588521b8c36f86e90e1a1c543978acd1de23a241c783950b4a0fc41f78cc49ccb32f42f681e1015236fc6668e6b0dce3fcc7328cbe9cd71c443468acd000e0172732cd311cc709fc65c4dbf815207846988cb90bda083c65b802d00ba1a343738295048a36b613c8cba9b53078410a821b1972488c65b4cfd85320e0465a4c7f9b6e31b60f28cb6845b06141168cc303d64112116c1851b6a32dc0f18245039215147b48cc50b4e08b472186e1021a387465a4c6387a6309e24f866b1995308e3358cbe983b15341c88437079d306e0708f70982f120c7918f708e83170c1558740982b2c0c25a8aec93c7301c1a2834b13c52b16576835b1589303674c897306c2260a603c349069e0d0c4c143f7980e33f41fb8cc6980f0fe41f98cc497ab028c7fa8bd4939327247f14c0583fe246a601c4290a1a1122600c1010991017e04b805e97e701140774beb87e62f542d387290d2e0f825f1c04d01dd2f561f9924a97a7060473149379702161449b4bd187360efa5e6c5dd246d004e716841f00260f1a5e5cbcb1a6e08246314bcb83fa07fc63f4bc5833241225dec0c30265231e1ae91c49047)) (q (ReplayFast.packedGroup 6 0x7a42a58e270da2394c35f86e302ea3a4414c44d5997a33346618ccf0bd61c146f98e39196e07ec26a4705999a330c6678547197a1c1413c820d03ae32ec1338cb7048a26c2382ccc3199e32f465c8297044114566668cc3016232d4139827504ee32e465f8bb70ad607a448e82a306f22b721cbc1ef198636d465b8397197a3bac6608273072209dc65c8ccf18da488a1cbcdb5196e07bc66180b1196a02941cb8df303c2085465c83810a2a333c14185f7197e114c0ae92170a0a49a43684515816232d41c08181014a41143688e530d7e1b8c63182991976467c13d8505197e05740ba4397850e36d465b81ef016232d41c081f7072e333c93a821504fe0e144804397816232d41c08287196e0a0c13e83851976099c8f341ef816232d40f78021003a0e641d08515199a3a2c65e83df072e047c6648381093e121408243df803a3a2c65e80b1196a02941d08cc500e20e646608cc707ee109c3828cc90a1a1114394869707bd1c160588cb5014a2b0485285590aba333c65c85ed00ae1d2c1c081eb1c9914560f783a1198a01c41cc8cc1071e00740588cb50a2a331c20e83f71b3e109c3828ac1214a15143eb827304e201a465c8cbb03c21e6a3ebc7d7198e367c2b98cbd0bde485458f8cbf0506181a382ccc71b3e15cc0588cb51992143458b84450e561c1482b8cb71b6e32f42f78b1f1b7e149228ac1ef07420e8c1cc8021016232d45da8397199214546588ebb093e04142428ddd06f20bd465f451583de0e641d08e63072f145491384530b82138c21141ef87aa3b8465c855d03ae33346f98e3904f209cc1cb41e983d207bc65b8db719793b860588cb507a6127c658815b09160f542a28ebd199e0a0c65f82f301f209f43568cbb1c0e41f275ec0b1196a32c40ad8c6d2305367e05180a71b3d3a866db8cb69cc702c4078811e9c3b0a1c1104dbf8cce18226d6c0a50142367e65a80b11859318e1228e1c95730bb465f4a49957201bc6d648bf8bd60a62411c16f01e2046a3ccc0d119811d763a580051dc11b3e13d827f04ea32ec65c8cbd00de061480280a11f3e07022e9c06918591356660839109a914ee1088215197a1c5466641ff83fe32fc0f28e6283ff02c465a815b00b207fc6638429014e129465c817303ee04320b9c059016232d40ad8429014e129465c82ed06f205cc29d8e2f0b1b43246d6453b816232d40ad80591c12002c04a4173816232d4053815b0d7e1bc40b9835106391296176818103ca071c3688e531b8a1a6410bc00b1c1107fe17680b1196a056c0ff8cb9030207940e386d11b8a03e424584930d9d07fe0588cb506aa07fc6608df303c2084465e8385042e0bb41bc82431d421b8c37782d10639085e1bc91e71b5907fe17680b1196a0de41aa8199042e3d140ff821504e60e1465e81f70332208c196c27904cd07fe0588cb506f20d5466681ff0a76246c56d82110709085e0588273070a29aa0e5c2ed196104361398cbc816304340f080b1199a07fc71c8cb6821b04340e5827f197e02c46668cb1042e332c08c8cc904e632f425282ed065912960e58281199e09cc65e827f197e1bbc37186eb0d4a059c1768377159603e4663848b07ff14642814217839609fc65f82170cd6333a1cbca49117d085e14081cb87fe32e40e5827d19760e5c24741cb816233342e981191992194c65c810d19620bbc2528043199e15240f08217196e06047fb86d50ec2072c2c68cc30bce17a41cc8cc7077e0f4c25c8452842f046466480b1199a32e46678549094a078410b8cbd0bd61d722e9c0b1199a32e46678549094a07843cc85d28ebb194c2c6875d1c36318a3ccc0b1199a32e42a484a503c217ac65e8217196e29247fb86d50ec20ffc329858a894b32e42528ccf0f3232f40588ccd0a9204640868cc9196207cc32982ef039a1b543b08df30a92162c6db8a488f3302c4666854903de17ac2e9c11919920434658865305de073436a87610b19129665c8277197a0464664827d19760e5e0c280b1199a07bc0868cb105de071c36882830de232fc196c3770f3102c60588cc3072e12946678cbf065a123e13b8cbc816302c465c82152222007403440b19b6a32dc0e180b1197e36fc0f0821d197a0bac90b83770da2394c6e286f10dc6174c667827d20ba32ec1d0824502320a4c0868cc9230e123c65845d39b6a32dc6df81e1016232fc90b8e530dc61b443788dc5043a32f41bb82eb03862b2c663810d1962174c664848f997e03c40b382fd064a03e42478d9f0a32332a6dfc0b1197e070c034810d22c632c417e82f311c10cb680f8cb9065a36fc8138fe0980b32dc5248c049d373af407c4e439ed2331271dc3d507323302387c4990a2d174e0b38377023230b40508e9b040632e471d86e7053209e465d806f0cf6174c387432d9b6a32dc0f092170d9a390c10e8cbd03020e5c667832d1c9f09f465d432d9b6a32dc122832d1cc102c60588cc3094b0e5c81440b184f632ec6da8cb72036087465e818103c2070c72781c70d9a390c5678283199e169c6628eab08c6122c7b485450742043465880b11966134c08c84a4a03709ec65d8db5196e09d40f28cbd04ce091445e50058a9240a2727ccb905de3f82631ce27039a32ec3a1c2eb099709ec65f41cf999e17b421680a90a8a122c6318cb100aa059c0088cb904f2) (ReplayFast.packedGroup 6 0x447cc8cbf0b4e3bc2046c0f7018a332c05e8cb1015602346d68cbd02ca09dc13880fb199e32ec353869701fd03de0948cb9018a332c0618cc301ee36b465e816504ee09c46678cbb0a9a41f42b780fe81ef030c66180bd19621244664848b018a332c07b815b0a2e32d207bc0bd196204a465c82ef018a332c04a8cb301ee01c4096c4d3198903de05e80f7196104a60628ccb04f232ec1408ccf00de09cc65e8dad017a32c402a827f197e059c34f871d01ff025465980c31986134c3bf8cc4818b031465c827f018a32e40868cbf0186330c05580bd196204b473e8e2f018a32e40b480550b19031607f8cbd0186330c0948ccf0a9a030c66180bd196202ac1388275197632fc17980c51cf904a624780ff817a32c40b480c31986124c0558dad01fe333c716810380de393a07fcdad017a32c40b480c31986124c2a68ff51e1e494c1e740c1886a478a04ac0c1012a32f2060c0ff0e09025607f8ccf012a32e405e8cb102c202ac141827d197e32ec19780c1025103fe04a8cb9017a32c40b0806d0186330c2a6843701fe32f46d6822d02c630b41798103197d03fe0618cc3012a32e405e8cb102c202ac1388275197632fc19782f301fe1dd204ac10d039602f4658827f012a32fa0e5c0c3206e330a086cdad0219058e0618cc3086e02f4658806d02c203de05586a8812b05840368055015602546e2812d1c11030e07b80bd1962030c0b1410384ea09ec65e8cbb1b5a07b43cd40c3839630b40818e9f01ee02f465880550ac615741398279199e333465e8cbb04fe17ac6d68207197e059c0618f9b06ae08ae3738298839703dc05e8cb1157202f465880b1196a056c0818e9f1d2e151413a81d704f632f465c8cbb1b5a3e4a081c0f7017a32c455c8e9f004209ec141810282cb02f46588275197e09cc1798cb882c70bbc65c40f7817a32c4010801907a60f54245854501ee30b40588cb500d2056c0f081d71d3632e207bc0f702c632f207bc02107a603dc3568dc51c0e1a2c0e581651971072e6d68e6924de33049158ccc82cb07b458b8005038d03de05e8cb10156122c07b4163817a32c4055802104e609d41388cb9197e32ec1e983d5091615147f780c58d5641f2061c0c3197a03142c4412d817a072a062c0bd19620bcc0c280c3197a059c0378055015600840b286db0d3208bc2ec8704818702f4658816700de0154055802102c632cc1158cc5018632e417981650dee1a641b18f01084e10c41b78cb5198e332c0968ec681872ed40b18cb3018603142b28e9e8457058c65980c5018600845da822b197215941ea422b82c632cc05e8cb102ce01bc02a80ab0042061417981650db61bdc34c8e6106c60a242698dfd19961b4427e8dc51fdd05967178e5301f639cc83e4163817a32c40b380ab025202f46588167045201bc02a80210d6602540608cb907aa0a0401081038cb20f4a060c6b50df61b743588e53030a0bcc11581c705123ab205ec0c1199e09dc65e8281197207ac1418cbf04fa32ec76580c1199e02f46598283197e09f465d832f02c602ac07fc0ff0d9903060608cbd04ea09c41398cbf197632e408186cd02ca1514175907c82cb040c36680c1197a09cc65c8275197e09c465d8e9f19860bac3ba4103817a32cc0608cbd04ea32fc1388cbb065e058c05580ff8d5e04a2060c0c1017e008400f8bb501fe32e40b28cc3052e15941ed810303bd0a5e0b28cc301fe32e401081d707a9059605580bd196603fc65c827f197e09e465d832f02c636b40368165185a014c21b80950d6604a20b2c0bd196603fc65c827f197e09e465d832f017e0cfc00c8e8d197e02c465a837b1b5a0a1c9328cb7041a0e1447940ff803203fc0f081ed0ba503fe6d68163017a32cc036802102ca332c21c80ff185a08b46618e831b5a1e6c65d827b20b632fa116cdad0a9a408c65b8e87052e331a07fc16300ae02f4659806d0d3a381c07f8cc30eba411207fc02101fe0f4a0b2c02102ca10dc7598cc282cb015c6d68163017a32cc03680c1017e008434e8e0702ca32fc0b180bd196601b40108eb31986153482d41659b5a09ec7b98cbb199a06141169045185a156c6614163817a32cc06080bf00420234049816502b2058c6658cb5197e0a0c058827504fe333c6168cbd197207b42ad8d311985156e5da86cf093e33342ad83da95830fbc27184d88acb15842b28626893b008c5da8ac10586460424e83d29583007c082849f1582332a6dfcd9f1da531b665d8cbf0d0a386c0f88eca984710dc2a683c8962f07b48264727816232d4664850d087609dc65e84f302be148c2158d9f0e4e3da42a2856319721f6c8114727887633143938cb90ac60f541cc841d07ea2c5a393c0710856367c02b90231f22151439383d507320fd422242179972060466190450daa1c4c7ca903d1972330c0c090450da23714729843700ae02c465a81e9198e367c6118cc902224294658869905de085a611cd9f1972330c0c090450daa1cbc0588cb524ea300c2f685e9197a3bac6664bb783d2332c13b8ccf158309d461147d78daa386c38986850792001c03147299b3e01640588eeb196a33040af8e408e0b09dc667451584e632e426ac2770a9a333a1cbcdb503ee32da0f4c1ef198602c465a8397199a145465e80a509aa0a0c140827d197e32e465d815d06f6))) (q (q (ReplayFast.packedGroup 6 0x332c0af80910dca0d5a021ccc300aa14140214055801633342a585471599010e6618013198e07840058055008601bc3f08cbb04f2051202ac43502d1010e0588cb5008632fc02c8dad21c61b7c34d8090808701646d6800b199a02c465a8f650506333c2f5843701221b8436f86970e96057c0ac8ccb1966134c13d80c31989004e0f0800b199a02c465a80131972083465b838100aa32c40ad804319861c540b99083199d010e0058ccd0bde36b40588cb5008605d411586c0808702c465a850b0085015611680b1196a004c65c8381041a32dc0058ccd0bde36b40f081111992194c02a8cc318061cac39686ef0ebe1b9c193858f03460a6a02ac43b016232d40f78ccb0a4610ac0af87270fb61f646fc8cce8027002c66685ef03c202c465a808d002632c4116805519860244374872f09ee1e0c665849f05f60412048cdad016233f202ac4290a9613dc395870d1ca61a52009cdad03c2002c66680b1196a056c0098cc30852353a009c013016232d40ad8057001633342f78dad1b66010e0f78cca802701c4662806f197602446d68eab1ed2122c2a280110995002e0588cb5025a32c402a815b0086331c6cf801303c2087410a821b197a32e465b838105de41fc3688e531c0e371435f86e31c120d5c14c800b087a1a72009c043198e367c0588cb5025a32c40ad805503fe32f407a8ccf0026330c2ac905d1ed20f7c6628ccb1f22142c83340138086331c0588cb5079a33140968cb10026124c66580ff00da16ba07fc1ff197a04b46588055016232d40ad8043198e367c214874b0d72004c2498ccb0916414c2828502802702c465a812d1962010c6638d9f0852056c009810301eb07fc65e8043198e367c0588cb5025a32c40ad8055085a17b407f8cc302ca3324601849101e905966618043198e072c65c8ff502c907fe0588cb50086331c6cf812d1962056c02a8277199e10b46db8069196e007408f81ff198644441ca41ff8086331c0968cb10786072c0ff821680870cfc2b980fb199e04b465880b1196a07a466584391b6a32dc0ad80551b5a010c14b8215072b32e4177907f094a394c65f8f650d310a5e2b980fb199e03fe0968069003a0f4c88880fe808736b42b980fb199e04b465880b1196a07a4665843902b6330c14b84930036010c20f8cc1183a0e4465c83cf042a151452482e303bd04b681c8573025a331c07d8ccf03d2332c0fa8db5196e02c465a8509176e32f40fb83570d821b9c6318cbb0cd6132a1abcdad20a50a5e2b980fb199e36d465b806903c2085410b41f5816232d40af816983d2332a096c169016232d40fa815f02b2332c659849f19860f3409641f582d207d465e8eeb052e09dc1ab8ccf1996127c7148ea0852f02c465a8cc5079a0a5c661435789e607d465e80b1043a08b421d816904ee333c1ab849b1d160e8429191111232458c65c4357885613cc0fa8cbd1dd633041168d9f087605a424580b119860e441e3870d0e5611242e887290222148c3ed4169811a04141ca8cc701620d5c6618cb5079a33141cb81f5197a09cc65c8eeb1982367c17d851502d231fc7874397996a057c0ac8e98872b0d5c661808d020a0bec0888cc9016232d40f48ccb02be14242468395197a36b41c081750d7a1c341dd43958ae603ec6678db5196e3bac7144357811a04140888cc9016232d40f78eab1996057c14b8cc7090a0e0419fcbb719790a5e662843b03ea32f410e8eeb083a0fd48a7891283eb08b40588d9f087607d4661811103de332c291842b016232d41c081750d720a1c14b874b00ae1f4c65c82f384fe0e1214bc06f0faa32ec13d8384845b02c465a850d207107d608880b1196a10a402c8d9f199214341c081f502ea32e435e86b903d63fcc3a581038206333a0fac0b1196a0e041438215072e0e3448041cb878609cc65e839702c905a62148e7082cb330c7d780b1196a17b421480591b3e14ec0b286e7022232c40ad83810d3a1efc7d887bc82cb02c465a83811595058e1948f008253330401781ed216e2f54721410d9962059c73a40ff9d7a32e2055c02d1b5a01743428e57159e34c40558cba81f709dc6668cbd1b5a0a0c13e8281197e32ec65c82eb06ee07ac6fe8e531c361b8c3428293048a32dc6da8065185903de7408c2c811f11442748452800730b46d68cbd011e09dc1398271199e32e465d854903ea389c00187d71985000e6168dad197a09cc65c81f504ee333c2a482711976389c70d86850daa1d8436886f104ea32fc04f8cb50006043c66482eb01f6194c191858b00c60b2c0d28027005e32dc0de80f71981000e6588dad197a09cc65c81f504ee333c2a482711976389c70d86850da2371413a8cbf1dde000c03140fb985a027c65a8573021a088c65c82eb1b5a32f404781e104ee333c2a4913d0da2386c3788685053a043c664865300c60c8c3eb8027005e0b2c6618cc1037e03de24e8dae818b0ddc45f40bd8dfe02f4061c77f197502f61ca84330e120f242a680ab84f232e204ac68d0dce1a140298273050209fc65e8ccf197e36b41038f0b06be22fa046c0c319860254659808d086a10bc0968cca811b03dc0948cb9018a332c04a8cb3017a32c405584d3198a01c404680fb199e0a0c65f81671cfd03ee04680951966031466584d3198a03dc0948cb90186330c05e8cb10a9a) (ReplayFast.packedGroup 6 0x32e40098003001630b40f68e270d9a1b5434b86fd0bb6179c22883f107c501860088cc500e20184001800f197236b40088cc500e2002c61680530026001c66181ed0a8a36bc73b8cc080c3004c001800f1972002c61681ed1b5a0182047c011198a01c466780071986004c001800f1972002c61681ed1b5a014c2a486cf197e0174785878906ba1b7c45f405d997e059c0b5815d1962332c65a849f07fd00460038cc31ed21514667805d197e001c6618eab0026000c6d6800f1972122c0088c27196101760038cc3001630b4001800f197207b413d8cbb1ed2151407f8e271982386c0178685162d004e0038cc300ba004c66784331c85004e0038cc300ba333c2198cc50006003c65c8dad001630b40f68013021a32fc13d86591d550176001800f197236b40058c2d03da004c08690828027001c661800b185a000c0078cb903da36b40468f07020a127c6658439199e03ec937828304fa1a1465f8ed11975001e046805d0126004c003848b1e0e041202ec00f19720174001800b185a07b46d6867680bb15342a580fb199d001e001800f1972002c61681ed1b5a34c466780fb04fa152c65d8e270daa386c38986850796001c58b40138006003c65c800b01ed003e001800b185a0a0466780ab198e023c66180130a8a080c0074013801630b40018dad0502333c13c8cbb04fe32fc0558cc7011e330c0098cb7050e39940968cc1005e080c005805d1859023e0558cc704fe32fc13c8cbb0502333c0018dad001630b4047922b0aba33047b4802f198a0514061408f8502333c00180ab198e17b413f8cbf04f232ec6d68287001630b46668607040e248400981d7196e3da404a405d9b521a341bb86e71595003e143800b185a39942f6800f011d004e0378053005a07e4122818300ba1a143468e570dce2b3c730801305260d642e7874a815709e465d8281199e000c6d6800b185a02ac66682070bd602c465b8e4b002616942d386e3198a1a2438f8eff198102c60018281199e02ac66685eb001630b4103827f197e09e404a80bd016224846728f69123a151c66140bd801630b4103827f197e0a046678dad03ae3da466180c50dce39aa058c00b185a36b438f8cc11dfe1a343738372812b061c001800b185a081c13c8cbb0502333c0468cc50b4e025477f8cc1009e00941cc839f198616e42a3891f03ae2d3a055c279197601bc13f8cbf0502333c001800b185a2ed40558cc30aba39141ea8f69074a331421985a70162083c84382e323760bdc65881670cf502c665d8dad001630b465b81f906ee1b5a055c279197601bc13f8cbf0502333c0018dad001630b40298437017a02ac662871f0736100c2d283bd1db6013c34e8cb70dba2b3a055c27f197e09e465d8281199e000c6d682870b4e02ac0f0820f06ee498a055c27919760a0466785a7017a040c001800b185a02c409680ab196d04b60c3804f21f6421a05ec281199e000c6d6800b185a3304017812d198a02f4342820300b905166d6800b185a0784107805d196e1a341bb824524d904b60058c2d198200bc1408ccf086e09e465d806f04fe32fc00182031b5a002c6168edb1bed040e1408ccf086e09e40018dad001630b42a2855703ae040c66280ff198200bc1c880b11e0903fe07f8ce50e3d040e6678cbb07ba169c2dc891f0163002c1018c2c811f36b40058c2d1b52009c003802d0ee632dc38881870dce06ec1218294801f17b4214800b185a36b4342868f0e121cbc0074003997a16240058c2d03e2023c65d8cbd0162389c70d86850006331c0058dbf1859023e1388cbc800732f41398cb9000633342ff80fb199e09c465d808f1f160fc4058818504ea040c65f8407081e331466084330b4e0e4c1f087190e36394c36e907d06c208ba081cbb50cd103fe2018450816309cc65c80b109aa330a058c003199a15140588cc70bfe0f6422984bd0b3103d621d83f717aa0e4c6d485cb0d0a1bfc1f040b1801630b40018ccd0162086465b802d03c209cc65c82711b5209d463640b184e632e42a28003199a02c413b8ccf0a9a330c7b480f5198e17fc7c58daf0562023c77940f584e2367c0018ccd04ee333c1398cb90a9a330c2a28f69198a32ec71d80c388660e4c75a8bea81630a9c00185450b3a3332048c6c90d19000e2c480030a921c12001c00b185a08240058c2d04e632e41388cbb000601561828e26808746446584013848a0a52005c0131be6002c6668e391809004e0098cbd0086367c5db8cc68087004c65e8211197207840058ccd016232d413b827504e2333c65f8cbb0a9205743cd842d087205a4663401383c2002c66680b1196a36b40098cc7008601546678091041a32e402b8549070207d40f788bf19961b8c37384391ca63c3434e40918016333402a8ccf0bd6004c6638dad050e07840588cb5196e024465c827904fe075c1c28cbb04ce0e040fa806f048a392c3e08e490bae2682048c00b199a17ac6d680b1196a15240c081c91b92394c12286e31976399c2654055816232d41418cbf02ba0dec1408cb904fa32ec0c281e1011a0bac71981c70f2632cc36881350df2058c09940439b5a07840588cb5198601540218ccf050209f41418cb9197632fc037818506f605740e0842f086a331466584d31c6632ca021c0430026331c0f0800b199a02c465a85eb03d2)) (q (ReplayFast.packedGroup 6 0x1a3e1a38343106d19ee57090bf16b119de5b28b8f170a12bc5ba4673970e13d45bd415ba50a31340ad8c3e846f16fc29c82370b65196611c8db08ca706bc170461d84f60bfa199c3331779182604b8d308bf70a0c1c345eb8a6e14e429d45a987e616a22edc4b51359175e1a18808894f118c25342c98a6e0fb42dc40af9b2e17ac6b7409b86da0b246e540778062026c12480af027601da230c62508be11844c08f248843187c311856888371084823841a832f08dc29c819680170fac00545d3895a047a2e7c43f0be9172e81a8e350d9516be32890aa8b5b161456d458f835206c4012458d81360a4a2c5c0971f5501ee04c807a8b13431c50e456796d23e322b2ca090616243a2b1c44b0c11093e280824e8ab72b6c4f78a148ab34334456454ba1a20d0c1a8885e8a93160455b834710fd02fe05f81048a8f04cc26d453b81b6039401243df8c720f7a1eac57507a90a6e2cb829a8a5f18ec84d452587ce227a28dc09b24d514662168e88885f10bc809451588523b0a288c5c5201103de32580f68a1b090c4f1450989da296227ec2ad249d13de25d8a0a89ab192c92244cb83ca485a254c5c323d512962708f2a829b05340f642c78b7649da11dc2c70475127e32290e4893b006471b43a3858646021ccc3990746121a24dc61d2101124629385772285123e8e78542890b0eb425a928888fb039c049445188ae3cb2224c287087617d221cc4f5200510c6262908b23950ece293852f076510ae1b090fe884b05dc790441f8ba20eea207cdff1e7910262618f22880f191432e43ff8c9a238a1fbc27f04f20cda1fac5ad121a235c18d8a0687c70f8c5cd85d517390f8e2e685d117310f8607f924687bf14ac7e943db82be05743cf43d58a4e43b4919903087a717344be8fe4879b16dc13e85b087773ef42f8439f89da12021adc39f12ba0d6c4ba83bb07990f3e0e18e1c879b032418489971bae465c33089ab1352131c08a89ad201a0e221ddc35b12ea0eec45e8595136226bc2cb89b50ae60e7c4ae8309132e0b4475b43cb8ba24364919855087770e7c4ae926706b70e7c1e5835b132e37944ae83bb08fa45c41a18984877703244d490211bae26b43a289aa86b7192432e9021135a032426284c1077626a44d582c110860d6c4c243cb8c4637941ddd021135a192406484c50982042c4d489ab201a0c021d2c27f043d0e7e6e18985227e0e5e1a3880c872b2a4c16d437ba4fe046a1b9c1410a210d662de8daa86af0adc3c2433f833244fa182cde71daa038c74941cb802615a20e3c1cb038d0bee84e8b2c85ef17cc3bb8b690ce50b7e22b86351f410a6e1558602852f0a5c405834110110a5e1a58345109900d61a9834d133900ce1a98347132900a60148033006a319214aca1504df28341d68a0e848b091448d424d809a3942122d06b122908be2ca9000845b334c689824d1a2108ae0a9804502a1085e781922880a7014c73c4211875a4702106ccf51b2a36247678ca8817702ec886420b83aa0da48a341ff82fa3c820fac2b923ea38020f7c5c322ed07b6022808683d3192c0ec8ded228e040431286190c4612a41e88a6904ea019c07a821e839f15c42b685c90ae62de20e6ca73152d072e0f98bca83932b8c54583091439071e5e581f103ca31a20e0c5bd2029060e011824104fa415202ec53900b905ce2098eb082d3007c00c81ba82cb16fc11c826c82c710fc2f841458b82369a058c0e9016104b62e181b122d104a622d845f21f904362e182ad0c11040e1db904081ff495c76a40fb8572038c16f40f78a660f442b340f58096010409040c585724782061c5c504dd02f615c8ed51bce0e1c17f804b041502c60da8f508157139c29240958b861714228409389763d1a047c4b1226902361d5920e80df16fc11c85b680c3009429c823f00bb0fac7664055804a36941da9278808717147da40138c46186c17f40118812427a007c5c509c61092006cf811f0641a45ac400b8b7a3bf2003c4b3096a2ba2001c00b185a003c65c800d000632c40b38cbf04f632ec02a86851c363b62001c0430022331c00980071986000c0078cb9001630b40f6808d020a0b8c02a86851c3637f40e381cd197600142a2925b1cf63314660827d01ea333a02ac0430022331c0038cc3001630b4001800f197207b402e87988087002c6168003001e32e40f68dad008632fc13d8cbb00c2151402a4061808632fc0088cc7000e330c0058c2d0006003c65c8daf0251010e00680071986059c0b58042801b004466380130006003c65c800b185a07b46d68061197601bc660802f00ba37dc342800d1c361d0c0e3406f800e330c1cc80611976004466380071986000c1ea827b07a632fc13e81ce80c300446638013000e330c001800f1972002c61681ed1b5a014c037879b0d3215143448e3b00bb00bc6d440118026001c6618003001e32e40058c2d03da36b4029801101f609f465d806f00ba1a643cd86890a8a3bfc71d405d8022001c661828300b900460038cc3001630b4001800f197207b46d680930a8a36bc660802f002221cc38c4011800e330c049854507aa0e3c1ec8011198a333c030805d04f632ec2d3808f199a004c5da83e107e2114422785fb012a332c0af851b1969025624f85192031024e0088cc5199e001c661806100ba09ec65d85a7001e) (ReplayFast.packedGroup 6 0x18f45ac8b4d165e13947a085110b7e27745ab8f570f463dba069c0d30ae61b0448688d7068a212c7bf89ae81a713942918341068a03a425680d3081e05dc06f82e102ae05440a581270bb626a2093c8cf1c71034e2568d3901a643d2074c34509ca3f8c3c786f5024e0cc453e8b2d13520adc1b0842b21c237d43cf8b2901d22caa198c631068a18b44d083310fc226d45b38b1e8fc30d847f1878f1eae18c44d0834509ca18b4870879922c22d9c4d947998c5a3d043cc85bf134d0cc609a890516bd049e7f1878f0dea13945a58a83135e0adc1b0842b21c237d43cf8b47169203a62e484f3251e08dc86782290fc20cc403e80e9024d148e3168ab715622a4c25684b1156a2acc069c17901be14047748efb01a6148a549ca610c6e2af47f189a10f1e2abc3a78f5707562ed45db89ef1576092c5498984976f05ec0aa879915752ed6463883721c2020c7ef8aba97631bec55f46e98dd224325d6c89115692e76530834710792e6e8e3840f82f6103a471c8e315052d7e53e8a8904ae29ea54cca9910f1235e4868b170682235a463c8c716be29aa5ccc8cf106d2d7e4638361153925565af895513c92e5618a8a14971f0c3450b428583aa0a122bfc57f168d1b963a78fac86f7039c1bd86e4970b371c12ec25d13a52de63a6876323912dd6189891b01ce0dea5b2c0e71bcd2a560818024940f2ec45038a9c83932a540e44b5f86860d3c4c2444988923e5a54aca95240103ae18689f880ab03ac02a4b17956e0d0456d4a8f87322a3a580d1a314252b3e1e084a4959b04140904ab9967e12cc59a4837906e2a741a58984921b243455f41298c4204a2268c4ef0812038426181790a3e13440a84aab8b0a15dc48e4a99910e12c443d4a95862e42a2549cfe5075643ba548c349218529de1a48a1294e73aa478f4a59975a218c1a9899686b336ec1ac85c694932b8c1a48a1c941742fc5704a098692474a503c341068e218a248c3ad092127be2298dd284af160412b487390e62b4a4f1c0df103d27663078fb8939b171475249ad87022e924d5c62d0572432a305c3ad090a182c3068fb70a7926868ac90b0933b18a40a2497d898e2a524b6c79d14c1259e31681448fb71f6c56d4955868a0d0c4ae49338686448a3afc2a90ebe194a486cab70b022af2482c97516ce20f2472c317141d09b62e2808304d91d9634087650be5238e54485811515235e570858115c522fe18b8a16913f40744314873862e283219fc33f1f5921362b986c1109706bc15482e11f96089a41bc3450682265a030c3b5076e0182419c62b1ed5202e11c8aab00dd202640183352499200e2de83eb050616d23f8cb2f13ba2d323f0c46b245e0092030c3bd249a04c403047db862e28523eccea90c4d1f5626f851e8fa712ec7ad47c181b228d239ccfb90e7244d23dfc3ad15a91e7618689e48f3712cc3c8479989c63a9a3c9cbf3004a36943c4c3b5073d1e0e3ce8e0c8eff1dfc5718a6b061a037c4fc477f8efe037c854477f85960c5c0e447758aea3ada1d8c39107611dce2de876189d23d023afc11507191d7631d91d88e8715e4805472d89c23d4a395c3ab1ed9030e04180c28e5303b48f4927882e305c47c44727880e167238fc5c31e811c0629387008a5b07043108f3a876714b41d9471d8a4e15d429e4719907a0c34412447b88f6259c1a9882e8e2b206c1a8896c86f73dd417082bf06f62602374c549068e15621bdc2e10366194c7ba86250a120dec1cb86e88dcb1b947ba862501ce0b8438c8715090d1c6637280e71eea1ba430f8def1bce13bc38c471b92462d4c2bc8b4c8e330d141a38807103a0c4c3f44715809e3b92382c4f50f211b967ba82bf0c4a1b9407382e1036a00942848705073213bc38a82e104ea452413d92808e2b0a7c1c3470581ce0b84382826122ed1c167ba861f0c4637bc07382e10ca61c546f3856d210e1ba41c681771c7231bc38289228adb188c30f856d05022d7a38ac5a30b3e42ec141928c8e27168c2b64711963210fc5a54397868a0e5a386c345135d1c161a387f3062620f237fc347068a207237dc347110d1ba607386fb0ca63dd431286e924f2376442786fd86a6261237dcdd901ce3dd430f8def1bce1be455f46e99bb23dd430f8def157e37640738de70dd2194c37cc8f506262982374c0e705c2013c7ba82bf0dca00946ec80e705c23dd4312804f0a1226141bd8353109d0dee0738de709de376c8d4817702ae2b241bd46e5857a3dd236ec4ef09111b6e2d485f08bdf232418d89f88bd317a42f78d768daf286c36ac30d15111b461868a828d9f20cc5ca911d17391b263158b3118551b0636089d920da2d2a360cb5920da160c49145db8bb626da35cc0411c3d0a3e18888b685130a2414789cc81833694243406d80da030235ac6b50d722c0418989048d730c44187893a8d6b2394548831b14e11ace326830185720c021d3c3a707c11ac6313846b88d611a401246af869a0d1c52f8e8f11e51ab63568a9911d20c6c53a46ad8d5a25241878b0c8d5b0c4c18889088d571aac356883b062621d2356c30f0636212a355c7ed10060c443f843a7874e47d2353c4b1096a24ca213c429085a109c6c6469f862629da146c95511820a34488469d83fa416234dc6491bdd1a661438bc48d2b1a541a4835110c91a564fd834d104d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e283849d0b022d0c32886c103b22ce42b98013165a03c42ac8b6506a21622078c57316862ce40ec8013165a04a432682c5096613d43288de909de03848bc867b02ee055c024853521fa0e640e7401388ae13d4259864d092a188c009830306aa03c494144958c6219348fd85690786172424a873f202d07a625f81e88b0f0da41518e8483970da40ee81cb0709152643f834d15b5072e326827504ee072a162c2c52409127624e8de90a9219444868343142915ee31591751b81152624e91950fb512762bd8549093a250c4a3831b06322c2c5298ed51bce18b4372449d8af61524328858714a6127400645878ca20c5c5858365221200322bdc5490b0e15ec2d487fb1152442424e83650df33ecc41745a98b521522372c04b0c9a0b048a988a70172062436bc5350d611a661a68351140516a62c385a912861a643168dc31e9e012c1a6890922a6229c05c818908d607d234cc65106a2154a2d4c5a91e5e12742bd8353138512766e181b31e5e18b416085730c9a0764181849d146a14d476e91fa8b53194400691570ab515262a48b4a8a0f194400644e58a6a47ec76e90fc81f706cc07d448f8572379c230c78705b50f4e1e98a6b062624021e9c31106362382125ca9110c60d444fc412794124682021c44b0186010c4f98f96815302a447186f900161b040938581241a26d48df8353110905ee7a782bb05b606ac0d9862d017702ec06c8f3881530f4c36b83d301521c9437c817b04962742128c17d02a905ee1e980a909ca002c0bd825102ee03847ff417b87a602a40bd8251a11e1c620bdc3d301521c9437c863109ca103c24786550f1e1e543408461069e05ec1288a0f0bea3d5c21d83ab1ba5123e855830d173511863c7874f0a860d3c1d589ef05290f4e00590d509c909862328f3882f705ec1a78a0d04ae283a0bdc9a904ae269a074c88106a626c2054c00b01522a2418683131436483449040a98df218c400584e5015209842e283d313a203a43ca87a70caa3dbc0bd83550e320d445c243d38b8a18c49068dc31e9e1d840cc80e707a603a48ee8fd50f4e471c8d783130a0e24621e9ca870626247a130c0a90df218c400584e504c227442e6848f0caa12b40bd871906a2274c506831311920aa46f88a13215610fc39583d282f712b4272817b08c20c343bf90aa88c311845cd448f8a521e3c3ca874f0ece1a0429f8fe50be20b442d48a0c84c318c431682bb241a370c7a78199036a06b406c80e704c2123c32a9101238e2cc48ec831301763ce4175888f1239123e3c786e5091d09866e1862d1be2098421ac4df0cd102a637c8631001613940548799086a1c641a889d30626232415490490cb237c40d881a90d32195425690ab160213b404980db0f251a6621a86990dfa1f823ccc2390dfa46fc7eb826d0fc20a1c0cc9238815302a421a871906a2274c18988c9055241248a28658886b370c7a7878702d714dc1f6806e8153090c318836f0dfa1e648df87e10ba2149c34c865510961d343a78b690eae1de487690d9206215448c990f902d6016421a82eb03d602a43e68dfa909712b4853871d05a20eac14a8b0109de3b5a3f0cb8f15091e662758798891f1e3c399874f163a2cac8b08fb90c1e123a3cec88106a2285a34cc7950d021e3c3a785d1214e1a6487c47998b7e08e4895477f89de21a40bb80e11e46055c36e845f00fa0ef23b2c5cd02c51bf62f192248df32a0c005830d0626285448d82bb24263de44d7835310fd05ee0bd815489cb072427286f900161bf418989010e83483452c46fd86221be237dd22515bd02c615d80b10df5123e7dd848e8df73cfc0958a728df329ac272834d1079139600581c90efe3d3a005c397157e1bec00586f5072e2a2c55f84e5143a0c2c8d6892289cb139438f8be08deb0e5c5718341157d0e5e21586f5061a0e5c2edc93313c90e5e37a83130bb610ac00586f9068e0e5a303c2af1e96181c2e0844e872f1fcc897827b0e820e5a37cc84f0df244bc13d87410df91bd62158b9c8dd317747a545db8856281a2b1c5c10ac5129e28084a68a471704804442b9ef610aa230cddb1b4110ae0e4842b06220c4c5cc8900885729841a08a6a81db0fb42d840d382f23bec828814524f9002e0698abf00160d041a18ae306f62872069c0d301da24cc53289e481db034c503837b0015034e215800b09de034c4aa80ed0686285450d858908c212b40708f5a88c30d8431590e113c22862076c0d30f3a10aa069c00b085603b429184610682034c2568f5a81a7034c1bd8ae081a703b42c080d288c3002c215852301da243423084ad01a73f8c3c7874f08ba49e41d580d288c303b4277848308c21be2291cb75162d10ae0058a6106820d0c535837b13a5034e7ac85428017034c0058331957e0d0c50e42b7855237c2093c30d0b11002e0699119024e24cc1a18a0f142a286c4e986310b120d8415b89a1085637d48708a0d142e17240058a18856f103c855412792da034e0698bb101a61ba40698b9d140e049c1a3834510f2221443f82b7095a2a6425a887d09be140484942b786c218f44d090e110ee220c2718798824f281c55b8ab1157a213c5d6825706a62abc288898481d317343b240d381a62afc1a0834515c626dc093884d01d1049e256817701be0b84093812481d30d144db8a8b06c2) (ReplayFast.packedGroup 6 0x19e60cc84488a1b4674585408d8626023432881cd0856241a046c637011a001c1cb86550f1e1d9c3a7867912b224a47d68839033244fc28646798c6e023400383970caa1e3c33c81c915f119e6328808d0626251c31b8007072e19543c787330f1a0c3447b80c9125219e444b494795ea240c06f8f4f0ca6251a4acc7330192037c18689fd11ee27fa0e4cae522b22ba2046cda30c6e0e5c32a878f0e9e03843288929011a0722494c6510b0e0fec32986ac921b137c38f408d811a3c4a095c12b013523e613f88f8912f27fc4fd808f13f9112622480c290ef173451490e12332272c2f8486d921a22aa41cd1dd0a52226c0cc83ab04d9201e1a6834110711f061a6834b100d1436286876c8e370aec3e0460b896a182a1acc4f106b115662ac871a8e4b0d14392469d89d625f217ac02d0d390a6e2e1829a817f0bd405f450988be1422029c0a100a507d631681f490a7160c86b4217805e085a420c0a521c5206e22e8c16903316fc429431f83ca0c7a136c26d14b62e4a40ac3970856206432682b903b23cbc76a8de71bd2455c17f83030332041c37a881506aa3cc440d863123b12066420881908560dec32888911661206640c884182f6178240cc42b06f6194440c8f7901be05dc44884c9017e047a40cc42b06f617841cb920d1b863d3c40c8199019219543c787331082477444b885d86a626ca420c86d10ee2e8c1a989ba903318d431b897706a6210237ac6f506a60d1442e46f593220d1c40c442b8ca21bd449480f11bd210aa494c6f505763de452c4483a0f2120c49446f58ca23cbc90686f4928f251c4cd83451541251e1a58341130d21ae41d835312e500d601a886a8cf314a433c494394be0d1c41d492b90d60d1c5524929a0f22a8a450cb0515e223dc57e4897912e2e8c450467988ae19e48e8486793360d4c4334865925221941a9899892530d2c1a6880e923f247c4d0832a923f247c54f834710c9247e1a6834110a124361cb888b1342225a482c653035e0aa4751827904f6087c089838483af075c14e821e8e530a74110408d811a1ca2479c19923b9238e2318f388153194405448dd81ce47a483a48d79ace39546ad48bf8b9a1de43d192190be522e68c488b891270c4c45f45e9946e0d0c56340af8bd202ba286c1430a191e8621f87a0902b205442c8353131920561a28347102921b64dc83531125217e4368859069a2a9a2c3c1430b0d206e46b885f068a206a46bc34706a6264a436c341068e21b21e1c3c3244122fe88f89de9173491c00f8a348973039c25c47c18f823d3a454c17d21e11a7e6ce869f121d20860d98f8e8ccf199c402834510412276418835312d1220625a84b1147521de4498ba311391e862e687a090df440c1a8834910dd02de09280b7024504b603e812c8f3342d485647938b86452c27e4461857611847a7477f8f3223722c3c77f0b0d0316062879310d9215642a87e986a20d3c3f448558fd60d4c45a484d855e212e112883584fe0e1a411c333102f3dc416e480d901a0d141a18956901b25c41a789ce8fc31f841a5834112e11f8652f834512e51436603850d1cbe256a3ccc313062223ca333c353068e256224ac5fb092918063008666817302e47ad47898976116c27687890a76024a3c9c353133d1cfe18688e08e2b423c406834f10491a9e38a86a706a620d2395c353069a22ea392c353069e20821cbc0130ca202a41cb873f0e4a1caa39fc5ad072f004c328873f072e2a0c4d7835310fe46fc4bc477f86820d2c4c647618c5a037c069913e8e7f16140098651072e171c39f906514b11cfe45e83530fe51cae00992028e4b004c32880a9072e16b490683d287f70c341fd46fd8ca216b405446e5863228522f0c651072d119e23385e08d4f0b2c1a787148cf711ac26b4671858227aa333c969068a0d4c4f88143106118061a7834306a2263c0a18816839f1a9c0e745ef81ae45fa003c00715ee12c457545e18c9e481a2d6c5730b53486c14190ba8a9322fc56e40c586960d3440a4013818a004c6f485a88027004c06285488b53004c3ed45899ff603022c3c99f068a2a9a2bfc2ab209115ee22b84f50ce2210c7c380c91045157e18b8a3e818b157c062857700262b7418b8a171e5e0a5e6f48a5881e30a5c078834706a6260a2b5c023003a06ea2b4c369225d004e1b480128abf03142accaab0afe246a0e5c17d03951226244834f068622e2055c4c302fa02aa062c0c506d20314009d16f0025141e8c28b4089b70ae476a925905fd02e622e84e10a8e02e426d44e599ca09e45e64489918a0d1445a4483869a2152240c62b08ba189a1cccf550f45073e49484b31255031600985e1018a19342b981dd039d03de27680f7090612041da853a81ef13b422f8da50a760edc24440f1869a0a5a062c0f10c5a0ae406291e10abe3fa2062c57301ee03c406281db07c1031606280f181e20e6418b85ee893b170430043998b5a2402078c01301e20e6224ac6670c0503c60ec857301e247821ccc0130ae617840ec864d039f10842b4856b0c2a432a02ac0e100a903ee22e857a81e3178421040138ca2003432886c101e2082c00940f18ca21b04009849d0b02076432880c50cf5004e328800d0ca21b04009849d0ca2076432682c50ae6162431682b901f61392009c0f10b0e004a078cfc90939)) (q (ReplayFast.packedGroup 6 0x1672036cc37189631746538c9f195a02740364241986631e404e80748307477c48b413b840607c403ccd491aa2352a03acc4518a231d40368c7c80c728e463b40298052196c30f82dd0cc2045492f40298a1a00a4026c4ab08a500a6014803183c20dbc1658821064e1bc43458ec900c601940168031010e241404240318146339c10c8cde805300a432e90d505c900a60268573211217940f0836f059620843af8327010a1bb437586ef0d261a9470d86bd00620b6c76a8dc305c20af412080c9022a042c4f6835b06aa09fc19980990a020f64253835700ea00a2018c6ef0dc61bac352870910421d7c042908903c20dbc1658219041e0e341c38115021e09ec6ef82dd10460afc280898107b201dc28d838f00620fe464c8c9d184631ca018c031013a1bcc39786ed0d2601e409d8c5d0a323152026c36f009a0efc1cd83b90ae642242f281e10596131c3af8327010a1bac37986ef0d4a1cbc35e86e3073a0b6c76a8dc305c2013c5de85030306032408a810b13da084c25c850109be02641aa84a706ae142c09c8c5a873b01343af8085077e0e6c1dc83f1211239ec32b857303c20dbc3168219041e0e341c38115021e09ec1ce8eed1bce137c2808427013a146c223844520e60d5c09d8c5c82b70c9c37586f11c361a2c82c858b19aa33448428cd68133056c19386eb0d4a12e4280809902e9013e1d283868007000c34586f1064d0136026804f05c1146e61c851b187501de6468c59190a01dc61e450d843608b61ca811705c101ee0178cdc8053140425c8029013201ec03c8139045a317462b902d189d14066178c331c4230c226fcca71942169c64244bb9946323c5658caa8973310462f8e211899000e673858b1d7e000a1ddc5cd077502be0578d9b1aea17b46ca44ab9be2408426383951b6e22a21abc87b10f20d5c3a280c91bbd0d5e41e887b10f2213c43f863d08ae14a41ab88be894f2ce44218b2c891b1e042fa4465895a0dec6eb865d1bca0e5430f82dd07e622a4215cb37165612bc5a043fb966e2cac4218b4087e7044c7d342d78c9e12fc08084a6856714ac2ea915b091a153a108c74f0ece3f948dc8a8c80fb038403e41cd9bba14d4534415f8c6618d457d40f187e60fe4678401181e20044543415186ee17ca078c151240603c40088465095607320a8d2030ca210ac0a8920309720b5c0788011072e12ec0e683fb02be29c415984b121610546901801102a229d41a5815f12f50546008920305ae12e4078839702a2073412783fb02be3d3c5388a6d0192115c108415182f213ac06f913f02a2066456485d323b912ee47985c70fc112e607888dd240503c600880f124060044232ca6b02bf19441a683410636057c127920d0d55057e06f88cf02bd03c607881cc87f729bc1a6883e85af18d432886b4849f201c4a141cd8f8221aa0afcf4f0efd03c60a187e080230c440088ade81a7276416b408d887e058c5d290950bea49440af8e14806b11445784011862202340698011015212fc1274011802207340788011011a034c90183fb039a18dc1cb82bb09760c4c16d819909721c6c23284e307ce135c2798035182a143201ac03523b912e632884b88977480c29180d289731cac3554011839a480c04680df097205e400844b9a40644fc0cc83970c6e023406983fb039a194487a91dd0b0d073690180d3039a259c054447d9dda205a0e6c397011a034c90181cd07f618dc1cb865121e611f43568653241a038c29288b888fb47740cc845b9b8617821fdc4ed08f9073632888f31bb6233c31b83130d5a44fc4838903033207321cfc3ab0cf1073625a91dc81d712ec22d839e81a70c4404680d31dd203ac0e684ab07ba0fec25c839710ce21943b780c5075a3f6a255c17901be004677d84bf1dd2140400890ea87f7034c04680eb039a1d8425f80f109be3ba428091310a3e12ac7a740eb862203aa19fc52b0baa470a0e6c0a924062434069c1cd067e034c188803581e21db401a84b51bb2219a19fc31101a602346ed90f2839b480c0e680d306220cfc18983fb096a24ac906890687f70cac9068902867f194407386530d56376435741cd8622034c0e688cf067e12d41898906867f233c0468ddb0626240a0e6c08d1bb6034c32881cd096a2bd2069c31107f6034c19f858701890cfe31b8397067e2194078803523ba182c0cc886701ce3d4219fc637067d034e34a808d07f60e5c32880d310be483435640d38c6e19543c791dd0332034c6e1891e81a712ec069469587f6037c31b8929067f0e5c32a878f0e9e0cfa1fdc397128e0fea242d0c513421a521fdc6370ca207341fd8af5090a27524a3c08d1bb6092a046c311011923ce0bc89e281a7039c94580d28257466c0958024912f28442588a0e9103220451684b3145d023632880eb011a10ae21586ac811b225c075808d0c6e0e5c3288ad505661e3c32a84b10d6b10ac35a42b38e9e0acc7d684570332370c24142b38a521d3c3c28fad05663d7a44bc0eb11ba023431b920311e60e5c1e98a591b4619543c78ad70e66225a479d2031b46023431b8dd9072e03c407386510ca648fc47986ac912f194c90680c917460caa41cc1411749034e294874f0f0a3f9422a8fce811b0234075862d01be44fc06980a888130e6c584407d82f213ac0ab807d103e10242618fe70db9) (ReplayFast.packedGroup 6 0x1d64ba834514c101b600186570b2200c40cc85730c5a0324025811505b206ec1c6818d0bfa01b43348dcb099a189a036c62d0c4e11540368ab1068a26a2036c4750e6e1d4c7d6870d156d00c600182ad1e4206b40da85c32176045492382dd0c4a188c13d88a30f260e3c135840d00530f641d44003800600b4014803100da0b84089838d08fa2d5a036c029000600b401882f916ad013671c83568063000c018821b043a3f32018c00306ae38e4001402d8276143452a40038006109c07a4003800603d401682a3044d00b6014842b005a132407a80030d9e00c400581af104207841b782cb0576372c7a790f11d823fc468682130d161bc418e82ef07ee356a018c1af104207841b782cb05c60c74378868b010a084a016c003005212e4330400381ea000c01884ab1be205f4253802c8063000c76a82e11b8600c41ca800a8063032401483608007129c0148b57000603d40f0836f059600a425383270dde1b8c10c8df10856013420385e5006212ea001c0f503c20dbc16584a7064e1bbc37186eb0d4a08646f881af041e06cc264804d21120e341c38085022a043c13d8ddf0006208c2808077013a179428183d900ea01b40ad8acb05de312207ac25100520b2c26f8891049a094407a90f10a36137c01486cf016d03d601484df04a20cec01484df0a36094421581cb0c9a0ae407f836f05963a4c36784db060603d4654451b89be168a28cd2110241142e3a28b4089bf094426f41cb84a200a416584df0396093676a82e11b8622a42d186cf02c211120e5c1cb04a2137c01486cf0b4609341d3d05f16ad09362f2824c8677179436785a3085609368738d9a8397094426f80290d9e168c05b81ad21e2151412880290d9e168c05b812505b218b432683a71356093419d81cb16610cee6548d2b1b1e364c19d8d8889bf1c9c330425184a2370c0148883068e2aea16fca51077d0946256802904a219441cb84c91f7e05f41d280c9166e0b7c595425180522d5c1288029098e12e632d861f05ba03241b0c9ed06aa0fea128c4a700522d5c4418b37165621742638b41095a16741288745157618ec2bd80c906c2379c54344699bce0ae492c810b0605094632281b50c5a377c15d80d908c214d4234862680bf09cc41a40298052017c12882f905c2038c089806908fa0e1413f822088fb0be417080e317210be61cb865106de0b2c0208db70d7237c459884c91ab635d40f58e39035e0be445c802108fa0e146c0811305d63d3c8f788d688fb356c13d810511ae0bbc68642f98d720dbc16582e31bce235c084827b05f9017e014805f1daa02a20b0c36f02fa045477381071662346c6868ca91a8a05840fe82f91aea1adc7378d6704f2356a17cc38304e636045e98d5a85e737c42224251894e00a20adc31d1caa1bac6238e1718a503d6171827b05f2356c0f888d6817f18b415d86b080bf00a41cb865106de0b2c253805f02fa2cc426480b703c206cc0d7808504261a2c378831d05c622e401081051a1a0bbc1768d5b04fe360205bc17d09922cc4654836f059602dc6ba820302b605a4128810501ea34347499063017d09461b782cb05c603fc92c906311ad056e6ba80a1040605f41b782cb0486056c6ad82930dc61a243778ebf063a340417781071a19056e13f827911f211f4140916708a602bc47f40b782fa13245988ca906de0e0c1388f191b02359c23e8d1b04e6356c0f88e3280bf00a4253805f05460bcc112405f91220944092804b016e048c01484a7072e19441b782cb166232a402f90631d26359c6ad81f11caa0b8c082405f80be0e141b490f080bf090c0148397094e19445988ca904be33d40ad83b907e2017a0adcb3119ea32a40ad8d890d0e1a4c77187711b2a0fc422642518052194426484ad072e0664318825123ba2d2a253c6510b3220542d1449f9a1a02fe6ad82ef11ad00a601480be888f370c0054427854637c209cc367001500a609c8029084d084e654858b19e904e609c80290d82111c71c817d1662132465482130d820e0c1388f1908fa459c55f444780521b04448838d06de00a409c8e391662132465482cb04e611146ad82e303e209c446b42139aea080c491415b9662132467a8ec9195104e609c80bf9daa370c014800a81333894129402d855220840428213043a16640f0836f05960c9c378868b0dde1af476a82db0c46187c6e184450a0a3efc41180bf050602642b8815b0b1638440164445899243c209cc0290272109e0d78417910e0d4c4db43579cba0b8209cc5a3005300a409d81390cb6187c16d82dd019240047e290870cc212ac4f6835506ae17945a88183195e07cc640435786aa03242f28b5103060824116c1f11abd04ee71c822c827300a409d859c80f707f40f88d1d19b634d46998d1102723b3a016c02d00f504ee09d82e1072a27b4141813b05c20e544f684ab05b6187c3118625251a3aac199850309b904ee1ab86450cba04ec20b838913da377c16e847d0c4a188c13982770c8a15c4755870f09b9105e13a813a874b0b7405f811a82770d5c322865d033215cc014838d070e04541aa82dd1bce188c13d827f05064a3475583a50276248448b875d12350e9603183a511c2248448d82f123b10e960f5839d9916324c2d38c82871f0ee47f6841725010d6e13f8ee5003a0a0c24f43578052))) (q (q (ReplayFast.packedGroup 6 0xf440ad40318c5a00c402582d9035601e42aa8561044900c6113855d043d003e078806d06f601dc229800f1ed200c412f804b1c221072018c2a30061003e03b837b00da000c316864b07a2114c0a7815b04be012c16c80b71ca2003a05bc2d9009618b40b488e280ef01b429180b700ee0b6c0cc80a916b22d4c3ba8b4c816f01b429180030c96053c09c80b705ba012c05d818d030e1c4a05bc14f016d02ee31682d9017504e605b82da80db01b4043cf4d000501b60368dd7000501de15d800a80db04e403b82a9010e01b20adc2db01c6462203bc13902c2021c1398076806316840ad803082c3000c09c80870b4609cc26a800b08c201b20adc273038d04e60438139017a04e40a7c00302f6002a09cc0870b4600c441a8c6e821b1684223908701ff31bc01840bd8b32212a05bc5a30ad9021e0018dd70006021c15782ad016e193c05e83830c9e3b54234845881e33d3c00540b7827245ba043c38706d201ee7ee800a80f33384130802480ef15642cf844d015200c4545804d1ab22d4a018c0a91245000e03b803100060b846db8e2280ef037c001407589ea2462026cb59164210fc5a24031800605dc06f807680070dec001402d96a2439a001c04d000600b476a84468007013401881af0cfe086c6db8041000600b46f8815b09922cc403a83b900f20fb445c40799be211340168079001a35d467a8d951b1203c412a89a680eb086c0ad8db71be20104229807b083a0efc1c3853700e901ee1f488b880f314c41c3807584f60a0c2dc40638b7e443a026c031009a013c0268dc31daa002c0268395009a0b8408a803110420b6c138918900060e2414182c8809b00c4001804d1f8216ec41088b90bbe426482a844e809b00c4026884b054600c2026c031035e083c10c8df1009a1664264838d00c60b64083909700db02a420b404d806208641c3804d0cba0d9c172404d800600c44108219071a22e429b83872112045416e862507b209ec02683b917a23b32026c0030a6e0fb41d44031809a00c202fcce50b3d00c602f80030b760dbc036807901c601d476a80ff05b6370c79b803121e20e341c4861f0c460af441184c904e613941e692470ee602140e385590736091403d407580be01b403c80d901c6000c2dd85a90bbe01d2036c00300be16ec03682db05c2188c15e80e3248e177c076406d816e18b47b5808702fa198c031804b01b204342cf85bb0bba01b4163410d8b760ab42fc8074816f16ec05b82db05c20e543118115071a17e413885b2816f12ac3168f6b0b76021c08681150cba186c05b406d80da1812086c62d1ed616ec16e8623016f177c2d885b300da09c430240878b760e3403b8f210bf2012c06c8075a0c6053a02fc05f1daa000c1b782cb05c2370c0718075016e1b040b082f304e6071c22287731f7e0ee40438245104601ea05bc5a300eb017c17080750729024604881e680bf017c001870b06ce3c6202fc17300be043436080b682e70e340b981231dea017c086800304be049402586c1053e0b7c0dd853923e216f4448844d166208348158d2a82e7017c08688910991053e75485b2821b198432d861f05ba01d608a8f6680bf168c3168db91ece017c001859d0a620e1c08a82dd06b609ec2df81b5229a16dc1f4918880bf000c13885a300be0454393405f85ba09cc31182770b7244a42ce4031821a12a40a7871e8007000c018807500be056e6db8e391be20e1c141860680eb00c403a8ed505b6370c30f865b001503fe16d80791b86187c32d82cb02c215648b7827f013b0a0c210407b9a4e346467786a3193501d6001803100f2213403a407985ba187c32d807702fa13240314077874a0e2203ac00322de000c0188075022a19840be81070096032416585a904f60e0c598836f1d2631bc24f8397128224c43a2893a80eb3ec4001406d880a113a018c003006236d402fc2e1007e044c79880688063000c0188fc1055e165c2648063009e00c40d781990006165c89783551f822cc42c985730192105c1fd863123ba37d42ea8b46806300c403b8df10992017c031cde70a31017e01880771be21324598838706aa032413f815a8063000c31684ab0b2200c476a82db1b860b841ca86250c3e0afc15e80e3022a27b4085818f004a3c841c683330bfe02141ec83550192060c281805f0a4a0ee202fc05f03e2079462182ef00e9017e03d8240806312ac018846500be0e341c3835500da018c064804b022a3a4c09d892f1272210c49f406d813a000a02fc03100060ab402f80639bbe1bd202fc4ab0062032459b850b165500c60018591095618b401884ad0cba017c30f82dd0192012c07f838d070e0d5403681bb05be418c712802307ae060c141859100c605cc03c86050b8207ac0f88c87191a32246498c3507f2153458d417383d607c41ce406380c601e4808860480f305cc758406380c6080c03c4173880a0fba036c3870c5a01b207fc4ad1bca43c41c1916e8063000c25580311bca197402f861f05ba0324025809d21e2418c08380ff070e0d540adc183027704ec0f581f1191d04ee63d82031a9903fe1c18f1900ea03d607a82ef05d6342207aca671aa5027631690bb00db170c156827b050609ac8a681731e2d00c60018591095600c40b4806d1bbe0b747728625003a04cc2818ac109b901de001827522dd) (ReplayFast.packedGroup 6 0xa5618c80131daa215c52588a7019a08a450c91cd0b9a1d9c13b877903ee43e2130c01306761a9c16c8365058210fc7a1841d09ea12cc6e6404982de02f40098ed5009e102c14a88550c160e4c1a883ef05a220041308049087e3f543ff43939daa215414a87eb11b223341a388c5114e01241148a19065b4734885876482df02f40098ed5009e102c019833b06ca0b04848885502de0c643188f43083a0b6427a879a852b23441a887f8844f288c18c892481a7149c3a88759220e298a05ec04f08b60972046c5bb04f647ca027c04f052a01de1a8887e80c722941a88a44809f01dc031804f095a034c0549157017901de1818651009e1664039c2a9044e088477b832c80c7034c31580630ae60e5c2c080770841018e06981e108160dbc7f187950f1a1a045b4806306860d441a7887d00e602341c9888d0f6a1ecc42888770092222a1c9c36f06a20d3c046834303c20e744428fe30f2e1d243c68b690f2a1a043c787210c621d94035866d174a173c3dd8392873b0aa47f187970e921e345b487950d021e3c390863103c20dbc210904900d619b45d285cf0f620e4e1ed8e0a811b3f8c3cb87490f2a1a0405d86a70f5a1ebc046880e80e7034c0f7806306a20d3c05d84270e69018e7f1878d16d21e5434080d3017607841b7839d00c60b243e387c914560fcc121887700922862031c39d1fc61e5c3a4878d16d21e54340878f0e4218c405d81e108160dbc181824305520e942d284212092018c42b8073174a173c21f866d07fa1004052829307260f9434b86e0873b034c0f7830381761c5212bc5bb04ad0abe2dd8a1704af164c37440d381a6095c14a80130da10a5605d8a1484af034c205865108de034c02780bb0816095c1a8847b079a222415490491fc638c41ce425781a6013c20580bb148a294c512882f14623f8c14a830281a7013c06980130151034e157830d0816034c3288b310416471a069c2af0816013c05d81e106de095c154834306a221f412186311fc61e543c6868116d2034c44688510f6a1ecc824887710d9034e3cb87490f2a1a043c780d311321ee43db808c84af0d441a786a705ca095c40742af809e02ec86380bb009e194420590ab0c6202ec20583a903c20dbc7f184390f1e1e543c6840d0e9e1d9c3408b6904860aa48248a19077e3c543e38876809f02ec157871509523bdc027442181761082205c42b02fa102c8488ed5088a0c641f7444582fa42442ed44398caa1e3c85c915907e510ae20582b702fa424476a833a881b10341724427a2660cea210c6a72462152a20fd17b22a910764b183531055105e1e690ae8823055450c440d84ae0b22205c0a9054e37c203cc45d00f110160108466880718ec2bd43fb8c521b221fcc63b08710fde24380510b110ea61d48a2a87e7209c1a389e687df0d441a187ee835f0eac0604049809206bc39643e786ca42ea069c74f01a50f361a8834310b10f0690d85dd11a90e963a78a191fca14a43b383a514350efe36383a90eca28ba1d4ca4b0c1628da1d2c5cd0db50e7645288ad0eca22aa069c3ad01a50e6e8f6867a86c319543c7878d0ece2da41b0438f9b460c5c58043878a761cb21c1c4e703290dee86f8a1886c343043cc867110dd057e31a86330abe057a1adc65122a1048608084bf02410d5e003831b039d0cce22e84e106650b1e22e84e1058e1202092c4ef1bd5046e0928c0102350cee333872506a2175a199c81b001d0c7620589d686071e5c3a4878f0e6612d441c89f485e7224c17942f98822239c468425d84ba0c6439f42f391de0c3446c42d985b220b2172c2e506a22042172c96106a620a2164c2c9104d0b661a982d885bf28641a88cf685b30d444b242c986a60d444af42c7977a003a146c67d0b15059669c8317112d012640c804902c9095612a828c857f0c0c0858de6857b18d44e441f588d607d2144c5310e0509561448b1505120952151c0bb0e150a3e06c80e3004909de5bc8fac84c31fec3fc87f70c161fd212ac28b134909462e182a104f6453413584130c0909362d982790e0509064978945124e252c2488938844b02ec0ef9087250d084e14788ba8423369483a41b3836621d41a38aac841b22ac2e688ac83cf140c79d41e588d60f9c2818b0881db177c07641cb82120bf20ddcb8116e212bc5c541b3869a0d0443041af903201140b241ab8caa1e3c3a791dd14c62d3a0c7c6550f1e1ccc3a791dd14c62dfc5ae913516dd03b675480ed0049060e7239235111d05ee59684b1167105ce57383ad15dd05a63288b3082c3149c2a8415b8876084205ec3c1017102de05b89a5016e02f20a7c3eb079904e65cf85f2821b13cc2e4852c81ff0eb48828fb881e3100c1e040bb817646fc05d88cf000620da05ec34d103902ee00187410006281a05bc353069621d2043cd7f1ac6169c6c1407b8022293203cc02109c20fb42a34077855e12547b5406d8c72107a007c50309b1000e00780031daa0fcc6f34003801e01b471c800f00da000c10d900701e2003c1f9806d8006375c223400f80da37a4007406d801e3de400182bb1bae002a007c00f1be201b41c18f6680db3efc007403386d242ea007c0031bae021c00740318dfe00cc430400f80f60a9c0078031017a0432018c0f1000601dc007806d009600c41e887870b463a4c07f406d8006)) (q (ReplayFast.packedGroup 6 0x21a488784c900d606a42f781d783ca0092021c14b079a02ec328825b02ca0a340eb82ab0085075e328814b079a096c05d8165043a004c2cc864d03b23f8c3c783c10e9e075c05d819904323eb47eb8a19062e0d0c1198aa8851b096c10e808307e2078412184c916ce2f0c1468bae843b087410d80c284b71714278912082970f3403f83cd0176004c0a5864d03b2096c03e81651fc61e3c3a78733073e150c29e8fe50c1e0ea41f941118e9e004c05d839f0a8606647f283b902ca07641fb9113043e4124088810914320b5467d439f82ca21cc8ac839e87ef02ec88c43f394320c5c16a847715e1096e0a5825b07df004c05d838f1fc61e345b4878f223221cc884915906aa2c8c72c8b24873f23943df425b829602ec1c781d90c9a0f3400980e109de0e7c1d483e5043e3f8c76f878f04b6098c3a783f70756150c7f282d114310f960ec806701c23d6c0889097093645cc281840922f10e7e0098199035206c406083ab2282150a0a5c3cd0ca216641f2814b03aa063e2e183e909d63ca409680bb0556004c0c7839f0332187413443e98c322dda1cfc16502be06aa0c7c4eb0b863ca41628f6b1d52186404682fe829702ec1f28013029605940af8873073e26843df8b2b031e0b441b884cf1be9052e32883e5099202ec0b2859902be004c43989a1029615fc4f4414b87ca19442cc82ab0176057c1e6801304360fa4160865902963cfa1f4c16510e626844f443e5879a19442cc82ab09a213bc41981d507bb02ec1c780e102be004c84691dd113606641d5821f22f21b74088849a875316fc1d443cd81020aa491d43c18b8a0ea62f18288873f195444d878f14320dec399831708e62bc21cbc28321c90e4e2e284ed22410dce315845d0a4a0e8c29d8a94810302ec1254051810203941db805080530ed41f48028852b0e3c024819902be19543c7874f05290cb61968317149629042288a36865b2c1c579845115fd05be3ca86810f1e1d3c577816f15e50c762e8837d06e243e46e790d8855f28dc519816f94c60e7c805408f82be004c00386550f2e1d243c68b690f2a1a043c787330752023c0b789a1144246d4513416f8752287c4fe89ad02dd072605d815f0026001c32a878d16d21e3c399831703920abc1698ba2855f2bbc57982af15d50bce16882f285f3291c51f8a33106213d41b988f685e71ccc3a78a630a7e183c1a882d308ea2252157d1b504b90a56531886e8527057c2428007800e0c5c4404189831206fa0f7c00303de01740bb8f210151056e2e68f6f0776056c3d141ef80ba05dc0f7425d9fc61e54340875b0f1e1d3c318852714c6402c8c990ff0ba215442a784cb1c7e14520f7c0a91e6226fc24483131019073e1d882930dce1c1a06ec0e1024a106422e904080ff0aa4711406b81ba01fa004c1cf06322202000d095174a173c035876509f602941498dfb0dc2000400486970f160f941fe416f8752173c50f408f947628bc0478a2280bb017414a825d00bb000c02e86fd00ba16142bb816f061a02a41cb82af119105be02e8581072e0dbc2bb858502de0d4c4ba415589463faa02ec1ef0bc20554179801100ba3d82179c1550176097600885e103de0b243b6415583de055476280a880c33b1431585bd086a114c03041558bc20ca41e0832d04ba000c0aa428f83d6223a0aac36f05e60c740aa82f9096a0a8c1478a1885473f8c3ca86810f1e1d9c31891dd0b9a28a48e685f103ee2e7a0aac17d08220554147c30d07b909761e085e103de0e4c02ec25d1b863d3c151856b00ba0a3a18ec31d061a12da1c9c1ef077e1782196c5e103de138c2e085230cd214741e6832d05f20e4c189830d11910e4e25a863107ba47740cc82d10726276c46143dd91da28621e6c4e30b8219a430b880922dd0f062f0906501510efe1648714865b138c225832d02fa396c2e48521095a1992086cdf5021a1e7a1d2c44b224a12721cec5df0b69018622e80611ba50e4e11984fc865b112c8b642c987d601bc40586211011097611c88031e3507be0f7825d052b02ec1e94261869a1ff212ec00303dd095e53185670e9907be12b830d03de29ea12bca0d03df07bc18b917d03df07bc2bb825d061a29ac02480a9061a0e5c2b985a90372095c542425d93f207bc2c28577072e0124328825d055e431a12ec5730aa60f040dc41ff9d5e49220f7d2010e320d44024871903de28640ff82c904ba06647d6874d16d21d8c1308a170e2a0a5405442c98c6201240cc85af23b907fe02481991f5a1d3c31888bf03fd0a562c985a884c321c492183dd09e612920f7c71906a22244130871503de02a2130c261096e182c17c42618092066414a8261148e182c51942958ca2298c3a9879521563f8a130c257015107fe84781ff056e0bca0b7c16f0fd9089e27a8dcc82df20ec4238257109102f6874892c809f07448f04049809e3b54024824a809f0124027845b1ec1013e02480bb24050126205804f009202f476a847b00c6105c01980cd06ca0b047a1816f063228945298a190f4228f20b7c8d306a21fea024c04f081602f476a801302de0124113826106320b244138a2b068e279c1b282c1019a3d0c50c8a210b9a463a130c8cb06a21fd2024c16f017a004c76a840b00920c6413082950726229c066822914320cb450d4393817a012476a83190bb5) (ReplayFast.packedGroup 6 0x19e4b5806101c2376c033808f0e5a3abc93084ef0b3204b4281839a80cf376c0708f5b09de18ac0ec83e5043e09d433482fd021e098c0ab406180c200b4277862b01ba19a2030c02d024a02247ce801b003a0e1a016c0bb024d002605d8f32800f00b4001802d0012001c07d817d21220cea024c0ab098605f48488f6d01e202e2004c06701f60124003802d00c2040c004406181f6001c016810300ce03ec024800700260184318885505ca0c644b1880512ca43a40a0870480c3019c07d8049005a0dbc00380130c623f8c1a7878f0f1a21541728353083a0b643a7873b1f8e43a427a8dcd0f220ebc05680a707b61aea024c00701a203ec0338049018e2c02024c0fb000e019c0dc8049005a0184063c3190fd101860098fe30f1e1d9c19d88a7018e0184762822901860442033c02d00ce04040764067820203ec016800700ce040e2a0833a80cf004c7f187970e921e345b4878f0ece1d3c003833b22ae0b040338a6313d6066402483bf05bd040607d802d000e034408084ad00263db41d5833322ae229c11481030092018455c85070baa446a080c0131fc61e3c3b3800701a203ec01681010676455c89988a70452040c02480610223286452b91c8820745d40c4410180263f8c3c68b6906de001c1a7833b0652455c89988a70d4e0a8c0808061047e01248ba81be8203271c4e091b5137903ee0168007232a2552076c20b02d103ae05d8304809f0b0c02740d181a200d43c482c303b64782068cddb16ca193c07d8048818718ac22e83730186412c1d1853a818718ac22e837302060b040e6402d800e0a5c016409d8b7647ca016c127000f0274003862d01a2051400180070026379c76a81ad1e9a18b4025809d01b2034407584e90b8a030c0cc81f50c6200b48ee8b4f02aa2d52016c6510c6234e40bd83a7005a056c7d683771fa103ae27489e081a3001c0018013000e379c76a81ad1e9a03646f480c3013a0664025890d03ea02ec31880d10caa1e3c3a7854305f609140aa831b02e5034605d8d3902f60c6c18e82608187027446e8006813b001c00180070a2202740038de71daa06b406c804b03ea004c00380bb1daa06646f380e70c6203247a6835723ba1a0c080409d800e379c07380d91daa012c754848f057218b48dd8de90192004c1f6806f01d5020614f8df0800f046c00340678e660bcc17c405583a206a411040438c1a4592003d16b000e07640218055228e02748f04055800e19340ec82c500860154125817900fa019c035853523f63aac7088b9280cf001c02a824b00fa05940098fe3053a04443c74055800e19340ec82c50086004c328808100ce015426483fb16cd0156326812922f2015406881d280cf0204003804307de19340ec82c50252038427791791d5e019c1f2822280cf18ac2c78a8f1bc5001e00382d722d6001c03385c30086004c15586030b9203b42688165031e070c06140ed800e010c03382ab0ac6057c00980ed02ca1212076c0070086019c1558563009206c40d485c30c060a0c5b181d503960842033d16b000e092c0af8043002601f40b28fe30f1e1e543a7875b0d02019c0cc8a0b0a9217440b083cf21f1019e50590a70a9101460d88050800f45ac033800701da0aac090821d1fad048600380671bb603b4009863106b619543c7874f10e615247fe81aa81db001c0338ddb06b6122c0098a0b04ba1522033c06722d5030e2a486310e023f8a047c1d50e51019e003879903aa47e201ac4ed0329001e8b5815f00261944033800701da023c2e182ab0242020c061819902963f8c8ee837b14320c5c01a90d282970aac0a5412180ce001c02180130ca23f8c3c784c907720e7c6c4408f81da019c003815f002619543c787950e9e1a0404785c501060cb40908f5707563e5c224843b033217d4853837d02de4774587416f81063f7a090c7950d021e3c3a7816f062e0aba047c1c9011d03b6033800702be004c1b0806700260a4c164879880cf057c009806701c213bc09082ab025a0e3c32a878f0e9e03b484683dd1fca07440d740ed80ce048415580ed029708d47eb40ed80ce048409685c301c21cb4757926101d90486277862b02be004c1c786550f1e1e543a787670d02278484685291f5a3f940cc83ab04da15245058fd910e5019e009839305290146033805082370a7c91d40438086379c06c82b905b606b4025862d0236193436b410191420c6c120404380860404019916a82371944021859e8203010c32885a281d70cac87484828087010c07581010556164c2e18651097e1014090838302360124134827d0749048625f817907d2116410a91e08237170c05d81b1041e086c8f0812107d203ba080c6510b3203ac0f4804281d703ac105804281d7010c0a58101055603ac328828d041e046c0f28fd6851b1714134821d83aa079613d91468237193c05d820f04360b1483d817f0235040602181010176052c328859903b2425c889861916ce1e62075c14b008613b407584f71e6a06541da83b70aba45cc837414b8176052c021801303ca164c10e8873035702ec1ad8631134206ac1688a0e835702ec88c857f0355087605d820f043347e488c41e580860404328859903b2444c1fb414b8296376c021414b808602ec024820f23f21e62021c3cd0ca2052c2e28083043a010c1548e3d02ee)))) (q (q (q (ReplayFast.packedGroup 6 0x13e00180398086001c50e807d007202040038043018600e60218007143a00240218039000e013c4914039800e010c01c80090d8216b494c407d80fa013e021800701c100e60038043143a0024021804f140202e406e83f5018e0b0407680e5012600e2076c74d05a23eb2072cb691cb20d547fc40dd8172037407282c1025e3cfa072c04f018f010c06340b9809e02e2070c31515c5037600380431e66013e0278043000e037401980e12275037602780dd01c30a9c71140dd8086001c08d80ec809f001c02780431439013e0278043000e2922063c007222d013e027817721220d0c0218007157d02e602180b8809f010c02780b880fb010c00380091245013e03e8043000e0b441a8804f1166229c066822901ba22c203ec0430012001c0dc80c714ba236c4b7828b033e03940708043000e465403e40e58086001c89d80c78086001c00481b916c20394021800701e604d4063807c81e7001c02180eda0ee1da2070c2b101c10396158825501c3168c69e4043a042010a037c64900de1972021c6490086197206ec5cd04ed010e0218de70c9201be085806e81b7210c1bc881280df0ae470283008087010c06e85c300de18a4561824a80df010c01980dc8087375c34d80dd0012036c02180ed01ca03cc070806f14220c5456b406f8c9218a4078863b09ea27e40d091db15be14c488c82c10472062c03740f381ca283c18a8ad481cb002407980e481f712bc48b40f3922e03c448040e580122452021c69b01ba010c06e80e5053e388a021c0f301f6010c50d81011671010e6f284ad200215cc32480ab020628444f28745126603240bb8043103e457a07dc6491bca02ac07d85e8820704041a8834310f64654559410185a61d1207dca0f03422c8c31d84f523b60d0c59580cd156103ce0048915122e1d1416988c881e30dc447e40d38b0618e42e880d30ef617cc0fb828e80873d5c0788a19008622fa078c6290b7e2b0a06ec0dd0c92197415c864901d60afa06ec0dd024d03b648c8ad9062a284a070ca1b062a2b8206ec0dd06d23e8a06ec0dd21220382072c87d06a2284a070c0030675037606e836922dd037600490010b3a0da46f2810f03ba0bf206dd0010012167206ac5d504ae262413b40d18aea298c2e8874d0e9e2da43bc90ed0be217cc27d921c818f001c1a79195103902b6531816105aa0c7a053c2c30159002605d80070012408405382b7018705f4848807c814f001c05d800920422922049c36b1e8500be7de91b08013002401780931bca192405380ab85820d9409b9090814f024c70180a7017602ac6e3807f06aa152c2ed82d106860d44723885a815702ec4aa4093814e001c055809307ce03342a08599001a17941f184c91662366a055c0bb000e25fa053c00722ae4224049c0bb066101f603e896f068a27da03ec34f06862652035c17700d500d622683b9099200d2017c007017600bc7018a48806f0e64297402f806e0eac01780bb024e43bc125406789ea0f52026cb810376019a01bc04d006d019e27a837480c315d459f40498e9a1d3c5b487790ba2012201bc00701762922017c009017600dc324806105f608bc01791190582019c1d68ad306922832033ca0f05a2060a030c037009b02ec117804d1bae01842ba871d0e9a1d3c5b4877900ce29dc56c406791f60df48da8ad680c32b741a48a16809b02ec5708349143501260a890d8806f113400483b90176001c3f8804d006e076410c84c91662361201bc599001a361a01ac7f1166201346c2402f96360eb45944009805e002420780488013001c0178009204202ec03e90f68013001c004802e806331846968d1f19b218246944009a0420022017c0ab0ad200c4055869b000e0784171836f064a1bc43458061006a0aa401b8067005217941f1800d0b32015407b811708fe04546578d8b1a5e00bc82c40678d36455c05d804f8d1e2afa01bc69b006e029c06d80e50c9a455c0278535058d00de06380cd00f100d603083028063001c0558061006e00d4055869b000e0784171836f064a1bc434586eb0d4a018401882a900ce14240288093001a16642f283e300aa340c6bc80f7004a413c07e8caf1a1e04640798d2e812719340ec82c5018500c600380ab0d3600d40f082e306de0c94376869700c202ec06883f109da14240498031001a16642f283e307ae3644396842f07563d8c16f40318d36455c01840d1806a02ac030800700cf1a6c053864d03b2455c16284e10fa604cc03340358156001c0308035006f44cc0684035806a13b42848093006e01448b980ad1b4a079a01bc03500c216f427683eb08a6106a01ac0ab00c200d415482430d36001c0f082e306de0c94378868b0dde1b8c226804d006e00342cc8cff1ae2413c6528ef70b1a33ca01bc64d03b2082c1d4403581561a6c0308007009a11340f082e306de0c943768e0f08da02ec3e9872d03fe00d4006859919fe350c83b82d3006e035201ac64d22ae14c41634029806a17ac063845f0051029e2f2844d001a16641f180a681a31a6c5d840c781b6039429d858f22e6065a05cc00721ed02b60d481968157018405d80070d3643da047c50320c1013e02784f707a214ea033c45d001d0186030825b00c2023c03340a7809a3662047c0e109de06c40d480c11b4a3c8c9308ddb0c5609940ab85170735) (ReplayFast.packedGroup 6 0x26d203cc00115120d7457083551b8e2484001830b143501ce0008a8900ab01541848a1a80ab02ec001892115c200041878a8880a3175412b404f80a2013c50840519666015459a800100a229fc48b830d06122cec56b806b167201be168877480d72ee42cb8f3102322132032c5970b51018e2df928f04f20a2202ac04f1422015448b800114fe0c348448b3a80ab013c508805180020c2c53f404f800202ec48b800315ae0c3c53f4043808600de000803680870c64000873e807300044e940379516248c1858a1c806b0004478403383e608246384029813e0192012c1e32065004e30c833c801b09d478c4007923624844708901123a0d747234001800e3d34000400780020094003800d00521c8c0278de90066004c01a4033800e000405d800d004a00a439180e71bd2032401b40298002013c06c802501c614d432682b9017618b4014848f006600e42d191b28073077401240338002013c012864d057202ec3168033212e042c6dc865e80670094000804f001a3b54326865d0d72001c81080e71bd212b408586b306aa00cc43f8b27166605c459e403395f22bb42018b028053001c00080bb009e039c06480290066003415880250572168c0758039212d00a6000804f004a193415c80430052425a021c0eb000100960008de9004900e60848c6e8053042c32e4025800202ec0068025008600a40288de70192243401c4051800e003406240339292004c0194039800e014402a8013007101565be8b0d16da036c5c44051921224d449e80db1259013e6f3800080870004012800d0176001c2be8de70192039c01bc033006e00e618d8af921d22bb201bc007006b22bc1a68b0c806724d405e894880532d940004025800201bc6f3400d800600060038001001a4084014400d801a00040038dd700510036000800700860094006800100fa001c01480070c5237546f284ad1f460d545b38b3d16661c441fc40258002001c021800d000201f400380250053024c5a64025a00210942ce400d8002001c049804f000e000405580428013138c4e640018012001c0008e030ab5002603e8033000300940048001097a0032012c001056e01f2000c025000e1f6c0128007001200a46ed8035026a004c0f0807d0a822d2c328846f000229141a18ad0800301541b782431fc637343cb84f909f61d242898fe30f2a1a0400085f50fc61f947054035804a01f4003802900a21f6a014c025000e00a401b4001887e18c432a8dcd0f1e1e543cb84f90e421a043a48000804b001c5a68dd70013001c0048e030ab60024019807c801f18e41e5400d800e156a004c009007201f2004c00f000e0b8c0068009004a2e1c5bd87e716b62e5c33b8b6b002618c432a84570ce6463c3c78dcd0f220af4216873308820f6c05986a8804b0024006800f000e2cc401a801316662cf402a82268013001c5a580071666001c59e807d004a01fc006800f001216548c684ad00c5002627a8007001e01540068b47164e12bc0044025801a00a401240638c76001c27a805507f2143c1aa874722120ffc39e83c31589015621f8b188053001c03e8dc706ca105a006c07d001a1a6c003807f0ab50036003869b0ab6001c5a5807d001e1a6c006864d03b2455c1628133011d003615480070b3200340398055036200a42568b47159e13cc03140298b321134003808f00d600a42f280ae80d713840668c1b00f20ef406040638ba243b43d38681167a058c58c4039800e00e2007c00700fa003c01cc2b72042156a01bc6990df1003e0038b4b000e01f40078039006e156a01cc0830b8a05dc035910f103e06a406b81d6806f001c5998007167a01f4007805112d608bc1f880070c762b6c50a87df0fba2d1c59385d1236a12bc22b80db006e1e8c06580cf059e00e2028c0830b8a0aa470c9114801f001c007855b001e1a6c012c007167a2ccc56d8b2720e2036a007c07d000e02ac012805100c6455c32681d9058a04cc271800f06d24282031c4c91662166400685e51b36018c1f1808106a20832028c007019a105a012c07d01560094028864d03b2455c162837280a3001c154859900aa03dc5a58029969a12b42f2800d0b3208c432a878d16d22d1c87f8355070a0f6408785d121da3644687849316650096012864d03b20f02012c0a701ee12b402885c5000e00340148509004a03f40a791fd06aa04345a640ab800e19246f280ab082d024e372891a8103294c51e90b3149d01f600392971429013e0038b4c809b138c1f585468087246c5ca8ada80730ecc3c240098a1e3e14876400780723d3401c80070012379c24780d901c6008c0fa4009800e00e400480810ad60ae407583e1031a19341cb82fe800f00e402680b7121a010c00380390012013c04080b7012617941f1859b0afa248c05c86b904e632bc101807c817317941f18d5f045a07ac6578db700f9024e2478de902d606ca026c0391e9a00e405b8ed5035a06d46f380930072379c064804f00860024003804d01ce02e42bc893716222e2c06d8b70809b00e405b8ed50332379c0648043009e0ae40038de9091e039c0d9816b01863eb43a6875516d21d2406a8b11009a2e2a061cb7317062c4c06d8b8c816f010c0278007007237a405b40b99282244449880db1275024e06c81f480fb179403e40819daa00e203ec3e31af1)) (q (ReplayFast.packedGroup 6 0x1ec32e86450502077c6c1823700fa493c4a8405f80ba39b4041805e810f094c03d408384f2469a03dc8b5116e0c2445d405f8042101c0ef40478106008602e827911e209fc78c8e6d00f6061c84382730d720a042a28d6b192a360c0508047036a4a3c923801112a6008404385d908f20e846bd8ef91af9011e02e827911e209fc78c8e6d00f609cc6b58d6300be092467580471d2501ee478913f00ba09e413f8f191cda09cc8c5805f04ce3a8c0f682e080bf084c460405d84e609e404788f104fe3c6402f908700ba07f40fb809480bf09e404788f104fe3c64049809503ee081402e86b9013e3254654805f00f50176478805d0d59027e13c808f11e209fc78c86b90502325452680110d3e4a3c1458c0c80bb44fc6a0805d1499025613c88f104fe3c646478d6b0d72293489f805d0d59024e13c808f11e209fc78c8203041235d46b08d6b0502155c5268d7706360c4c008866b14be16e46b9832f09a63452047c273011e080c0fe80831a75023e04784071d2a077a047cc8f03ee319c041c407210d01b60368a0e81030004187895680ff01fc0408caf03f2351a040c20703f631aa03fcd791926080469f407d8ba217344a54079882a025404440779cce210436f40738ade10ba037c23304d5019e7b787a70d0243748ec81390775018e185806180022a2a024cf1d050602c201dc35d11c1005600083d2800b10dc2a687d7208a0054002823d079100be4a6802f033a2d844b7402f929206744e2402580ba2d8408e401786960d3c535800313a5003e00080a9001e005c003800300860d441a7888700fe26da00bc00f000e000c00080a91439003e0038003000201540308573001e274c00b8645080e12b431e8dd71bde3f0c0278a0f1426115c27a802f004a1dec3bb873d16d2125c1768e58805f000c00090891192375c02786451f86284c27a89d30c7a285414381f70516476c4ae8a190bf6018a012c5cf0be628342e485cd143214c42de824c802f001c007806100aa1674001800113a6285c32085730ca20dbc0f08a150ba200bc3a687770e3a429c2f9803b050e375c7118327009e209437686c51be2284c0b191b500ce0ec43d2874502821d640568f88801f003c6eb804e801f001c0079089080e131c2628017020201b200bc00115020c2c48c400f80aa00940038003002e003c594896b0f39003e282800e802f01840128505000e015400b8573009201bc0078b2680df25ac03b404986de149c18582b509ea17440178067009237443a6877708ae10fc221871d214e17cc0d181a5039d009602a800700c2005c1858025167e247415b840f01d1009602a800700c2005c32185d1000e01842b9805500de19bc1aa8351071205f4012406f8f4e1a041a885f3050e37c41c6802582ee21f200bc57300021f2c3e68a85004a005c5414025a1da46d42798a8102fa131c3ea40178ba2149c31f87a30f4a1e9c3a787590d02429c81885510be60b340cd81a5078a00943c280170d990186003865b0c8e013c3178661095a3f14001800100aa465c4c5806113a6285c5078a130ba2115c27a91b506721e8c17487850a4e2852036c00114fa0c2c48a4061800e465c7e2805500c22c9c0378b2880c3262c32d8647009e3f14007c00f02022cf2007c457000204045408061167e0ad42938048800f000402a8007001e01cc03680790fa21f3c535830b13162b6456d9007009e092c88c8127069e0b44169843101a22b5456e87310b92173437d40798692003a039c001225a0004535830d15c501b62b9800f00020d24535830b1202165456d8add005e1d3416890a6805f174431e8b690eae00bc86c40498ba218f43b586110f4a0bac86c402f85d60582007c00113f21f0c3e289d3061e0c444648a1d06ba18f450a80730ae6165450b85d1205e149c723806d0092402c01787a50f4e1eac007803b0eb21a0417382ef0302069c81885f30ed61b0c1c8842907020a44384874b0cea0f1c27f80b502d901ce00089d3061e23241888a1d06ba262c5098073098a130403c8a0e80e736f47938a17009e174429385751c8e13d417b800f03320f3a003c001000e02ec1e98a8b14d623840398a8100aa2a0c069807d080e2a1203ec001098a130403c8a7c80e7000400380bb07a601f45454007800202ec1e98073061e248c003891900fb131c7e180830cc1001e039830f017601f400080070332370c1a088f480fb02ec00083d300e60c3c49186450cba02ec26284c1122a01e6078804e80e7000405d83d300aa24045718adb01a6160c31e8add0c8a3f0c56c8079132e0a2c03985cd15be197425684c1009e13d4246843f15a616f41a9889e80f3000405d83d315c601544808adb01a62b7403c81ad036a491c03e8533036a06b432280be80fb02ec480800101a62b7403c81990c7a160c46391d915be000405d83d315c619146eb85e300c501e66e1913f140d01ce05d8901048600041e98ae3237a1ddc5b4866f118e378452c4055800201cc5448a1b00aa000c570407380e62d6400086d480e702045a180791696023c4428dd7009e39643d1873300e62c7c8eb807c80e7023c442862900e62b840018a1b06b20d0c55e408181022214047c07315c2000c1a88a1a810719142ce408180022a24207805515c101f64b58b2c80f30004544835d15c2000c50d8079069e) (ReplayFast.packedGroup 6 0xec7d18900808300d402a80310026000c48092410b860d2c45e40358bce003a019cdd7002500c601888c906a21fca018c0030fe60d3448040138026000c02188c8805f00cc64b81f11aa900a60158029142900ae0008a830176000c48d830f15b500a60008a83001e0c24186830b15b62d34035891a804f0aec45180491e36177c12840258af23ea4422833e803b0a840374013802a248a008d15b24660f7a002c0050026004427185c11e82064c00e8367006900763348619066d004e2e083eb0739004615285c1002248b430140118b820014271912b000a007400980110049004e2e080290026138c02085ff0bee0dac1424013825e004c78840258052165c27185c11e823cca00ec00509c617047a0813d09a6004c334400589c6170400283eb0062134c334862d027900162e084e30cd200a42e084e307e2185c316862b1e123df426b8131066a001481d842308962f8c13c827104fa180c281848b003a179c0f085931b5e00945f48c0f18162fdc604818100e64112012c02517fe2eec5fe8be7085e1a4481a4025804a009c2e58bbe804f060401386cd0dc241143658bc6804f1a5c349842f206a2f02012cbf517de2fb421b8716803b122c30a86130c3218a4316859f224e3ae424c8307003a2f240158bf0803b00bc012841e800b185c784833509c6135c7be80290cfe01142258085029209e4138827d003a009c281800522de05fa002c48b0b82180c1c58047214600145f28bdd17b62f5c5ef8f4917b1011e314862d006900162f381e12146011c6078ba717ee00146044047808e304c5d58c2518422ff40ae80710866014a023c0a50096011c5d0821717dd012e5d48c1f183230445fd843700e205740294047814a011c61482171765011e02c8f49086e2ffc5fc807100ed011630b8f7d0052138c020c5c1083500a62e084e30cd214441648ec50052064c11982a10c3213cc2e0833706aa0a0c30286030876112c1b583670082164c4784041a26e00445a9863920062a5a018d15d0cd100a601484e309ae185c2e0866880530b24288813c80431734033401f82a608ac03c400781be001c010801f008239b46a98029192a044c084804701ea34243f680d90266345c7d28e2b04b2358a014c0070042007c0208e6d1aa6015c0188d6b0142012c6488d2511be1ef407a82f11dea345c0ac80290d0a1a2c346874b0d7e1b9c0ba829909f210f48014031803e001c0108031020e03d4127403180b6001c010801f008239b46a982cb1a4a014401886510d56048c77a8fa48063010400f8e6d000e0b2c0108d531a4a0144675858b0d161bc401880f5064500c677a80450061014612f877d1a82090c04882f4809702840838ee71a123a7468b4047800e00840898109192203d446f4041803e001c0108e5d118e354c0f88c948063001c3558a4d1f49007e0038f1904e23d3c6e1804b000e0aec0108471003e35ac6a682eb0062237c648835f0226041c8fb8c8f1a0e1b4c05180971ade268c6744031800e007c6b580211a9a0bac7a780c906520b2c09d8031022604246488d231a0e05741b186f71bb238bc3778a6f01f243a4190401f808207ac1be8f4f1b86012c0038f190042237c07a8ec1003e3d7448840419e9e370c02580071e320ca416580211aa60ddc023801f0081011e3288045000e00846a980f51a0a059c1b186f70dde0c82022cf5d1d8101064888a790276042407a401fa47a0042003c02106da007c6e1803d000e38e409d4031840a07cc6a64007803e0db47a780d90576370c01e804b08e2001c0848107201e0a0c2318f3900623d74020801112a624444a785d5008d0106754808c80630db400f82bb1e9e03640038109020e403c6e1804b08e2118c79c8283007a00c46bb8d2306fe0112018c007050609ec1b6801f1e9e041c0848329004200c46ae8d69195634b40c280a10702091c36c403186da007c15d8f4f01b2001c0848107201e370c025847108c63ce4141827b004201040228ea90d4229cc3ec8381011212840184045921e17444854007800e0db400f82bb1ef209ec6ec8dc3007a0ca401084711c72048c0bf890d028a022c12283b91aca35b46858d5719da0bbc3c1404180fa254201ec2710019008e7ae8069003200fc082811e803f007c13d827500d200f4020826704a601ec01183150101008e4ad830b12e5007e01a802104f609d409d801f00a2011402e801900450176028801f04ea09ec01a836d00ba06f41338ea30cba40fc30f8dca80bb0db413d8275004204ec00f8051050606dc03d8253010a02240bc812b20aa050a022c04500ba06dc04c807a80bb06f41338ea30299014602e8034808b012c0228267010d008e7ae8acc803f007c00d802104ea04ec01a836d06aa11c402888df00be43c456680230cba05fc077861b0c8a139c11d890b033206e448490251c8e159202fcf5d0069014601a805f0612017400f801b004209d409d8283006a0db41aa84711eba2b34011865d0cc205fc077861b0c8a15cc273823b11d606640dc88e9046e409472380511535017e00f801b004209d409d803506da0d54238805d1eba2b3432e861b0c8a08ec46a8199004605fc07784e711a606e4723902511b1008e011801b028e026a02ecf5d21e1011e6bb83811a59008613f8021008e0e54023802104e6017413c805f2316))) (q (q (ReplayFast.packedGroup 5 0x1400f8013002e003a00fc127132e00241a988631bc220da005c00b006a01542e18019024d006e00480351baa015200cc03500aa001c00bc06b0011005631c85cd0042214c7c6401194320d444414009805200540078009143a002e05d8006801300040058a8b06122b8c8328032800f004c002c00f000a000c00b8313061e2b8c00280090c3e001c3308a431baa001c0028001002208946374011800a00041398011008e231c0174011807a0db2003c0090cae001430f8647008a005c18781e100022b540088ad9217a001a008c0111baa005c1878add0a4e0024323804f000a011456a84570ae6187c16e80c901fe2674569401180560012004c0050056375400b830f15ba1974260804f002e0014022830f15aa149c00b81c50cba12b40028fc30cb615cc187873915b22b4c27a801123aa2b7c4318353132e009c1a38a9c800b005c021830f13f2006c2b9801700860784018859f0c52007c26380090052001400c85bb15861c5200cca191fca1d343ab833f0c010016021801b002e00c40f0859f008200a400481b9075609bc8ea8005143225740128a16800b3f7c0028dd30bee0062004c01b03c200c42cf90bb055a002413d80228063005c18981e10061006e00b831303c2006c018cdd5006d006e00b8043061e0784000803104f209fc14081df210e09cc00d8191013a45bc0348a0500fd00c600b830f008627e40f080310b8606e41538bce8063005c0218313061e07844fc803703c216a40dc81c700d200fc7098629003e2b0c08c889d03c207140188579005100c60dc8d3719c633e409f8d20802f005c030831b000229ac0018038802f000401c804514fa005c007800314d618b46eb804f028a2a0406d83410192377c530401780720004022800f000629ec0148a7d1baa29ac1d68dd7150a1d0c02785790a4e1d3439c80f1002e0d345b4875700622a044ba883d24ba2a1a023c2711e3100e601c80438632010a003c00705b901167bb8dee8087018c0f082cb0086003c0208dd71baa007c256830b000200a40368a85009e15e4293834f0e7225d40048a7a80870c54000830b14d50106262801e8047170c920914c8033070404286210032013200ac00103de00540009202802b00040f780bb0029007e330800f0006165c01187152176007c45140239eba37940bb802321e100ee2e18597227100ce1658042806318e4159401f85060942009c0411192004c1a188f4802700c4009803309d6436c34e8179025e007a019c033009e01044648031002618a448c8075000200ec72c87a90e920d241a78901117a25ac0bb8b671e422454489805501f6425201dc03106aa) (ReplayFast.packedGroup 2 0x5c00580290a4e281c12580bb002615e401185d50b56487c114800c8047220c1a68ade803b000401080170016002431482ab00760a6c2e48f8d04fa231c00e902508264532010c0170012001400780130c520aac01d829b20a209f47eb844e803f003c0038009002e177c14d4017800e005c1b7802c802f)) (q (ReplayFast.packedGroup 1 0xe00380030042007c008800700060084499836f002e0024002801300ca371c02a8355005215d400a4007801e002c3d1801d000d002e3b38021003e) (ReplayFast.packedGroup 0 0x400d8003150a006456e8003000a0c2400980bb142d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27499 : (runProg 6 (evenMask 217) (s27499,get4 s27499 0) p27499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h63 h64 h76 h87 h94 h100 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4918,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,Z5345,Z986,Z986⟩,⟨(R (R Z1950 u46 46) u54 54),Z6438,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2925 u128 128)⟩,⟨⟨Z292,(R (R Z4997 u36 36) u100 100),Z292,Z292⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5447 u36 36) u100 100),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2183,Z6817,Z2183,Z2183⟩,Z3335⟩,⟨⟨(R u76 Z529 76),(R (R Z5115 u36 36) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1390 u92 92),Z5623,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u109 Z2428 109),Z7168,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3632⟩,⟨⟨(R u1 Z814 1),Z5220,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1623 28),Z5809,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2677,Z7792,Z2677,Z2677⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4938,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1018 u92 92),Z5364,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1974,Z6630,Z1974,Z1974⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z340 7),Z5025,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u87 Z1212 87),Z5511,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2235,Z6869,Z2235,Z2235⟩,Z3413⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5135 u36 36) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R (R Z5661 u36 36) u100 100),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R Z2504 u128 128),Z7421,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3672⟩,⟨⟨Z879,Z5242,Z879,Z879⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2717 u100 100),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4957,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u69 69),Z5387,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2045,Z6749,Z2045,Z2045⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z428 65),Z5071,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5542,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2278 76),Z6893,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3473⟩,⟨⟨(R u30 Z664 30),Z5176,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5689 u36 36) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7535,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3729⟩,⟨⟨(R Z916 u114 114),Z5294,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6078,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u126 Z2812 126),Z4201⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4977,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1115,(R (R Z5419 u36 36) u100 100),Z1115,Z1115⟩,⟨(R u121 Z2119 121),Z6789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u76 Z479 76),(R (R Z5090 u36 36) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5595 u36 36) u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6955,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3546⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1566 63),(R Z5755 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2655,Z7639,Z2655,Z2655⟩,Z3799⟩,⟨⟨Z970,Z5325,Z970,Z970⟩,⟨Z1894,Z6330,Z1894,Z1894⟩,(R u87 Z2858 87),(R (R Z4495 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4923,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z990 28),Z5349,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1954,Z6506,Z1954,Z1954⟩,(R Z2930 u128 128)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5006 u114 114),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1193,(R (R Z5451 u36 36) u100 100),Z1193,Z1193⟩,⟨Z2188,Z6832,Z2188,Z2188⟩,Z3353⟩,⟨⟨(R u76 Z574 76),(R Z5121 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1395 28),Z5636,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2461,Z7261,Z2461,Z2461⟩,Z3642⟩,⟨⟨(R u65 Z843 65),Z5226,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5841 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2689 u36 36),Z7813,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4942,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5369,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6670,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z344 7),(R Z5042 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1219,Z5517,Z1219,Z1219⟩,⟨Z2239,Z6879,Z2239,Z2239⟩,Z3425⟩,⟨⟨(R Z625 u45 45),Z5148,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1447,(R (R Z5667 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z7470,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3690⟩,⟨⟨Z891,(R (R Z5248 u36 36) u100 100),Z891,Z891⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,(R (R Z2740 u54 54) u61 61),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4963,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5399,Z1079,Z1079⟩,⟨(R Z2055 u36 36),Z6753,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z3048 121)⟩,⟨⟨Z440,(R (R Z5076 u36 36) u100 100),Z440,Z440⟩,⟨(R u121 Z1280 121),Z5552,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2289 u100 100),Z6897,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3495⟩,⟨⟨Z680,(R Z5181 u114 114),Z680,Z680⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5694 u36 36) u100 100) u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2620,Z7567,Z2620,Z2620⟩,Z3762⟩,⟨⟨(R Z940 u23 23),Z5305,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1788 u36 36),Z6114,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2825,Z4271⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4982,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R Z1124 u94 94),Z5429,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6804,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z483,(R Z5096 u114 114),Z483,Z483⟩,⟨(R u28 Z1344 28),Z5608,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u126 Z2388 126),Z6988,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3551⟩,⟨⟨(R u7 Z723 7),Z5203,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u87 Z1584 87),Z5771,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2661,Z7684,Z2661,Z2661⟩,Z3805⟩,⟨⟨Z974,Z5330,Z974,Z974⟩,⟨Z1903,Z6358,Z1903,Z1903⟩,Z2884,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4927,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,(R (R Z5354 u36 36) u100 100),Z1002,Z1002⟩,⟨Z1963,Z6570,Z1963,Z1963⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z310 7),Z5014,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1202,Z5479,Z1202,Z1202⟩,⟨Z2198,Z6837,Z2198,Z2198⟩,Z3372⟩,⟨⟨(R u76 Z581 76),Z5125,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1401 28),Z5645,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7307,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u65 Z853 65),Z5231,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),(R Z5854 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2697,Z7832,Z2697,Z2697⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4947,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1050 87),(R Z5376 u114 114),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u7 Z1992 7),Z6715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u1 Z398 1),Z5052,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1234 u72 72),(R (R Z5522 u36 36) u100 100),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2245,Z6884,Z2245,Z2245⟩,Z3445⟩,⟨⟨(R u109 Z644 109),Z5155,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1473 u61 61),(R (R Z5673 u36 36) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2544 121),Z7490,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩,⟨⟨Z902,(R (R Z5253 u36 36) u100 100),Z902,Z902⟩,⟨(R Z1734 u36 36),Z6022,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2766 u125 125),Z4065⟩⟩,⟨⟨⟨Z87,Z4968,Z87,Z87⟩,⟨(R u30 Z1087 30),(R Z5404 u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6766,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3071⟩,⟨⟨(R Z461 u12 12),Z5081,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5566 u114 114),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u109 Z2334 109),Z6902,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3503⟩,⟨⟨(R Z701 u94 94),Z5187,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5699 u36 36) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2635,Z7587,Z2635,Z2635⟩,Z3778⟩,⟨⟨Z945,Z5314,Z945,Z945⟩,⟨Z1805,Z6242,Z1805,Z1805⟩,(R u63 Z2830 63),(R (R Z4423 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4987,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5434,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2151,Z6809,Z2151,Z2151⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z493,Z5100,Z493,Z493⟩,⟨(R u28 Z1350 28),Z5613,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u126 Z2394 126),Z7023,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3585⟩,⟨⟨Z774,Z5208,Z774,Z774⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5781,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2665,Z7725,Z2665,Z2665⟩,Z3823⟩,⟨⟨(R u28 Z978 28),Z5335,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,(R (R Z2899 u54 54) u64 64),Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4933,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R (R Z5359 u36 36) u100 100),Z1009,Z1009⟩,⟨Z1969,Z6606,Z1969,Z1969⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z336 7),Z5018,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u23 23),(R Z5497 u114 114),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2220,Z6856,Z2220,Z2220⟩,Z3385⟩,⟨⟨(R u76 Z590 76),(R (R Z5131 u36 36) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1409 28),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2489,Z7375,Z2489,Z2489⟩,Z3665⟩,⟨⟨Z864,Z5236,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7848,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4952,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z5380,Z1058,Z1058⟩,⟨(R u7 Z1997 7),Z6736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z418 65),Z5059,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z5527 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2269,Z6888,Z2269,Z2269⟩,Z3469⟩,⟨⟨Z654,Z5161,Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5677 u36 36) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z7508,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨(R Z912 u114 114),(R Z5271 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6042,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R Z2771 u125 125),Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4973 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5412,Z1105,Z1105⟩,⟨(R u57 Z2099 57),Z6774,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u76 Z469 76),Z5085,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1322,(R (R Z5591 u36 36) u100 100),Z1322,Z1322⟩,⟨(R (R u109 Z2344 109) u125 125),Z6942,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3519⟩,⟨⟨(R u7 Z707 7),Z5194,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1556,(R (R Z5705 u36 36) u100 100),Z1556,Z1556⟩,⟨Z2645,Z7625,Z2645,Z2645⟩,Z3787⟩,⟨⟨Z952,Z5320,Z952,Z952⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6298,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u63 Z2839 63),(R (R Z4485 u36 36) u100 100)⟩⟩,⟨⟨⟨Z269,(R (R Z4992 u36 36) u100 100),Z269,Z269⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5441,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6813,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R Z518 u12 12),Z5106,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,(R Z5619 u114 114),Z1384,Z1384⟩,⟨(R u63 Z2409 63),Z7105,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3610⟩,⟨⟨(R u76 Z797 76),Z5215,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u28 Z1612 28),Z5799,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2670,Z7732,Z2670,Z2670⟩,Z3827⟩,⟨⟨Z982,(R (R Z5340 u36 36) u100 100),Z982,Z982⟩,⟨Z1937,Z6414,Z1937,Z1937⟩,Z2911,Z4914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4919,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z987 28),(R Z5346 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,Z6442,Z1951,Z1951⟩,(R Z2926 u128 128)⟩,⟨⟨Z293,(R (R Z4998 u36 36) u100 100),Z293,Z293⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2185,Z6818,Z2185,Z2185⟩,Z3337⟩,⟨⟨Z535,Z5117,Z535,Z535⟩,⟨(R Z1391 u92 92),(R Z5632 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7172,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3633⟩,⟨⟨(R u1 Z817 1),Z5222,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,Z5812,Z1640,Z1640⟩,⟨Z2679,Z7793,Z2679,Z2679⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4939,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1020 u92 92),Z5366,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1975,Z6646,Z1975,Z1975⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z341 7),Z5027,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u87 Z1213 87),Z5512,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2236,Z6874,Z2236,Z2236⟩,Z3415⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5136 u36 36) u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R Z5663 u36 36) u100 100),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2505 u128 128),Z7440,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3674⟩,⟨⟨Z882,Z5244,Z882,Z882⟩,⟨(R u65 Z1700 65),Z5978,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2718 u100 100) u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4959,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5388,Z1076,Z1076⟩,⟨Z2050,Z6750,Z2050,Z2050⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z430 65),Z5073,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5544,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2281 76),Z6894,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3488⟩,⟨⟨(R u30 Z666 30),(R Z5178 u114 114),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5690 u36 36) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7559,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3756⟩,⟨⟨Z917,(R Z5298 u114 114),Z917,Z917⟩,⟨Z1765,Z6086,Z1765,Z1765⟩,(R u126 Z2813 126),(R (R Z4265 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4979 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1118,Z5424,Z1118,Z1118⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6793,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z480 76),Z5092,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1341,(R (R Z5596 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6969,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),Z5199,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u23 23),Z5756,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2658,Z7656,Z2658,Z2658⟩,Z3800⟩,⟨⟨Z971,Z5327,Z971,Z971⟩,⟨(R Z1895 u45 45),Z6342,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u87 Z2864 87),(R Z4529 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4924,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z997,Z5350,Z997,Z997⟩,⟨Z1957,Z6510,Z1957,Z1957⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5008,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1195,(R (R Z5452 u36 36) u100 100),Z1195,Z1195⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,Z3355⟩,⟨⟨(R u76 Z576 76),Z5122,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1396 28),(R Z5640 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2463,Z7268,Z2463,Z2463⟩,Z3644⟩,⟨⟨(R u65 Z845 65),Z5228,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5845,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2690 u36 36),Z7817,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4943,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u23 23),Z5370,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1986 7),Z6694,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z387,(R Z5043 u114 114),Z387,Z387⟩,⟨Z1221,Z5518,Z1221,Z1221⟩,⟨Z2240,Z6880,Z2240,Z2240⟩,Z3427⟩,⟨⟨Z631,Z5150,Z631,Z631⟩,⟨(R u30 Z1448 30),(R (R Z5668 u36 36) u100 100),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u57 Z2518 57),Z7484,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨Z892,(R (R Z5249 u36 36) u100 100),Z892,Z892⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,(R (R Z2741 u54 54) u61 61),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4964,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1081 30),Z5400,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2070,Z6763,Z2070,Z2070⟩,(R u121 Z3058 121)⟩,⟨⟨Z450,Z5077,Z450,Z450⟩,⟨Z1288,(R Z5553 u114 114),Z1288,Z1288⟩,⟨(R u109 Z2323 109),Z6898,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨Z683,Z5183,Z683,Z683⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2623,Z7582,Z2623,Z2623⟩,Z3763⟩,⟨⟨Z941,Z5308,Z941,Z941⟩,⟨(R Z1789 u36 36),Z6178,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2826,(R (R Z4321 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4984,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5431 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6805,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u63 Z3231 63)⟩,⟨⟨Z484,Z5097,Z484,Z484⟩,⟨(R u28 Z1346 28),Z5610,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2390 126),Z7005,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3581⟩,⟨⟨(R u7 Z725 7),Z5204,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u87 Z1590 87),(R Z5776 u114 114),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2662,Z7701,Z2662,Z2662⟩,Z3806⟩,⟨⟨(R u28 Z975 28),Z5331,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u109 Z1905 109),Z6370,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2885,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4928,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,(R (R Z5356 u36 36) u100 100),Z1003,Z1003⟩,⟨Z1965,Z6574,Z1965,Z1965⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z315 7),(R Z5015 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u23 23),(R Z5488 u114 114),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2207,Z6838,Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u76 Z583 76),(R (R Z5127 u36 36) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1403 28),Z5648,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7320,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u65 Z854 65),Z5232,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),(R Z5855 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2699,Z7838,Z2699,Z2699⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4948,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1051 87),Z5377,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1993 7),Z6718,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z402 1),Z5054,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R (R Z5523 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2248,Z6885,Z2248,Z2248⟩,Z3446⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5158,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1485,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1485,Z1485⟩,⟨(R u121 Z2547 121),Z7493,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z904,(R (R Z5254 u36 36) u100 100),Z904,Z904⟩,⟨(R Z1735 u36 36),Z6026,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2767 u125 125),Z4077⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5405 u114 114),Z1088,Z1088⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6767,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z462 u12 12),(R Z5082 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u30 (R u28 Z1300 28) 30),(R (R Z5587 u36 36) u100 100),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u109 Z2336 109),Z6919,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3505⟩,⟨⟨(R Z702 u94 94),Z5188,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5700 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2637,Z7601,Z2637,Z2637⟩,Z3780⟩,⟨⟨Z947,(R (R Z5315 u36 36) u100 100),Z947,Z947⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6266,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u63 Z2833 63),Z4441⟩⟩,⟨⟨⟨Z247,Z4988,Z247,Z247⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5436,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6810,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z514 u12 12),Z5102,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5614,Z1358,Z1358⟩,⟨Z2401,Z7029,Z2401,Z2401⟩,Z3587⟩,⟨⟨(R Z779 u12 12),Z5209,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u30 Z1608 30),Z5784,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2666,Z7727,Z2666,Z2666⟩,Z3824⟩,⟨⟨(R u28 Z979 28),Z5336,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,Z6394,Z1925,Z1925⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4909 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4934,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1012,(R (R Z5360 u36 36) u100 100),Z1012,Z1012⟩,⟨Z1971,Z6618,Z1971,Z1971⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z337 7),Z5022,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1208,Z5503,Z1208,Z1208⟩,⟨Z2224,Z6861,Z2224,Z2224⟩,Z3386⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z5132 u36 36) u100 100) u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1412 28),(R (R Z5658 u36 36) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2495,Z7393,Z2495,Z2495⟩,Z3668⟩,⟨⟨Z873,Z5237,Z873,Z873⟩,⟨(R u65 Z1692 65),Z5866,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2714 u114 114),Z7851,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4953,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1060 87),Z5383,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2030,Z6737,Z2030,Z2030⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z422 65),Z5060,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R (R Z5528 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2272 76),Z6889,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3470⟩,⟨⟨Z657,Z5163,Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5678 u36 36) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2576,Z7518,Z2576,Z2576⟩,Z3716⟩,⟨⟨(R Z913 u114 114),(R Z5279 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1760 u100 100),Z6050,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2800 126),Z4105⟩⟩,⟨⟨⟨Z141,Z4974,Z141,Z141⟩,⟨Z1106,Z5413,Z1106,Z1106⟩,⟨(R u121 Z2112 121),Z6776,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u76 Z470 76),Z5086,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5592 u36 36) u100 100) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6946,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3521⟩,⟨⟨(R u7 Z710 7),Z5195,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1557 63),(R Z5740 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2647,Z7628,Z2647,Z2647⟩,Z3789⟩,⟨⟨Z958,(R Z5321 u114 114),Z958,Z958⟩,⟨(R (R Z1817 u67 67) u103 103),Z6306,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R Z2848 u23 23),(R (R Z4487 u36 36) u100 100)⟩⟩,⟨⟨⟨Z270,(R (R Z4993 u36 36) u100 100),Z270,Z270⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5443 u36 36) u100 100),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6814,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3322⟩,⟨⟨Z519,Z5108,Z519,Z519⟩,⟨Z1386,Z5620,Z1386,Z1386⟩,⟨(R u63 Z2411 63),Z7148,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3611⟩,⟨⟨Z800,(R Z5216 u114 114),Z800,Z800⟩,⟨Z1614,(R Z5804 u114 114),Z1614,Z1614⟩,⟨Z2671,Z7772,Z2671,Z2671⟩,Z3828⟩,⟨⟨Z983,Z5341,Z983,Z983⟩,⟨(R (R Z1945 u46 46) u54 54),Z6418,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2916,(R Z4915 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4921,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z988 28),Z5347,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1952,Z6462,Z1952,Z1952⟩,(R Z2928 u128 128)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4999 u36 36) u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 Z1177 87),(R (R Z5449 u36 36) u100 100),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2186,Z6824,Z2186,Z2186⟩,Z3351⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5118,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1392 u92 92),Z5634,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,Z7223,Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u1 Z823 1),(R (R Z5223 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5814,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2681,Z7808,Z2681,Z2681⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4940 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1021 u92 92),(R Z5367 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1976,Z6650,Z1976,Z1976⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),(R Z5036 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u87 Z1215 87),Z5514,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2237,Z6876,Z2237,Z2237⟩,Z3422⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5141,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5665 u36 36) u100 100),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2506 u128 128),Z7457,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3677⟩,⟨⟨Z884,Z5245,Z884,Z884⟩,⟨(R u65 Z1701 65),Z5982,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2719,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4960 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5397 u114 114),Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z6751,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z431 65),Z5074,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5545 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),Z6895,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3489⟩,⟨⟨(R u30 Z669 30),(R Z5179 u114 114),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5691 u36 36) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2613,Z7562,Z2613,Z2613⟩,Z3759⟩,⟨⟨Z926,(R Z5301 u114 114),Z926,Z926⟩,⟨Z1779,Z6094,Z1779,Z1779⟩,(R u126 Z2818 126),(R (R Z4267 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4980,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1121,(R Z5425 u114 114),Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z6798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z481 76),Z5093,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1342 28),Z5599,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6978,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3548⟩,⟨⟨(R u7 Z720 7),Z5201,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z5758,Z1580,Z1580⟩,⟨Z2659,Z7663,Z2659,Z2659⟩,Z3801⟩,⟨⟨(R u28 Z972 28),(R (R Z5328 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1897 u45 45),Z6346,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R Z2872 u103 103) u127 127),(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4925 u36 36) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z999,(R (R Z5352 u36 36) u100 100),Z999,Z999⟩,⟨Z1959,Z6526,Z1959,Z1959⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z304 7),Z5009,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,Z5469,Z1197,Z1197⟩,⟨Z2194,Z6834,Z2194,Z2194⟩,Z3357⟩,⟨⟨(R u76 Z577 76),Z5123,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1398 28),(R Z5641 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2472,Z7288,Z2472,Z2472⟩,Z3645⟩,⟨⟨(R u65 Z847 65),(R Z5229 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5848,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2691 u36 36),Z7822,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4945,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u23 23),Z5373,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z389 1),(R Z5044 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,Z5519,Z1223,Z1223⟩,⟨Z2242,Z6882,Z2242,Z2242⟩,Z3428⟩,⟨⟨(R u109 Z632 109),(R Z5151 u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u30 Z1449 30),(R (R Z5669 u36 36) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2521 57),Z7485,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3694⟩,⟨⟨Z895,(R (R Z5251 u36 36) u100 100),Z895,Z895⟩,⟨Z1729,Z6006,Z1729,Z1729⟩,(R (R Z2743 u54 54) u61 61),Z4053⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4966,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5401,Z1082,Z1082⟩,⟨(R (R Z2077 u100 100) u103 103),Z6764,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u121 Z3059 121)⟩,⟨⟨Z459,Z5078,Z459,Z459⟩,⟨(R u28 Z1290 28),Z5555,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u109 Z2328 109),Z6899,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3500⟩,⟨⟨Z689,Z5184,Z689,Z689⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2632,Z7584,Z2632,Z2632⟩,Z3775⟩,⟨⟨(R Z942 u23 23),Z5310,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1790 u36 36),Z6226,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u63 Z2827 63),(R (R Z4323 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4985 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5432,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,Z6806,Z2136,Z2136⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z485,Z5098,Z485,Z485⟩,⟨(R u28 Z1347 28),(R Z5611 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2391 126),Z7012,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3582⟩,⟨⟨Z728,Z5205,Z728,Z728⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5777 u114 114),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2663,Z7708,Z2663,Z2663⟩,Z3808⟩,⟨⟨Z976,Z5333,Z976,Z976⟩,⟨(R u109 Z1914 109),Z6374,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2888,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4931 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1006,Z1006⟩,⟨Z1966,Z6594,Z1966,Z1966⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5016,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1205 u23 23),Z5490,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2210,Z6852,Z2210,Z2210⟩,Z3375⟩,⟨⟨(R u76 Z585 76),(R (R Z5128 u36 36) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1405 28),Z5650,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2485,Z7349,Z2485,Z2485⟩,Z3661⟩,⟨⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R Z5858 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2701,Z7844,Z2701,Z2701⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4949,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1053 87),Z5378,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u7 Z1995 7),Z6720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z405 1),Z5057,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R (R Z5525 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6886,Z2254,Z2254⟩,Z3447⟩,⟨⟨Z652,(R Z5159 u114 114),Z652,Z652⟩,⟨Z1487,(R (R Z5675 u36 36) u100 100),Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z7496,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨Z907,(R (R Z5255 u36 36) u100 100),Z907,Z907⟩,⟨Z1743,Z6030,Z1743,Z1743⟩,(R Z2769 u125 125),Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5406 u114 114),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2083,Z6768,Z2083,Z2083⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z466 u12 12),Z5083,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u28 Z1302 28),(R (R Z5588 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u109 Z2339 109),Z6932,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3506⟩,⟨⟨(R Z703 u94 94),Z5190,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1553,(R (R Z5702 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2642,Z7603,Z2642,Z2642⟩,Z3782⟩,⟨⟨(R u87 Z948 87),Z5316,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6290,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u63 Z2836 63),Z4443⟩⟩,⟨⟨⟨Z267,Z4989,Z267,Z267⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5437 u114 114),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6811,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R Z515 u12 12),(R (R Z5103 u36 36) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1379,Z5615,Z1379,Z1379⟩,⟨(R u63 Z2407 63),Z7032,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3591⟩,⟨⟨(R Z783 u12 12),(R (R Z5210 u36 36) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u30 Z1609 30),Z5786,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2667,Z7728,Z2667,Z2667⟩,Z3825⟩,⟨⟨Z980,Z5337,Z980,Z980⟩,⟨Z1928,Z6398,Z1928,Z1928⟩,(R (R Z2904 u54 54) u64 64),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4935,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1015,(R (R Z5361 u36 36) u100 100),Z1015,Z1015⟩,⟨Z1972,Z6622,Z1972,Z1972⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z338 7),(R Z5023 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u87 Z1209 87),(R (R Z5509 u36 36) u100 100),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2230,Z6862,Z2230,Z2230⟩,Z3388⟩,⟨⟨(R u76 Z594 76),(R (R Z5133 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5659 u36 36) u100 100),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2501 u128 128),Z7398,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3670⟩,⟨⟨Z875,Z5240,Z875,Z875⟩,⟨(R u65 Z1694 65),Z5869,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2715 u100 100) u114 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4954 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1064 87),(R Z5384 u114 114),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2038,Z6743,Z2038,Z2038⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z424 65),(R (R Z5061 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R (R Z5529 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,Z6890,Z2274,Z2274⟩,Z3471⟩,⟨⟨(R u30 Z660 30),(R Z5172 u114 114),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5687 u36 36) u100 100) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7520,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R Z914 u114 114),Z5281,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6070,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u126 Z2806 126),Z4139⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4975,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1108,Z5415,Z1108,Z1108⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6778,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u76 Z477 76),Z5088,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5593 u36 36) u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6951,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3524⟩,⟨⟨(R u7 Z713 7),(R (R Z5196 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1560 63),Z5743,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2649,Z7629,Z2649,Z2649⟩,Z3793⟩,⟨⟨(R u87 Z961 87),Z5323,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1871,Z6318,Z1871,Z1871⟩,Z2852,(R (R (R Z4489 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨Z290,(R (R Z4995 u36 36) u100 100),Z290,Z290⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5444 u36 36) u100 100),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2166,Z6815,Z2166,Z2166⟩,Z3326⟩,⟨⟨(R u76 Z522 76),(R Z5109 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1388 u92 92),Z5621,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2418 63),Z7158,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3613⟩,⟨⟨(R u76 Z803 76),Z5218,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R Z5805 u114 114),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2673,Z7778,Z2673,Z2673⟩,Z3829⟩,⟨⟨(R u28 Z984 28),Z5342,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6422,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2917,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4922,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z5348,Z989,Z989⟩,⟨Z1953,Z6486,Z1953,Z1953⟩,(R Z2929 u128 128)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5000 u36 36) u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1182,(R (R Z5450 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2187,Z6831,Z2187,Z2187⟩,Z3352⟩,⟨⟨(R u76 Z573 76),Z5120,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1393,Z5635,Z1393,Z1393⟩,⟨Z2459,Z7244,Z2459,Z2459⟩,Z3639⟩,⟨⟨(R u65 Z840 65),Z5225,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5840 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2684,Z7810,Z2684,Z2684⟩,Z3837⟩⟩,⟨⟨⟨Z35,Z4941,Z35,Z35⟩,⟨(R Z1022 u92 92),Z5368,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1981 7),Z6666,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z343 7),Z5037,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u87 Z1217 87),(R Z5515 u114 114),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2238,Z6877,Z2238,Z2238⟩,Z3424⟩,⟨⟨Z599,Z5144,Z599,Z599⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 Z2509 57),Z7466,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩,⟨⟨Z885,(R (R Z5247 u36 36) u100 100),Z885,Z885⟩,⟨(R u65 Z1703 65),Z5986,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2735,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4961,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),Z5398,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2053 u36 36),Z6752,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z3047 121)⟩,⟨⟨Z436,Z5075,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5548,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),Z6896,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3491⟩,⟨⟨Z679,(R Z5180 u114 114),Z679,Z679⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2619,Z7566,Z2619,Z2619⟩,Z3760⟩,⟨⟨(R Z938 u23 23),Z5303,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1787 u36 36),Z6098,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2821 u114 114),Z4269⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4981,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1123 u94 94),Z5428,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z482 76),Z5095,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1343 28),Z5603,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u126 Z2386 126),Z6987,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R Z5202 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u87 Z1581 87),Z5759,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2660,Z7683,Z2660,Z2660⟩,Z3803⟩,⟨⟨Z973,Z5329,Z973,Z973⟩,⟨(R u109 Z1902 109),Z6350,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2878,(R Z4683 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4926,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1000,(R (R Z5353 u36 36) u100 100),Z1000,Z1000⟩,⟨Z1962,Z6530,Z1962,Z1962⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z306 7),Z5012,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1200,Z5471,Z1200,Z1200⟩,⟨Z2196,Z6835,Z2196,Z2196⟩,Z3359⟩,⟨⟨(R u76 Z579 76),Z5124,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1399 28),Z5643,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7292,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R u65 Z851 65),Z5230,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z5850,Z1659,Z1659⟩,⟨(R Z2692 u36 36),Z7828,(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4946 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u23 23),Z5375,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1990 7),Z6714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3018⟩,⟨⟨(R u1 Z392 1),(R Z5045 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1226,(R (R Z5521 u36 36) u100 100),Z1226,Z1226⟩,⟨Z2243,Z6883,Z2243,Z2243⟩,Z3443⟩,⟨⟨(R u109 Z635 109),Z5153,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1461,(R (R Z5670 u36 36) u100 100),Z1461,Z1461⟩,⟨(R u57 Z2522 57),Z7488,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3696⟩,⟨⟨Z901,(R (R (R Z5252 u36 36) u100 100) u114 114),Z901,Z901⟩,⟨Z1732,Z6014,Z1732,Z1732⟩,(R (R Z2744 u54 54) u61 61),Z4055⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4967 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1084 30),(R Z5403 u114 114),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6765,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u121 Z3060 121)⟩,⟨⟨Z460,Z5079,Z460,Z460⟩,⟨(R u28 Z1291 28),Z5556,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u109 Z2330 109),Z6900,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3501⟩,⟨⟨Z696,Z5185,Z696,Z696⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5698 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2634,Z7586,Z2634,Z2634⟩,Z3776⟩,⟨⟨(R Z943 u23 23),Z5313,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1791,Z6234,Z1791,Z1791⟩,Z2828,(R (R Z4421 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4986,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),Z5433,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2140,Z6807,Z2140,Z2140⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z491,Z5099,Z491,Z491⟩,⟨(R u28 Z1349 28),Z5612,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2393 126),Z7014,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3583⟩,⟨⟨Z758,Z5206,Z758,Z758⟩,⟨Z1606,Z5779,Z1606,Z1606⟩,⟨Z2664,Z7723,Z2664,Z2664⟩,Z3818⟩,⟨⟨Z977,(R Z5334 u114 114),Z977,Z977⟩,⟨(R (R Z1920 u69 69) u103 103),Z6378,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2897,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4932,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R (R Z5358 u36 36) u100 100),Z1008,Z1008⟩,⟨Z1968,Z6602,Z1968,Z1968⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z335 7),Z5017,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u23 23),Z5492,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2212,Z6854,Z2212,Z2212⟩,Z3382⟩,⟨⟨(R u76 Z587 76),(R (R Z5129 u36 36) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1407 28),(R (R Z5656 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2487,Z7366,Z2487,Z2487⟩,Z3663⟩,⟨⟨Z859,(R (R Z5235 u36 36) u100 100),Z859,Z859⟩,⟨(R u1 Z1675 1),(R Z5860 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2710,Z7845,Z2710,Z2710⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4950,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,Z5379,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z6730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z415 65),Z5058,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5526 u36 36) u100 100) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6887,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3467⟩,⟨⟨Z653,Z5160,Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5676 u36 36) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z7499,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩,⟨⟨Z911,(R (R Z5256 u36 36) u100 100),Z911,Z911⟩,⟨Z1756,Z6038,Z1756,Z1756⟩,(R Z2770 u125 125),Z4081⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1093 30),Z5409,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2086 57),Z6772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3105⟩,⟨⟨(R u76 Z467 76),Z5084,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u30 Z1305 30),(R (R Z5589 u36 36) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6933,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3517⟩,⟨⟨(R Z704 u94 94),Z5193,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1554,(R (R Z5703 u36 36) u100 100),Z1554,Z1554⟩,⟨Z2643,Z7608,Z2643,Z2643⟩,Z3784⟩,⟨⟨(R u87 Z950 87),Z5317,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6294,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2837,(R (R Z4469 u36 36) u100 100)⟩⟩,⟨⟨⟨Z268,(R (R Z4991 u36 36) u100 100),Z268,Z268⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5440,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2160 u58 58),Z6812,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3318⟩,⟨⟨(R Z517 u12 12),Z5105,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1381,Z5618,Z1381,Z1381⟩,⟨Z2408,Z7065,Z2408,Z2408⟩,Z3609⟩,⟨⟨(R u76 Z796 76),Z5213,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u28 Z1611 28),(R Z5796 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2668,Z7729,Z2668,Z2668⟩,Z3826⟩,⟨⟨(R u28 Z981 28),Z5338,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,Z6406,Z1931,Z1931⟩,Z2910,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4937,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1017 u92 92),Z5363,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1973,Z6626,Z1973,Z1973⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z339 7),Z5024,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u87 Z1210 87),Z5510,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2233,Z6868,Z2233,Z2233⟩,Z3390⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5134 u36 36) u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1416 28),(R (R Z5660 u36 36) u100 100),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2503 u128 128),Z7419,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3671⟩,⟨⟨Z877,(R Z5241 u114 114),Z877,Z877⟩,⟨(R u65 Z1695 65),Z5954,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2716 u100 100) u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4956,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,Z5385,Z1067,Z1067⟩,⟨Z2044,Z6748,Z2044,Z2044⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z427 65),(R Z5067 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z5530 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2275 76),Z6892,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3472⟩,⟨⟨Z663,Z5174,Z663,Z663⟩,⟨(R Z1499 u125 125),(R (R Z5688 u36 36) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7521,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R Z915 u114 114),(R Z5292 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6074,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u126 Z2807 126),Z4179⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4976,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1114,Z5418,Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6780,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u76 Z478 76),Z5089,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1339 u94 94),(R (R Z5594 u36 36) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6954,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3545⟩,⟨⟨(R u7 Z714 7),Z5197,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1563 63),Z5754,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2652,Z7632,Z2652,Z2652⟩,Z3795⟩,⟨⟨(R Z967 u67 67),Z5324,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z1893 u45 45),Z6322,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u87 Z2855 87),(R (R (R Z4491 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨Z291,(R (R (R Z4996 u36 36) u100 100) u114 114),Z291,Z291⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5445 u36 36) u100 100),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2177,Z6816,Z2177,Z2177⟩,Z3328⟩,⟨⟨(R u76 Z523 76),Z5112,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1389 u92 92),Z5622,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2420 63),Z7165,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3620⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5219,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u30 (R u28 Z1618 28) 30),Z5807,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2675,Z7783,Z2675,Z2675⟩,Z3830⟩,⟨⟨(R u28 Z985 28),Z5343,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6426,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2923,Z4917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27499 ok27499)
