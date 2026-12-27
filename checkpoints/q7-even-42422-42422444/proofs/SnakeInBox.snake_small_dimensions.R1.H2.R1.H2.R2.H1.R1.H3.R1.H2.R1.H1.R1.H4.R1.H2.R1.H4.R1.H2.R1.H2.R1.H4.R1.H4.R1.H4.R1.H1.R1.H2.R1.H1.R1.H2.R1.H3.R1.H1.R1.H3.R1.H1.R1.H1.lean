import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s40183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774711503944515624) (lf 1130507971886301232) (lf 57349)) (node (lf 95119098552483) (lf 1116978477548601372) (lf 7305793449980110340134) (lf 95119098552483)) (node (lf 48933166964745) (lf 1008905279020679220) (lf 48933166964745) (lf 48933166964745)) (node (lf 16108085478) (lf 125351037190228) (lf 16108085478) (lf 16108085478))) (node (node (lf 11342585993) (lf 105565330604043) (lf 7305586267904576503816) (lf 11342585993)) (node (lf 102815948431523) (lf 837761894499958824) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 12214681684) (lf 62128917192781) (lf 62128917192781)) (node (lf 16779215084) (lf 1117015861346893920) (lf 16779215084) (lf 16779215084))) (node (node (lf 1204243) (lf 117656804573268) (lf 7453151215494289850380) (lf 1204243)) (node (lf 12550840499) (lf 7896017206044386557996) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 1116994970223067194) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244331) (lf 1130525561656688652) (lf 3244331) (lf 3244331))) (node (node (lf 711654513434574986) (lf 6862963500321660567580) (lf 7305676347593705472022) (lf 711654513434574986)) (node (lf 105565935583390) (lf 1008900882987483180) (lf 105565935583390) (lf 105565935583390)) (node (lf 6778806339) (lf 123151745450056) (lf 6778806339) (lf 6778806339)) (node (lf 3342687) (lf 138000118136864) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597573) (lf 1035920282332479528) (lf 1130517868430622782) (lf 1597573)) (node (lf 8412526040113556504708) (lf 9150611967044938924060) (lf 1071961176730484784) (lf 8412526040113556504708)) (node (lf 113813212455107) (lf 1026919679543509044) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177905) (lf 1117019159478976596) (lf 16175177905) (lf 16175177905))) (node (node (lf 95118293082253) (lf 864793387331960839) (lf 7453223270889304653832) (lf 95118293082253)) (node (lf 97318390292621) (lf 864783495888109608) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360118928) (lf 131953610063962) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3449251) (lf 134699301470216) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 1008923973604081750) (lf 747674506507845644) (lf 1220629)) (node (lf 1098977826827436180) (lf 100067101884460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 105560230395968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 1103492969312894996) (lf 3473717) (lf 3473717))) (node (node (lf 10537304204) (lf 864791194482769948) (lf 1071975468637028374) (lf 10537304204)) (node (lf 5033730115) (lf 1026920782679015476) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 136347495645256) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 1103473179177041956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 1035922481624170540) (lf 1103496271203270726) (lf 1409392645)) (node (lf 1384489) (lf 774711501998358568) (lf 8191327250706466537534) (lf 1384489)) (node (lf 114912724033677) (lf 918839889314283584) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 1008923972731666518) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 963875882433953856) (lf 7969786148149640167432) (lf 385055)) (node (lf 4228243495) (lf 92365017219112) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721043) (lf 136351656689784) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244303) (lf 1103496267042521096) (lf 3244303) (lf 3244303))) (node (node (lf 1252047976952643590) (lf 1035951068658057312) (lf 1071964472849498124) (lf 1252047976952643590)) (node (lf 8120606761) (lf 1008900880974020652) (lf 8120606761) (lf 8120606761)) (node (lf 69825364451415) (lf 963875879414054976) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178821) (lf 1130507970141470742) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 837755299711893532) (lf 882809985133166624) (lf 14966579351)) (node (lf 55531042086981) (lf 9150449850652492824628) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 1008918473160163404) (lf 135805726941351) (lf 135805726941351)) (node (lf 3187075) (lf 1103500666968145956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 963869285364187188) (lf 138004682965080) (lf 73735)) (node (lf 11342766217) (lf 810740300359565352) (lf 1071978770393186374) (lf 11342766217)) (node (lf 14027448519) (lf 126456051843144) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 125352782102618) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 112155286896647) (lf 7969930263337716285448) (lf 2214731789)) (node (lf 106114751766673) (lf 8412724196293774934056) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 1116994970222919738) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277083) (lf 1130493675819008012) (lf 3277083) (lf 3277083))) (node (node (lf 10067542152) (lf 136348770959466) (lf 1071964473386369044) (lf 10067542152)) (node (lf 1126004372998078634) (lf 94566456393772) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338081) (lf 8855446067257749012544) (lf 6510338081) (lf 6510338081)) (node (lf 3244369) (lf 1130500273828397082) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 7896125283639350624284) (lf 8191102056431446442020) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 963869282075836468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131956832239784) (lf 8486511192379956658252) (lf 131956832239784) (lf 131956832239784)) (node (lf 918820095219302428) (lf 1130525563401519142) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 548869) (lf 100066833522728) (lf 1130512369932877872) (lf 548869)) (node (lf 99517413531813) (lf 9150548916650155622428) (lf 1071965574105972774) (lf 99517413531813)) (node (lf 48933703852041) (lf 1080962874132348980) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040902862) (lf 136347495645268) (lf 16040902862) (lf 16040902862))) (node (node (lf 352267) (lf 12214919252) (lf 693629111553441800) (lf 352267)) (node (lf 837764100167843978) (lf 8264979106917989695528) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553901283135817486237712) (lf 117659958722646) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 210015244501054) (lf 1117018060370149476) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 3422773267) (lf 123154362794068) (lf 1071938084570038284) (lf 3422773267)) (node (lf 12282388643) (lf 810742498040643628) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 8855446063959214129210) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391789) (lf 1130488178797658132) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 774704903854850076) (lf 1071961174985654294) (lf 1286173)) (node (lf 4362592305) (lf 1116987273641803820) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 131948912214088) (lf 15504023779) (lf 15504023779)) (node (lf 3424613) (lf 134703328296992) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 1080956278874701864) (lf 138004682752062) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 85770363551772) (lf 7969885249331675054128) (lf 88859811084653856798556166)) (node (lf 112163810721930) (lf 98964503085108) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 1117024657037197396) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 102261695397895) (lf 6494001586253917896712) (lf 112710479093893)) (node (lf 130304007577765) (lf 92365017120808) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 123157516992608) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 1130494775062216712) (lf 3211529) (lf 3211529))) (node (node (lf 10182836931262867980292) (lf 1117010364661170262) (lf 999876089398689804) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 837764095804915756) (lf 100617327796375) (lf 100617327796375)) (node (lf 745549) (lf 8265060184905422045248) (lf 745549) (lf 745549)) (node (lf 3277113) (lf 1103500665894404116) (lf 3277113) (lf 3277113))) (node (node (lf 4228128799) (lf 963870386285101084) (lf 972862187813208090) (lf 4228128799)) (node (lf 14161584323) (lf 1116992775226589236) (lf 14161584323) (lf 14161584323)) (node (lf 1612353544697692198) (lf 1080987063388209224) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3457393) (lf 1103478676735262756) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 1116987274916986924) (lf 138004682817606) (lf 4630683653)) (node (lf 3288670247) (lf 819754099502645288) (lf 1071965576119238724) (lf 3288670247)) (node (lf 936861435992506508) (lf 1008911881861857344) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 1035945570495938646) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 1008911878707740736) (lf 7969849198544423469064) (lf 1187979)) (node (lf 62125695672361) (lf 1080956277062533160) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 7896071256936496496698) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178773) (lf 1103503963624030216) (lf 3178773) (lf 3178773))) (node (node (lf 12282159251) (lf 123154363039840) (lf 1071971069919363084) (lf 12282159251)) (node (lf 171531867521064) (lf 7896125292435443646508) (lf 171531867521064) (lf 171531867521064)) (node (lf 105784551419033653416149022) (lf 963875880487796800) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 1130514567211335702) (lf 3227975) (lf 3227975))) (node (node (lf 10625612834976808796176) (lf 864776895999770652) (lf 936856480001851424) (lf 10625612834976808796176)) (node (lf 125907840311429) (lf 963869282075738164) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175128805) (lf 1080976068271833164) (lf 16175128805) (lf 16175128805)) (node (lf 3383707) (lf 138004682539044) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 1008905281906409524) (lf 5682227753418909384712) (lf 1122439)) (node (lf 11879653513) (lf 918834390816620584) (lf 1071978771064275024) (lf 11879653513)) (node (lf 14966972619) (lf 12214845512) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 8456585306) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473609) (lf 125353654517832) (lf 1071975467697504264) (lf 3288473609)) (node (lf 132504104607913) (lf 9150593959243499175976) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 963872580610719802) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244321) (lf 1130500272888872972) (lf 3244321) (lf 3244321))) (node (node (lf 14496743560) (lf 6641584557038233780252) (lf 7674755343157132083220) (lf 14496743560)) (node (lf 9224227823600260169882) (lf 8855401020266358947884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288977) (lf 8855464081656258527296) (lf 6510288977) (lf 6510288977)) (node (lf 3424597) (lf 1103490770692259866) (lf 3424597) (lf 3424597))) (node (node (lf 15235113123) (lf 8486421093999130017820) (lf 7674638258362913259556) (lf 15235113123)) (node (lf 127008023044291) (lf 1035926877187506228) (lf 127008023044291) (lf 127008023044291)) (node (lf 58830516477995) (lf 9150611993433217990732) (lf 58830516477995) (lf 58830516477995)) (node (lf 85771235835932) (lf 1130507971483648042) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 286739) (lf 92368305455144) (lf 1103500667773452336) (lf 286739)) (node (lf 125906229469349) (lf 1035913683048022044) (lf 1071961176327831594) (lf 125906229469349)) (node (lf 50033081294923) (lf 8486511179185817124916) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317723467824) (lf 123152416637012) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1400971) (lf 125356540485732) (lf 747672307484590088) (lf 1400971)) (node (lf 26941055131661) (lf 864783493069537320) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 117659958853718) (lf 132505178595533) (lf 132505178595533)) (node (lf 3219847) (lf 1117024657439916144) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 131950455947348) (lf 7453160222693544607756) (lf 12013707411)) (node (lf 1482805) (lf 864791195556511788) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 9150666026733141884986) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178801) (lf 1130493676355878932) (lf 3178801) (lf 3178801))) (node (node (lf 1946378261) (lf 7527082315773431414812) (lf 1071964473520586774) (lf 1946378261)) (node (lf 1441187619047604256) (lf 1116987274044571692) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 1008923970718318664) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 138002265882656) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 810742500255236140) (lf 1103496271069052996) (lf 1597587)) (node (lf 100616656707747) (lf 6862963506918730334248) (lf 1071975470381858864) (lf 100616656707747)) (node (lf 5436448843) (lf 102266795786298) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 117654858448982) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7526974222789667537028) (lf 1080966174479351866) (lf 7969741112153366380552) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 1116985074618269736) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117661905731730) (lf 1080989267109216356) (lf 117661905731730) (lf 117661905731730)) (node (lf 3326217) (lf 1130500272620437512) (lf 3326217) (lf 3326217))) (node (node (lf 10537312389) (lf 125353386082394) (lf 7231862344203410636812) (lf 10537312389)) (node (lf 855784546461073558) (lf 864785692092792876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794653) (lf 105559156752448) (lf 794653) (lf 794653)) (node (lf 3440955) (lf 134700240994326) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 100066027978780) (lf 936838887815544864) (lf 6375596059)) (node (lf 15235342531) (lf 7527136372163099492404) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 1117019159478976584) (lf 16577847527) (lf 16577847527)) (node (lf 3473779) (lf 1103489671851704356) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074084997) (lf 100067638829108) (lf 138004682850378) (lf 11074084997)) (node (lf 26940786647049) (lf 7527082322370501181480) (lf 8191327254005001420868) (lf 26940786647049)) (node (lf 1695823) (lf 1080969475899916352) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1026943867054456922) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 1026926277485690944) (lf 7969876220142187741192) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 963862686348263464) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 8855301948771138011194) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 1103463281961631756) (lf 3211543) (lf 3211543))) (node (node (lf 14429905047) (lf 1080989263955099748) (lf 1071941383641841684) (lf 14429905047)) (node (lf 34638576050203) (lf 918828889097732140) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 1026926274868363328) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457353) (lf 138004682424342) (lf 3457353) (lf 3457353))) (node (node (lf 10625756967207516225552) (lf 8412580074508629049372) (lf 936857579513495584) (lf 10625756967207516225552)) (node (lf 125357547602052) (lf 98963160629300) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175128745) (lf 9150548943038434689100) (lf 16175128745) (lf 16175128745)) (node (lf 3506559) (lf 1103489671985922086) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 1035926879670681652) (lf 7453115184498247565320) (lf 1122313)) (node (lf 58827026571307) (lf 1008906383364194344) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 1008918478931624012) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 8855464099248444571744) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436219409) (lf 9060728904) (lf 666609712812425228) (lf 5436219409)) (node (lf 1080969475564863656) (lf 1116985074618548264) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076798002144061571222) (lf 102263037788218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195173) (lf 1103490769752735756) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 756690504942682140) (lf 891795194289324054) (lf 50031738740763)) (node (lf 69823216705583) (lf 1026915279752085548) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062288) (lf 105561572851776) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408215) (lf 1130522264061280282) (lf 3408215) (lf 3408215))) (node (node (lf 29140078370853) (lf 918820094346887196) (lf 8191237164420267802660) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 98964502904884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 1008923970718318676) (lf 16175177957) (lf 16175177957)) (node (lf 1026906486276390940) (lf 1130512369530224682) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1106053) (lf 1008898684568207400) (lf 1130511271360757822) (lf 1106053)) (node (lf 6641602578041397330052) (lf 85770363420700) (lf 1071971071932629034) (lf 6641602578041397330052)) (node (lf 58829979607107) (lf 1008905281033994292) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194321) (lf 1117018059967332436) (lf 16175194321) (lf 16175194321))) (node (node (lf 42334217805837) (lf 131953610252400) (lf 130851010773000) (lf 42334217805837)) (node (lf 1351106279510458380) (lf 8412580081105698816040) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132505178579089) (lf 123157516910682) (lf 132505178579089) (lf 132505178579089)) (node (lf 3285391) (lf 1103464381204840456) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 117656804606038) (lf 6272586616372495335436) (lf 14161207443)) (node (lf 1387137825643986964) (lf 100067101589548) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354476007638) (lf 105559156654144) (lf 136354476007638) (lf 136354476007638)) (node (lf 3309873) (lf 1130507970007253012) (lf 3309873) (lf 3309873))) (node (node (lf 86321998758028) (lf 8412526031313100505116) (lf 1071965573032230934) (lf 86321998758028)) (node (lf 12953567408) (lf 100067638411316) (lf 12953567408) (lf 12953567408)) (node (lf 195719848542244) (lf 1117010363385823304) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359083) (lf 138003205521440) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 94567060373548) (lf 1130525565414785092) (lf 872488965)) (node (lf 819747502366670982) (lf 7895981175048344272936) (lf 7674737351848366751806) (lf 819747502366670982)) (node (lf 114912724082885) (lf 1026922981836488762) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 8486511197877514797142) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 105562444988480) (lf 1071950178929688584) (lf 385041)) (node (lf 3288719399) (lf 8265060171711282511912) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 136351656640618) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 1103490769484300296) (lf 3260685) (lf 3260685))) (node (node (lf 810733704834072708) (lf 9060728922) (lf 7231916387398939181068) (lf 810733704834072708)) (node (lf 1107989974220062870) (lf 9150449846254446313516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 105560230494272) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 1130494776001740822) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 837755297430192156) (lf 882802288551657504) (lf 10671579287)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 131949851967560) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408249) (lf 1103492970386636836) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 98965375221812) (lf 134706148016208) (lf 13221601413)) (node (lf 92919941079177) (lf 8264952085320225423400) (lf 8191291226307494019142) (lf 92919941079177)) (node (lf 5302214727) (lf 117659958689864) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1117015860944044122) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 1116998268757737479) (lf 7969885227341442498568) (lf 1695903)) (node (lf 91882494649641645356941328) (lf 1026913080728829992) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311441748119) (lf 963872580610621498) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 1130488178260787212) (lf 3326231) (lf 3326231))) (node (node (lf 10134659209) (lf 1117019160485757030) (lf 1071950179734994964) (lf 10134659209)) (node (lf 1414162721943142426) (lf 1008900880974118956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122609909481630) (lf 105561572720704) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293515) (lf 1130493676758532122) (lf 3293515) (lf 3293515))) (node (node (lf 2885984291) (lf 963856087936204828) (lf 130856379940896) (lf 2885984291)) (node (lf 56630151028807) (lf 918833286070501428) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711983273) (lf 1080976068271882316) (lf 16711983273) (lf 16711983273)) (node (lf 100066028216348) (lf 1130514568285077542) (lf 100066028216348) (lf 100066028216348)))) (node (node (node (lf 79791760605864921497911300) (lf 98965107228724) (lf 675614713043927048) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 1080963977402253352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434569) (lf 12214550612) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905708437720) (lf 1080987063388291168) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11879456905) (lf 112159514902604) (lf 6493920523659648335884) (lf 11879456905)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1008908577555562554) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 1103496267310956556) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 8412471988117571960860) (lf 7305649325995941199894) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 8412724198492798189612) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101264080) (lf 112156226453576) (lf 15101264080) (lf 15101264080)) (node (lf 3342681) (lf 137999715434528) (lf 3342681) (lf 3342681))) (node (node (lf 55528894275589) (lf 1026906483659014172) (lf 1071975469576552484) (lf 55528894275589)) (node (lf 48933166964805) (lf 8486466143189543338036) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 1080981565829988436) (lf 15906676909) (lf 15906676909)) (node (lf 1080949681804935196) (lf 1103500667370799146) (lf 1080949681804935196) (lf 1080949681804935196)))))) (node (node (node (node (node (lf 90117) (lf 774711497837576203) (lf 1103489672657010736) (lf 90117)) (node (lf 99517145063587) (lf 85770363371548) (lf 7674728331454972461094) (lf 99517145063587)) (node (lf 48933703852101) (lf 1026919677798596660) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436235982) (lf 126450683035732) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 756683911430455428) (lf 105565331218496) (lf 7674521149379438624776) (lf 756683911430455428)) (node (lf 102266125508770) (lf 837761895305265192) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192777) (lf 131953610063956) (lf 62128917192777) (lf 62128917192777)) (node (lf 210015244697694) (lf 9150621013826612281444) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1543675923) (lf 117657073008724) (lf 7674512144379207122956) (lf 1543675923)) (node (lf 12148170915) (lf 810742496966901804) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 102263037837370) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260715) (lf 134706147459084) (lf 3260715) (lf 3260715))) (node (node (lf 837756402579759242) (lf 7527046286976412385308) (lf 1071950179869212694) (lf 837756402579759242)) (node (lf 105565935550622) (lf 9150611975841031946284) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778806307) (lf 125351037141064) (lf 6778806307) (lf 6778806307)) (node (lf 3514795) (lf 134701985955872) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 1035920282600914984) (lf 1103500668712976446) (lf 1204359)) (node (lf 8412526040113757855876) (lf 1035913683316555804) (lf 7305793455477668479024) (lf 8412526040113757855876)) (node (lf 927853687049044106) (lf 8855473082258443518004) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507057660081) (lf 126452293746772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112710479126669) (lf 102263641817146) (lf 8191093033839028895752) (lf 112710479126669)) (node (lf 95119232770189) (lf 918826688061177896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 136351656640602) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3482023) (lf 137997836353544) (lf 3482023) (lf 3482023))) (node (node (lf 46732801122323) (lf 1026938371845161046) (lf 765688905285763084) (lf 46732801122323)) (node (lf 134152566636692) (lf 7084387488397454164012) (lf 134152566636692) (lf 134152566636692)) (node (lf 12765570287405265141786) (lf 1116998268757803072) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178809) (lf 1130514567077117972) (lf 3178809) (lf 3178809))) (node (node (lf 1302559) (lf 100066027700252) (lf 1071978767171960854) (lf 1302559)) (node (lf 5033746499) (lf 1035927981933772852) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 8456454216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375473) (lf 1130494776941264932) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 94567328989228) (lf 1130517868967493702) (lf 2483134469)) (node (lf 26940786663461) (lf 8855211866882985787432) (lf 1071975471321382974) (lf 26940786663461)) (node (lf 130306155323533) (lf 105565330767936) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 9150611998930776129622) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 963875882702389312) (lf 1071953477464621064) (lf 647199)) (node (lf 1450033) (lf 1008898681950863400) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 864793387868880954) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 1130517864806744072) (lf 3260687) (lf 3260687))) (node (node (lf 1252047977422446598) (lf 1080987064931844192) (lf 7674737324360576057356) (lf 1252047977422446598)) (node (lf 8120705065) (lf 1116987273641525292) (lf 8120705065) (lf 8120705065)) (node (lf 69825364451407) (lf 8265105220901695832128) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195205) (lf 1103489670912180246) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 837755301054070812) (lf 972881979022753824) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 864790092957876276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1026932871938080844) (lf 131407143297191) (lf 131407143297191)) (node (lf 3219847) (lf 1103503965503078436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 963869285632622644) (lf 138004683014238) (lf 188423)) (node (lf 97318121808009) (lf 837769597523804200) (lf 1071971074080112714) (lf 97318121808009)) (node (lf 14966989007) (lf 12214681672) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 1117019159478976602) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 9060384840) (lf 8191291192222633558024) (lf 3288473613)) (node (lf 132504104607917) (lf 8486511172588747358248) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 918836584202731578) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326235) (lf 1103473177566429196) (lf 3326235) (lf 3326235))) (node (node (lf 118757323341960) (lf 1117024658312331376) (lf 7674737328758622568468) (lf 118757323341960)) (node (lf 1126004372998078618) (lf 963864884297777196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 9150593972437638709312) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 1130507970409906202) (lf 3342673) (lf 3342673))) (node (node (lf 12013854883) (lf 918820091930968092) (lf 1071947981785448484) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 98962086985780) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136354878750888) (lf 8855446073854818779212) (lf 136354878750888) (lf 136354878750888)) (node (lf 85770967351324) (lf 134706147672102) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 155659) (lf 837761898996252712) (lf 1130514568956166192) (lf 155659)) (node (lf 95119098552453) (lf 963856090620674076) (lf 8191291208715307974694) (lf 95119098552453)) (node (lf 12101460473106039095364) (lf 1116991671688183860) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974385) (lf 8456454228) (lf 1974385) (lf 1974385))) (node (node (lf 614411) (lf 117659959091286) (lf 6051225685288554807304) (lf 614411)) (node (lf 102266058326154) (lf 837761896781660200) (lf 102266058326154) (lf 102266058326154)) (node (lf 101553901350691461298454544) (lf 1008923976489762902) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162371) (lf 9150666050922397696102) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 123154631229524) (lf 6051207673089068548108) (lf 5570256915)) (node (lf 12282388627) (lf 9150395803058917769260) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 1008908579568877626) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440941) (lf 134700106776596) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236565) (lf 8412490002516081475612) (lf 7305793441184017317910) (lf 18143888236565)) (node (lf 4362592289) (lf 94566456573996) (lf 4362592289) (lf 4362592289)) (node (lf 15369789635) (lf 136347495596104) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 138001863180320) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 1116985075893731368) (lf 1103490773510832196) (lf 1335435)) (node (lf 10847144904496058220550) (lf 9150666010240467468316) (lf 1071965574777061424) (lf 10847144904496058220550)) (node (lf 113263322349706) (lf 9150666023434607001652) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 136347898544212) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 102263641948218) (lf 7231871349203642138632) (lf 112711552835717)) (node (lf 130303739076749) (lf 1008898681950765096) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 1117015865104990304) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 1103475376321282056) (lf 3227913) (lf 3227913))) (node (node (lf 10537312403) (lf 117656804900950) (lf 130851279208460) (lf 10537312403)) (node (lf 105015642742935) (lf 9150422824656682041388) (lf 105015642742935) (lf 105015642742935)) (node (lf 745501) (lf 8412634137495366893632) (lf 745501) (lf 745501)) (node (lf 3309881) (lf 138004682407956) (lf 3309881) (lf 3309881))) (node (node (lf 6375612447) (lf 100066027847708) (lf 1071964473789022234) (lf 6375612447)) (node (lf 15235326147) (lf 100067638755380) (lf 15235326147) (lf 15235326147)) (node (lf 1612353544697462822) (lf 1117015860944044104) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3482023) (lf 1130500274499485732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 94566456066055) (lf 1130517869235929162) (lf 4630814725)) (node (lf 26940786663433) (lf 6862999535715749363752) (lf 7969930296323065118788) (lf 26940786663433)) (node (lf 1062963875027697804) (lf 1026926280371372096) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859795) (lf 1117010363385987158) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1008911876090232843) (lf 7305793433487435923464) (lf 1187975)) (node (lf 62126769446957) (lf 1116985074618368040) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470487) (lf 864793389076840506) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195157) (lf 1130525561388253192) (lf 3195157) (lf 3195157))) (node (node (lf 14429642899) (lf 123154631475296) (lf 1071975467965939724) (lf 14429642899)) (node (lf 1405189058732654632) (lf 918828888023990316) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123710025162959) (lf 9150548936441364922432) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 1103496267982045206) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884652048) (lf 7896071240443822080028) (lf 972885277557686304) (lf 10625756950164884652048)) (node (lf 125358017388738) (lf 98962086887476) (lf 125358017388738) (lf 125358017388738)) (node (lf 16711999717) (lf 1117004865827668044) (lf 16711999717) (lf 16711999717)) (node (lf 3408255) (lf 1130496976098770982) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1237127) (lf 1026919680147488820) (lf 6124949611188743929864) (lf 1237127)) (node (lf 792726454291169416) (lf 100066833104936) (lf 1071978771601145944) (lf 792726454291169416)) (node (lf 16040714443) (lf 112162400534604) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 1117024657037197402) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 126452897726536) (lf 1071978766232436744) (lf 5435957257)) (node (lf 132503030800529) (lf 1008898683964227624) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804116066455) (lf 102260621869114) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277089) (lf 1130507969470382092) (lf 3277089) (lf 3277089))) (node (node (lf 14496727176) (lf 819747501627473948) (lf 1071971070456234004) (lf 14496727176)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 1026926276613275712) (lf 6510223393) (lf 6510223393)) (node (lf 3473749) (lf 1130512368456482842) (lf 3473749) (lf 3473749))) (node (node (lf 8338730055520019054755) (lf 918820093004709916) (lf 7969786163542802956324) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 98963160727604) (lf 127008023109831) (lf 127008023109831)) (node (lf 199018786078794) (lf 9150666036628746534988) (lf 199018786078794) (lf 199018786078794)) (node (lf 1008892087498440732) (lf 1103489672254357546) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 548883) (lf 92368037117992) (lf 1130522265537675312) (lf 548883)) (node (lf 125906229502117) (lf 85769021243420) (lf 7674737340853250474026) (lf 125906229502117)) (node (lf 50032947060803) (lf 1008905279691817012) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723467824) (lf 1080987063388209236) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1663115) (lf 126456052113510) (lf 882780298318970888) (lf 1663115)) (node (lf 24741897609229) (lf 7896071247040891846696) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 1080981570527821910) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227907) (lf 1103458883646619656) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 136348502523988) (lf 7674521151578461880332) (lf 14161191059)) (node (lf 3557187621) (lf 100067101442092) (lf 3557187621) (lf 3557187621)) (node (lf 15101272279) (lf 918839882200711232) (lf 15101272279) (lf 15101272279)) (node (lf 3211569) (lf 1130494775867523092) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 810733700471226396) (lf 7674737329858134196246) (lf 18143888187405)) (node (lf 12953567408) (lf 864791196093382708) (lf 12953567408) (lf 12953567408)) (node (lf 1035953273856082082) (lf 1026938369496236104) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408231) (lf 134704133701664) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 837764098019508268) (lf 1130517868833275972) (lf 1597603)) (node (lf 127004935774371) (lf 7084324435803647606824) (lf 7305793463174249873470) (lf 127004935774371)) (node (lf 44535388921869) (lf 918836590779400250) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 1117010363385856086) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 1116994971229945914) (lf 8191102041038283653128) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 92367433039912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933397) (lf 1117018064128245860) (lf 5704933397) (lf 5704933397)) (node (lf 3178765) (lf 1130507969201946632) (lf 3178765) (lf 3178765))) (node (node (lf 12147990677) (lf 125353654517850) (lf 7969732107153134878732) (lf 12147990677)) (node (lf 1107989974220161190) (lf 7896071249239915102252) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 696397) (lf 1008911876090396736) (lf 696397) (lf 696397)) (node (lf 3522875) (lf 137998775877654) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 1116992773615976476) (lf 999889283538255904) (lf 4228112407)) (node (lf 14161633475) (lf 864790090139303988) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 136347495776328) (lf 16040911047) (lf 16040911047)) (node (lf 3506547) (lf 1130511269615927332) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221568645) (lf 864790093561856052) (lf 1103500669920936016) (lf 13221568645)) (node (lf 2751766537) (lf 810740297540993064) (lf 1071975471724036164) (lf 2751766537)) (node (lf 5436465227) (lf 1116998272918945856) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 1035951066443415642) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 1035933476472012864) (lf 8191237149027105013768) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 9150548923247225389096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 9150449853951027707962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 1130484879725854732) (lf 3227927) (lf 3227927))) (node (node (lf 118209782145171) (lf 1080989264223535204) (lf 765693303332274196) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 9150503889449974857772) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269340830) (lf 1035933474257322048) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162443) (lf 134700509429786) (lf 3162443) (lf 3162443))) (node (node (lf 10625756967207516209168) (lf 864776897476165660) (lf 972886377069330464) (lf 10625756967207516209168)) (node (lf 1026932878448541828) (lf 1116991671688036404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711999657) (lf 1008918473160212556) (lf 16711999657) (lf 16711999657)) (node (lf 3539327) (lf 1130511269750145062) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40134926016521) (lf 1080962875676033076) (lf 7674476113383164837896) (lf 40134926016521)) (node (lf 58827831877675) (lf 1026920781873709096) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297862) (lf 112162400714828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 9150612004428334268512) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 112159246417996) (lf 6051198665889813790732) (lf 9731940489)) (node (lf 1080961228892078224) (lf 92367433318440) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076770979996205891734) (lf 963872580879171642) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162407) (lf 1130512367516958732) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 7895963154052764991516) (lf 130851950297110) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 94565114265644) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101313240) (lf 9150666030031676768320) (lf 15101313240) (lf 15101313240)) (node (lf 3424599) (lf 1130525562596212762) (lf 3424599) (lf 3424599))) (node (node (lf 55528357437477) (lf 963856087936303132) (lf 7674737337554715590692) (lf 55528357437477)) (node (lf 1035945575865442438) (lf 963869282344288308) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175177933) (lf 1026938369496236116) (lf 16175177933) (lf 16175177933)) (node (lf 1035913685262712860) (lf 1130514568553513002) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 1138821) (lf 1008898684836642856) (lf 1103490773108179006) (lf 1138821)) (node (lf 8412526040113757855906) (lf 8412724189696705167388) (lf 8191327239711350259754) (lf 8412526040113757855906)) (node (lf 99739700883462732043010058) (lf 8486529193584326639668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 125352782102612) (lf 16175194289) (lf 16175194289))) (node (node (lf 80999653353768227677749252) (lf 131953610285168) (lf 6125057697579801018376) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 864783494545932328) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353681) (lf 125356540199002) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293443) (lf 1130485978969063432) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 117657073041494) (lf 7969687071156861091852) (lf 12013756563)) (node (lf 99517816152213) (lf 1026920782142144556) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087627) (lf 1008911876090298432) (lf 6376087627) (lf 6376087627)) (node (lf 3326257) (lf 1103489670777962516) (lf 3326257) (lf 3326257))) (node (node (lf 10537353364) (lf 810733701947621404) (lf 7674755344256643710998) (lf 10537353364)) (node (lf 1581232) (lf 963870387895713844) (lf 1581232) (lf 1581232)) (node (lf 1603336999258325028) (lf 117656200593480) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 134705073340448) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 94564040146951) (lf 134706147917892) (lf 1409359877)) (node (lf 1035920284480454790) (lf 774711500924616744) (lf 7969885257028256448574) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 102266796064826) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 1008923971389489238) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 918839886428602432) (lf 7231916385199915925512) (lf 647185)) (node (lf 4228259887) (lf 8412634124301227360296) (lf 4228259887) (lf 4228259887)) (node (lf 5704818709) (lf 12214845546) (lf 5704818709) (lf 5704818709)) (node (lf 3326221) (lf 1130512367248523272) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 9329164378) (lf 7674638245168773726220) (lf 1237015)) (node (lf 9076653868811560468630) (lf 864785694911365164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 1080969471202066496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 1103475377260806166) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 7527109337371195686940) (lf 891809487940616224) (lf 12819095707)) (node (lf 46734412161093) (lf 8412580087702768582708) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 136347898544200) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424633) (lf 1130514568150859812) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 918833289358835764) (lf 138004682899536) (lf 11074183301)) (node (lf 11342766245) (lf 8412526037910170271784) (lf 1071971073811677254) (lf 11342766245)) (node (lf 6375989323) (lf 12214550600) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 123153758814298) (lf 8523817079) (lf 8523817079))) (node (node (lf 927828394321723526) (lf 1116998269764829248) (lf 8191246156226359771144) (lf 927828394321723526)) (node (lf 106114751766697) (lf 92366091010088) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110881991) (lf 102260621770810) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 134699569905676) (lf 3162395) (lf 3162395))) (node (node (lf 14563860629) (lf 1117019160754192486) (lf 7231916391796985692180) (lf 14563860629)) (node (lf 105015911276715) (lf 1026915279752036396) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 8412724209487914467392) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 1130494776270176282) (lf 3342667) (lf 3342667))) (node (node (lf 2886000675) (lf 1008892084880998428) (lf 6494001601647080685604) (lf 2886000675)) (node (lf 56630687899719) (lf 8265060178308352278580) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081577) (lf 1117004865827717196) (lf 16712081577) (lf 16712081577)) (node (lf 100066028249116) (lf 1103496269055787046) (lf 100066028249116) (lf 100066028249116)))) (node (node (node (lf 9740205152082650513412) (lf 102266795671559) (lf 6051207670890045292552) (lf 9740205152082650513412)) (node (lf 90068884478223274941366282) (lf 1116992774421282856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 123157516910676) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056379) (lf 123153758896224) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 1026932874555457612) (lf 7010429357724455305228) (lf 14026940553)) (node (lf 3959857203) (lf 7084360466799689891884) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1035930175722438714) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 1130517865075179532) (lf 3309863) (lf 3309863))) (node (node (lf 102815008792731) (lf 8855193845887406506012) (lf 7674584207470803320854) (lf 102815008792731)) (node (lf 106115691372703) (lf 1008900881645305900) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 1117004865827602504) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 134701314785312) (lf 3391835) (lf 3391835))) (node (node (lf 88253503491431971867082756) (lf 1035913683047972892) (lf 7969759143044550311974) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 963869283418030132) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 1117010363385823316) (lf 15906480301) (lf 15906480301)) (node (lf 1116978478555529244) (lf 1130522265135022122) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 155653) (lf 774711504212951080) (lf 1130511270421233712) (lf 155653)) (node (lf 125905692565667) (lf 963856088204754972) (lf 7674737338654227218470) (lf 125905692565667)) (node (lf 44535120437257) (lf 1035926877187555380) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108085454) (lf 7114276948) (lf 16108085454) (lf 16108085454))) (node (node (lf 106507) (lf 12214919240) (lf 8191029983444245594120) (lf 106507)) (node (lf 94569476931722) (lf 7896044225443127574568) (lf 94569476931722) (lf 94569476931722)) (node (lf 62127843385361) (lf 136351656640596) (lf 62127843385361) (lf 62127843385361)) (node (lf 210015244697662) (lf 1035953267077333092) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1812111379) (lf 9060434004) (lf 7969660049559096819724) (lf 1812111379)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 8412724206189379584058) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309867) (lf 138004682342412) (lf 3309867) (lf 3309867))) (node (node (lf 837755303000948874) (lf 774704903452196892) (lf 7305703369191469744150) (lf 837755303000948874)) (node (lf 105015844192414) (lf 9150620983040286703660) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181492323) (lf 126450682986568) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 138000520839200) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 92366090600455) (lf 1130522266477199422) (lf 1335431)) (node (lf 1368103) (lf 1035913684658733084) (lf 7674728336952530599984) (lf 1368103)) (node (lf 927853687049044106) (lf 9150620987438333214772) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16174948529) (lf 136347495776340) (lf 16174948529) (lf 16174948529))) (node (node (lf 112711552868493) (lf 102263910252602) (lf 1071946880394756104) (lf 112711552868493)) (node (lf 130303739125925) (lf 92364614467624) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898653840) (lf 12214845530) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3383707) (lf 1103472077786349576) (lf 3383707) (lf 3383707))) (node (node (lf 46732801187861) (lf 1026938372113596502) (lf 792710503452639244) (lf 46732801187861)) (node (lf 105015642841255) (lf 837764093523214380) (lf 105015642841255) (lf 105015642841255)) (node (lf 794715) (lf 918839882737614912) (lf 794715) (lf 794715)) (node (lf 3211577) (lf 1103496267847827476) (lf 3211577) (lf 3211577))) (node (node (lf 2214846491) (lf 918834390011314204) (lf 765696601867157530) (lf 2214846491)) (node (lf 13356277955) (lf 100067638591540) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1026943867054456904) (lf 1892455) (lf 1892455)) (node (lf 3408241) (lf 1103475378200330276) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 1080958477897957420) (lf 1130525565549002822) (lf 4630618117)) (node (lf 2751782949) (lf 9150359772062875484200) (lf 7674737355146901635140) (lf 2751782949)) (node (lf 130305886822541) (lf 963875885588070464) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 1026938371241181270) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 105562445135936) (lf 7305766411889671651336) (lf 647215)) (node (lf 35737416622121) (lf 1026913080728780840) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775720983) (lf 7527136375461634375738) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 1103500665089097736) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 1117015861950873696) (lf 7969885229540465754124) (lf 10256777031044682629126)) (node (lf 171528109326376) (lf 94566456295468) (lf 171528109326376) (lf 171528109326376)) (node (lf 69825364418639) (lf 8412679173491640680512) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162439) (lf 1103490770423824406) (lf 3162439) (lf 3162439))) (node (node (lf 999903581552459926) (lf 864776895194464284) (lf 130854634897440) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 918833285130944564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 1035940071327039564) (lf 135805189808295) (lf 135805189808295)) (node (lf 3416479) (lf 1130525563267301412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 98965106933812) (lf 5460866824533992112136) (lf 319495)) (node (lf 11879653541) (lf 864791195288076328) (lf 1071975472126689354) (lf 11879653541)) (node (lf 16040730831) (lf 131953610063944) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 126452293746778) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 117656804573256) (lf 1071971069650927624) (lf 5435957261)) (node (lf 132503030833297) (lf 1008898682622050344) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 918836584605384762) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 1130494775330652172) (lf 3178785) (lf 3178785))) (node (node (lf 14496743572) (lf 136348502573176) (lf 7969885233938512265236) (lf 14496743572)) (node (lf 1126004372998013082) (lf 8265105209906579554348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 1008911878103760960) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375445) (lf 1103489671180615706) (lf 3375445) (lf 3375445))) (node (node (lf 15235080355) (lf 8265060165114212745244) (lf 7969759141945038684196) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 1008905279020630068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549855912) (lf 9150593979034708475980) (lf 136355549855912) (lf 136355549855912)) (node (lf 85771235786780) (lf 138004682555430) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 286731) (lf 864783496760524840) (lf 1103496269726875696) (lf 286731)) (node (lf 125905692598437) (lf 1008892084881145884) (lf 8191327237512327004198) (lf 125905692598437)) (node (lf 12101460473106039078920) (lf 98964502954036) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 24696987728) (lf 1026943867054456916) (lf 24696987728) (lf 24696987728))) (node (node (lf 1155211) (lf 12214952026) (lf 6125012661583527231496) (lf 1155211)) (node (lf 1417261) (lf 864783492264230952) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 1026938374999277654) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3187075) (lf 1117019159881777254) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 125353386082388) (lf 7231799293808627335180) (lf 10134659219)) (node (lf 12550824099) (lf 810742499382820908) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 9150620990736868098106) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457325) (lf 137998641659924) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 774704904928591900) (lf 7453367393773962166294) (lf 18143888236557)) (node (lf 35738356162593) (lf 9150666019036560490540) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 8456405064) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 134703462531104) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 810742494416699399) (lf 1130512371275055172) (lf 1597579)) (node (lf 10847144907794660253702) (lf 1116978477951549468) (lf 1071971072335282224) (lf 10847144907794660253702)) (node (lf 1679437) (lf 1116991672091082804) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 1008923970718351446) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 102261695397899) (lf 7305658325498614562824) (lf 112711552966797)) (node (lf 792728653582860428) (lf 1026913080728682536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 123157517156448) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 1130496974085505032) (lf 3260681) (lf 3260681))) (node (node (lf 12147925139) (lf 117657073336406) (lf 6125057699778824273932) (lf 12147925139)) (node (lf 135802505322663) (lf 837764097147093036) (lf 135802505322663) (lf 135802505322663)) (node (lf 794709) (lf 9150503900445091135552) (lf 794709) (lf 794709)) (node (lf 3359035) (lf 1103466581167652886) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 1026920781068402716) (lf 7969885237237047148570) (lf 2080595991)) (node (lf 13624729795) (lf 9150422829054728552500) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 123153758814280) (lf 16040911075) (lf 16040911075)) (node (lf 3359091) (lf 1103486373316771876) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 94567060717612) (lf 1130522267282505802) (lf 9463472261)) (node (lf 2751782921) (lf 7084360464600666636328) (lf 8191291225207982391364) (lf 2751782921)) (node (lf 1062962225558880396) (lf 1035933479626129472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 9150666042126304673878) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 1008911878976176192) (lf 7453367386077380771848) (lf 1302673)) (node (lf 62125695672337) (lf 92367433138216) (lf 62125695672337) (lf 62125695672337)) (node (lf 65427317907527) (lf 8265006138411358617658) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227925) (lf 134706147426312) (lf 3227925) (lf 3227925))) (node (node (lf 12282224791) (lf 1035953267681312868) (lf 1071939184618553364) (lf 12282224791)) (node (lf 1531963) (lf 8265060173910305767468) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 963875881829974080) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293511) (lf 1130517865746268182) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516225564) (lf 864776896402423836) (lf 999906875724562464) (lf 10625756967207516225564)) (node (lf 112163408068740) (lf 1008905279020531764) (lf 112163408068740) (lf 112163408068740)) (node (lf 15504023721) (lf 112158642438220) (lf 15504023721) (lf 15504023721)) (node (lf 3441023) (lf 1130500274633703462) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1368199) (lf 1026919680415924276) (lf 7231754255613330292744) (lf 1368199)) (node (lf 1400875) (lf 963870387090407464) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 963882482657837132) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 136347898544218) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 136348502523976) (lf 5534689831825006821388) (lf 3288604689)) (node (lf 132504104607889) (lf 9150611973642008690728) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571270) (lf 1008908577555513402) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293473) (lf 1103489670241091596) (lf 3293473) (lf 3293473))) (node (node (lf 1269787) (lf 7084306414808068325404) (lf 1071975468502810644) (lf 1269787)) (node (lf 35738356244527) (lf 963864886713696300) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287299617) (lf 1035933475868033088) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 1130514567479771162) (lf 3490133) (lf 3490133))) (node (node (lf 1351717) (lf 8855355975473992138780) (lf 8191147092427720228900) (lf 1351717)) (node (lf 963883583311200390) (lf 1080962874132299828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 199018786078762) (lf 1117004866230616140) (lf 199018786078762) (lf 199018786078762)) (node (lf 1008892087766876188) (lf 1130511270018580522) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 548899) (lf 963862688294420520) (lf 1130525564072607792) (lf 548899)) (node (lf 125905692565637) (lf 1080949679992815644) (lf 7969885246033140170794) (lf 125905692565637)) (node (lf 58829979623499) (lf 8855446060660679245876) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723467824) (lf 1117015860944044116) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1155085) (lf 12214919274) (lf 891787497707929608) (lf 1155085)) (node (lf 26941055082509) (lf 864783493472190504) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 1117010367546851414) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 1130480481410842632) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 136348770959444) (lf 1071939184081682444) (lf 10403111059)) (node (lf 3557187605) (lf 100067101540396) (lf 3557187605) (lf 3557187605)) (node (lf 16711885015) (lf 105558754000960) (lf 16711885015) (lf 16711885015)) (node (lf 3244337) (lf 1130496974890811412) (lf 3244337) (lf 3244337))) (node (node (lf 1946329101) (lf 810733700873879580) (lf 7969885235038023893014) (lf 1946329101)) (node (lf 12953567408) (lf 100067638313012) (lf 12953567408) (lf 12953567408)) (node (lf 1876069) (lf 1035945568885194824) (lf 1876069) (lf 1876069)) (node (lf 3424615) (lf 138002668584992) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 864785695783780396) (lf 1103500669115629636) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 774711499716657192) (lf 7674728344649111994430) (lf 127005875314855)) (node (lf 42336231399437) (lf 102266795884602) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 117656200626262) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980775231620) (lf 1116994971498381370) (lf 1071947979906400264) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 918826688598081576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973385285) (lf 125356540412004) (lf 5973385285) (lf 5973385285)) (node (lf 3195149) (lf 1103489669972656136) (lf 3195149) (lf 3195149))) (node (node (lf 12147925125) (lf 136348502523994) (lf 7969759128750899150860) (lf 12147925125)) (node (lf 1107989974220161174) (lf 864785692495446060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 696349) (lf 1026926274868314176) (lf 696349) (lf 696349)) (node (lf 3244351) (lf 1103472078725873686) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 100066028142620) (lf 130853024088096) (lf 6375596055)) (node (lf 15235375299) (lf 7896071253637961613364) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 8456585288) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 1103490771363348516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 864790093830291508) (lf 1130522267685158992) (lf 10000375941)) (node (lf 3288670217) (lf 7896017203845363302440) (lf 7674755370644922777670) (lf 3288670217)) (node (lf 5436465223) (lf 105565331112000) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 123152416637018) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 1035933476740448320) (lf 1071964472581062664) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 963862687690440744) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511405016791359471638) (lf 864793391492759610) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 1130485979237498892) (lf 3277079) (lf 3277079))) (node (node (lf 118209782210711) (lf 1117018061242564708) (lf 882786895388737556) (lf 118209782210711)) (node (lf 1414164371814629402) (lf 963864884029325356) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269275294) (lf 105560230543424) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195211) (lf 137999044313114) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 918820090991411228) (lf 130855171833888) (lf 1335331)) (node (lf 125358017388676) (lf 98964502806580) (lf 125358017388676) (lf 125358017388676)) (node (lf 16712081637) (lf 1026932871938129996) (lf 16712081637) (lf 16712081637)) (node (lf 756690508365234204) (lf 1103490771497566246) (lf 756690508365234204) (lf 756690508365234204)))) (node (node (node (lf 9740061023700435124228) (lf 1116991672695062580) (lf 1071933686255026184) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 1035927981128466472) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 1117004869988712524) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 1026943868799320160) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 112159514853452) (lf 6124985642184786214924) (lf 11879456909)) (node (lf 1080969475564863632) (lf 9150666016837537234984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002144061472918) (lf 8265105217603160948794) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211559) (lf 1103492968776024076) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 756690505345335324) (lf 6125057705276382412822) (lf 85232590831888008332066826)) (node (lf 11732696719070832476190) (lf 1116987273641672748) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101313232) (lf 1116998269160849472) (lf 15101313232) (lf 15101313232)) (node (lf 3473751) (lf 138004682457114) (lf 3473751) (lf 3473751))) (node (node (lf 55528894308389) (lf 85767947452444) (lf 1071965573971755044) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 8265105214304626065460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177901) (lf 1035945568885194836) (lf 16175177901) (lf 16175177901)) (node (lf 1035913685531148316) (lf 1103496269324222506) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 1204357) (lf 1026913083077722152) (lf 1130512370872401982) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1008892085552283676) (lf 1071975469979205674) (lf 8412490009117514285188)) (node (lf 99740291179273090748661770) (lf 8855464075059188760628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507191877809) (lf 126450951569492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000833945388945089052676) (lf 136351656763512) (lf 6493992579054663139336) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 8855301938875533361192) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898670284) (lf 126456051843162) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3318163) (lf 1103466580228128776) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 1071941383104970764) (lf 14161240211)) (node (lf 134152566751396) (lf 100067101720620) (lf 134152566751396) (lf 134152566751396)) (node (lf 6376087579) (lf 1026926274868215872) (lf 6376087579) (lf 6376087579)) (node (lf 3375413) (lf 1130511268542185492) (lf 3375413) (lf 3375413))) (node (node (lf 10537353356) (lf 810733703289798684) (lf 1071967772055519254) (lf 10537353356)) (node (lf 1597507) (lf 100067638460468) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 123151745499208) (lf 195719848296484) (lf 195719848296484)) (node (lf 3441003) (lf 138003608223776) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 94567060422700) (lf 138004682801220) (lf 2483101701)) (node (lf 1035927981128999046) (lf 8264916056523206393896) (lf 7969930293024530235454) (lf 1035927981128999046)) (node (lf 112713566560397) (lf 1116994974384062522) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 8855446079352376918102) (lf 2056439) (lf 2056439))) (node (node (lf 385035) (lf 105562176651328) (lf 7305703361494888349704) (lf 385035)) (node (lf 3154468903) (lf 9150503887250951602216) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 1117024661198012528) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 1103492968507588616) (lf 3162383) (lf 3162383))) (node (node (lf 1252017190627065862) (lf 1026943869403299936) (lf 7969786150348663422988) (lf 1252017190627065862)) (node (lf 4362510377) (lf 94563637723180) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701915) (lf 1116998268757901376) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522881) (lf 1130496975025029142) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 837755298235498524) (lf 972874282441244704) (lf 14966579355)) (node (lf 55530505183301) (lf 8486367063997741006900) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 963882476215369804) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 1103496268921569316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 98965106884660) (lf 1103503968992739416) (lf 13221666949)) (node (lf 97318121824393) (lf 810740299017388072) (lf 8191327255104513048646) (lf 97318121824393)) (node (lf 6375989319) (lf 123157516910664) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 1080989262411497562) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1116998270033264704) (lf 1071965572092706824) (lf 1187857)) (node (lf 97318390276241) (lf 1116985074618417192) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804653084887) (lf 1008908577555415098) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195163) (lf 137998104789004) (lf 3195163) (lf 3195163))) (node (node (lf 14563860617) (lf 126452897923174) (lf 1071953478269927444) (lf 14563860617)) (node (lf 105015911276699) (lf 1080958476085788716) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338137) (lf 8486511185782886891584) (lf 6510338137) (lf 6510338137)) (node (lf 3178833) (lf 1103475377529241626) (lf 3178833) (lf 3178833))) (node (node (lf 11208532131) (lf 1116978477548503068) (lf 7305658340891777351716) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 8412634130898297126964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355549855972) (lf 112158642487372) (lf 136355549855972) (lf 136355549855972)) (node (lf 837755301926486044) (lf 1130517866820010022) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 9740205152083120300038) (lf 102266796335162) (lf 6124994647185017716744) (lf 9740205152083120300038)) (node (lf 90068884532267570048622602) (lf 100066833449000) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750395977) (lf 125356540198996) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056429) (lf 9150666047623862812768) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 1080976069815566412) (lf 7231790286609372577804) (lf 14027202705)) (node (lf 3959840787) (lf 810742495758942252) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603593) (lf 102261695660090) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326247) (lf 1103500665357533196) (lf 3326247) (lf 3326247))) (node (node (lf 102814874558611) (lf 9150341751067296202780) (lf 8191102048734865047574) (lf 102814874558611)) (node (lf 105015911309471) (lf 8855446056262632734764) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 117653516222536) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 137999849668640) (lf 3277151) (lf 3277151))) (node (node (lf 88255274378863047984037892) (lf 85769021194268) (lf 7969786164642314584102) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 9150548929844295155764) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080994217999302828) (lf 117656200593492) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1116978478823964700) (lf 1130525563669954602) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 286725) (lf 810740301231980584) (lf 1103490772168654896) (lf 286725)) (node (lf 125906229436579) (lf 8412679153700431380508) (lf 8191246172719034187814) (lf 125906229436579)) (node (lf 48933166948361) (lf 98963160776756) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436235982) (lf 131948912263252) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 221195) (lf 112162400985164) (lf 1071939183813246984) (lf 221195)) (node (lf 102266125508746) (lf 837761895707918376) (lf 102266125508746) (lf 102266125508746)) (node (lf 101553310987325458780586000) (lf 12214845524) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563509310) (lf 9150666049822886068324) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812127763) (lf 9328869460) (lf 8191020978444014092300) (lf 1812127763)) (node (lf 12550856883) (lf 8486313016404165951532) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 1008908578226700346) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375405) (lf 1130485979774369812) (lf 3375405) (lf 3375405))) (node (node (lf 837756402512576650) (lf 7895981168451274506268) (lf 1071953478404145174) (lf 837756402512576650)) (node (lf 1581121) (lf 1035922480751755308) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 7114227784) (lf 6913024035) (lf 6913024035)) (node (lf 3391845) (lf 138001460477984) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 92368305733672) (lf 1130525565012131902) (lf 1597575)) (node (lf 10846892702916925472774) (lf 1116978477548781596) (lf 7674737344151785357360) (lf 10846892702916925472774)) (node (lf 113263389532298) (lf 1116991671688314932) (lf 113263389532298) (lf 113263389532298)) (node (lf 1085498367919390896) (lf 8456585300) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95118293049477) (lf 1035930178205564986) (lf 6272640657369000624136) (lf 95118293049477)) (node (lf 97318390243469) (lf 963862685005971496) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1026943872557416544) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 1130493675550572552) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122309) (lf 1117010364392734806) (lf 972854491231813644) (lf 46732801122309)) (node (lf 105015642841239) (lf 837764094731173932) (lf 105015642841239) (lf 105015642841239)) (node (lf 745557) (lf 918839883140268096) (lf 745557) (lf 745557)) (node (lf 3227961) (lf 1130517865612050452) (lf 3227961) (lf 3227961))) (node (node (lf 2214846487) (lf 100066027798556) (lf 936833390257373210) (lf 2214846487)) (node (lf 13624713411) (lf 1080963978207559732) (lf 13624713411) (lf 13624713411)) (node (lf 1612353544697692230) (lf 1035951066443415624) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3441009) (lf 1130496975964553252) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483200005) (lf 1116987274648551468) (lf 134706147934278) (lf 2483200005)) (node (lf 22542605918217) (lf 774711503340535848) (lf 7969885260326791331908) (lf 22542605918217)) (node (lf 1062963875027697860) (lf 105565330817088) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056403) (lf 9150621006130030886998) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 1008911876090232839) (lf 7674701293364533772296) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1035920280117739560) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 864793388674187322) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 1130522262853320712) (lf 3326223) (lf 3326223))) (node (node (lf 10671546515) (lf 1117015862219309152) (lf 1071965572361142284) (lf 10671546515)) (node (lf 171531867521076) (lf 918828887621337132) (lf 171531867521076) (lf 171531867521076)) (node (lf 69825364418591) (lf 8486466149786613104704) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211591) (lf 1130512368188047382) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 7527136358968959959068) (lf 891820483057057824) (lf 53330676293661)) (node (lf 125907840311491) (lf 98961684234292) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 112157300260940) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359103) (lf 134706147655716) (lf 3359103) (lf 3359103)))) (node (node (node (lf 581639) (lf 1008905281637974068) (lf 5534653800828964536328) (lf 581639)) (node (lf 11342749833) (lf 100066833006632) (lf 1071975472529342544) (lf 11342749833)) (node (lf 13893198023) (lf 136351656640584) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 136347495776346) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 123154362794056) (lf 8191327221019652587528) (lf 2214731785)) (node (lf 106114751733905) (lf 8855446054063609479208) (lf 106114751733905) (lf 106114751733905)) (node (lf 135804653068487) (lf 918836585679126586) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 1130496974353940492) (lf 3211553) (lf 3211553))) (node (node (lf 118757323341960) (lf 6346436651858344083484) (lf 1071965572898013204) (lf 118757323341960)) (node (lf 1126002723126591642) (lf 963864885371519020) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332689952801) (lf 8486529200181396406336) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391829) (lf 1130511268944838682) (lf 3391829) (lf 3391829))) (node (node (lf 12013887651) (lf 8412634117704157593628) (lf 7231916400593078714404) (lf 12013887651)) (node (lf 127007486173379) (lf 1026919677798547508) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355549839528) (lf 1008918475173527628) (lf 136355549839528) (lf 136355549839528)) (node (lf 85770967400476) (lf 1130500274902138922) (lf 85770967400476) (lf 85770967400476))))) (node (node (node (node (lf 548875) (lf 92368037019688) (lf 1130517867491098672) (lf 548875)) (node (lf 99517145063557) (lf 1026906483659063324) (lf 7969786166841337839658) (lf 99517145063557)) (node (lf 1663051) (lf 8412724202890844700724) (lf 1663051) (lf 1663051)) (node (lf 24696987696) (lf 1035951066443415636) (lf 24696987696) (lf 24696987696))) (node (node (lf 1269899) (lf 123157517230176) (lf 1071941382836535304) (lf 1269899)) (node (lf 26941055131685) (lf 7527136365566029725736) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573325) (lf 1035945574254035030) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 136347898544234) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 126452897726548) (lf 7305586270103599759372) (lf 10403094675)) (node (lf 12550824083) (lf 837769597792239660) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438565960) (lf 102263037968442) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522861) (lf 1103472078591655956) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 774704906270769180) (lf 7674728322658879438870) (lf 15944730714125)) (node (lf 4362477601) (lf 1080958477025542188) (lf 4362477601) (lf 4362477601)) (node (lf 15504007363) (lf 117653784674376) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 138001997414432) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 810742499986800684) (lf 1103492972534120516) (lf 1335443)) (node (lf 10847144907794593103878) (lf 6641602578033813061672) (lf 8191327243009885143088) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 864793395250855994) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 1026938369496268886) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 102263910383674) (lf 7674593206973476683784) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 92366090862632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 125356540248164) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 1103478674856214536) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626131) (lf 123154631229530) (lf 6272631652368769122316) (lf 99516339626131)) (node (lf 135801968320663) (lf 864785691287486508) (lf 135801968320663) (lf 135801968320663)) (node (lf 794701) (lf 963875879145603136) (lf 794701) (lf 794701)) (node (lf 3391803) (lf 1130488178931875862) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 1035927980323160092) (lf 1071965573300666394) (lf 4228112411)) (node (lf 14161600707) (lf 864790089333997620) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 1117018059967332424) (lf 15504007335) (lf 15504007335)) (node (lf 3391859) (lf 1130507971080994852) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 94567329153068) (lf 1130525565817438282) (lf 10000343173)) (node (lf 3288670245) (lf 810740296735686696) (lf 1071971073677459524) (lf 3288670245)) (node (lf 1062963875027648652) (lf 105565330948160) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 1117010363788755030) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 1026926277217255488) (lf 7674728314962298044424) (lf 1695889)) (node (lf 62126769446953) (lf 8265105207707556298792) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 864793390150582330) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 138004682309640) (lf 3162391) (lf 3162391))) (node (node (lf 14429708439) (lf 1035953267949748324) (lf 6272586620770541846548) (lf 14429708439)) (node (lf 34638576115755) (lf 8412634126500250615852) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269340878) (lf 1008911876090445888) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342663) (lf 1130525562327777302) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919820304) (lf 8265006121918684200988) (lf 130855037599776) (lf 87046201075363972919820304)) (node (lf 1026932878448541828) (lf 1026919677798449204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081639) (lf 963882476483821644) (lf 16712081639) (lf 16712081639)) (node (lf 3473791) (lf 1130507971215212582) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1630343) (lf 1035926879402246196) (lf 7305541231908302716936) (lf 1630343)) (node (lf 32438747504683) (lf 100066833154088) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 112162400583756) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 8486529217773582450784) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 136348770959432) (lf 5682263784414951669772) (lf 5436088337)) (node (lf 864788446778294416) (lf 1026913082473742376) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8191327264458147414166) (lf 1116994970223018042) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178789) (lf 1130511268005314572) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 7527028272577902870556) (lf 7305604289999667413014) (lf 50031738724379)) (node (lf 69823350956091) (lf 1008900880974168108) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025179345) (lf 1116998268758081600) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359063) (lf 1130517866014703642) (lf 3359063) (lf 3359063))) (node (node (lf 55528894275619) (lf 9150503880653881835548) (lf 7305793448880598712356) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 1116991671688134708) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 199018785882154) (lf 117653784674388) (lf 199018785882154) (lf 199018785882154)) (node (lf 1026906486007955484) (lf 1103490771766001706) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368305602600) (lf 138004682637360) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1116978477548650524) (lf 1071965574374408234) (lf 125906229436549)) (node (lf 58829979639883) (lf 9150593965840568942644) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 123153758814292) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740152582149) (lf 12214952042) (lf 936823494652723208) (lf 24740152582149)) (node (lf 1351106279510458404) (lf 8265006128515753967656) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085556881) (lf 117659959017558) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 1130484879457419272) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 9060728916) (lf 6051225687487578062860) (lf 12013723795)) (node (lf 3557072917) (lf 963870387358842924) (lf 3557072917) (lf 3557072917)) (node (lf 16711950553) (lf 963875879145504832) (lf 16711950553) (lf 16711950553)) (node (lf 3260721) (lf 1130500273425743892) (lf 3260721) (lf 3260721))) (node (node (lf 86322065875085) (lf 8264952078723155656732) (lf 8191246163922941165590) (lf 86322065875085)) (node (lf 1581246) (lf 918834391621926964) (lf 1581246) (lf 1581246)) (node (lf 195719848542276) (lf 117654858416200) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457383) (lf 134704670638112) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 94567060275244) (lf 1130522266879852612) (lf 1089541)) (node (lf 127005875298467) (lf 774711500521963560) (lf 7969876249829001691198) (lf 127005875298467)) (node (lf 44535388872717) (lf 102266795933754) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 8412724221582542372950) (lf 2007267) (lf 2007267))) (node (node (lf 253969) (lf 105562176553024) (lf 7453250292487068925960) (lf 253969)) (node (lf 3288719403) (lf 918826689000734760) (lf 3288719403) (lf 3288719403)) (node (lf 5973385237) (lf 1117019163639873638) (lf 5973385237) (lf 5973385237)) (node (lf 3244301) (lf 1130511267736879112) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626117) (lf 136348770959450) (lf 1071950179198124044) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 864785693569187884) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 630813) (lf 1035933474257272896) (lf 630813) (lf 630813)) (node (lf 3277119) (lf 1130493676490096662) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 7084387479601361141788) (lf 130853292556320) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 864790090541957172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15503777959) (lf 1117024657037197384) (lf 15503777959) (lf 15503777959)) (node (lf 3375481) (lf 1130512369127571492) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 98965106786356) (lf 1130525566220091472) (lf 11074117765)) (node (lf 97318121824421) (lf 810740297943646248) (lf 7969930297422576746566) (lf 97318121824421)) (node (lf 6376005711) (lf 12214501448) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 1080987063388209242) (lf 2007221) (lf 2007221))) (node (node (lf 1695879) (lf 1080969472745799744) (lf 7674737322161552801800) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 1008898681950912552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610110882003) (lf 102260219117626) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293463) (lf 1103466580496564236) (lf 3293463) (lf 3293463))) (node (node (lf 7896026205551422750854) (lf 126453166194790) (lf 130851816079380) (lf 7896026205551422750854)) (node (lf 1414164371814563866) (lf 94564040474668) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926440472734) (lf 1116998268757950528) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260747) (lf 1103472078994309146) (lf 3260747) (lf 3260747))) (node (node (lf 2617548835) (lf 85767544700956) (lf 130855843004448) (lf 2617548835)) (node (lf 1630279) (lf 918833285667848244) (lf 1630279) (lf 1630279)) (node (lf 16175112361) (lf 112157300310092) (lf 16175112361) (lf 16175112361)) (node (lf 774704907143184412) (lf 1130512369261789222) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 9740205138888510980100) (lf 1116991672963498036) (lf 5682272789415183171592) (lf 9740205138888510980100)) (node (lf 58827831861283) (lf 100066833285160) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750412361) (lf 117659958689876) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130777) (lf 8855473106447699329120) (lf 16712130777) (lf 16712130777))) (node (node (lf 14026940557) (lf 963882479503720524) (lf 6272559594774731063308) (lf 14026940557)) (node (lf 1080969475564830864) (lf 1116985075021316136) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9076798001593970114710) (lf 9150548933142830039098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 1130514566540247052) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 8264898035527627112476) (lf 7231862349700968775702) (lf 85232590957989897477251082)) (node (lf 106115691405495) (lf 94566456442924) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709958062288) (lf 112155823800392) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490135) (lf 134701180551200) (lf 3490135) (lf 3490135))) (node (node (lf 55528894341157) (lf 1008892084881096732) (lf 8191291207615796346916) (lf 55528894341157)) (node (lf 44535120453701) (lf 8412679166894570913844) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 117654858416212) (lf 15906676941) (lf 15906676941)) (node (lf 85771235967004) (lf 1130517867088445482) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1335429) (lf 1026913083346157608) (lf 1130514569895690302) (lf 1335429)) (node (lf 8412526037914533249156) (lf 9150593952646429409308) (lf 7969849220534656024624) (lf 8412526037914533249156)) (node (lf 99740291233317385788735498) (lf 9150611980239078457396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177937) (lf 1080990361923141716) (lf 16175177937) (lf 16175177937))) (node (node (lf 81000834017446539126980612) (lf 12214919294) (lf 7305649318299359805448) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 9150449844055423057960) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 12214681690) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3350935) (lf 1130488177992351752) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 1008923970718318603) (lf 738667307118886924) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 1116992774689718316) (lf 134152566751380) (lf 134152566751380)) (node (lf 6107521051) (lf 1035933474257174592) (lf 6107521051) (lf 6107521051)) (node (lf 3391797) (lf 1103490770289606676) (lf 3391797) (lf 3391797))) (node (node (lf 86321998758028) (lf 837769596718497820) (lf 1071971070590451734) (lf 86321998758028)) (node (lf 4765294659) (lf 1008906384169500724) (lf 4765294659) (lf 4765294659)) (node (lf 15906676901) (lf 131948912263240) (lf 15906676901) (lf 15906676901)) (node (lf 3457387) (lf 16846274592) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 94567328858156) (lf 1130514570432561222) (lf 4630585349)) (node (lf 1035927981061849222) (lf 8486276985408123666472) (lf 1071971073274806334) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 105565330669632) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 9150593984532266614870) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 105562445086784) (lf 7674638242969750470664) (lf 385031)) (node (lf 4228243499) (lf 963862685006069800) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 131953610178672) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 1130514566271811592) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 1026943869671735392) (lf 1071953477733056524) (lf 10256777031044682629126)) (node (lf 8120705077) (lf 963864884029227052) (lf 8120705077) (lf 8120705077)) (node (lf 69825498701911) (lf 105561572671552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 1130500273559961622) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 837755298638151708) (lf 130853695258656) (lf 12819095703)) (node (lf 55531042054213) (lf 864790091615698996) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 112156226519116) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473785) (lf 1130517866685792292) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221798021) (lf 98965375320116) (lf 134706148081752) (lf 13221798021)) (node (lf 11879653543) (lf 9150395800859894513704) (lf 1071975471858253894) (lf 11879653543)) (node (lf 14027448523) (lf 125356540198984) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 1117018059967332442) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 105562176995392) (lf 7674755336560062316552) (lf 1140957193)) (node (lf 132503030833321) (lf 92367433187368) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 1080966172667084858) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244315) (lf 1103472078054785036) (lf 3244315) (lf 3244315))) (node (node (lf 14563844233) (lf 131950724382826) (lf 8191237155624174780436) (lf 14563844233)) (node (lf 105015911211163) (lf 1116987273641623596) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338129) (lf 1008911876761583680) (lf 6510338129) (lf 6510338129)) (node (lf 3211601) (lf 1130496975293464602) (lf 3211601) (lf 3211601))) (node (node (lf 11476967587) (lf 918820091528314908) (lf 7674593222366639472676) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 9150503893848021368884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664420122792) (lf 8412724216084984234060) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 864776899422322716) (lf 1130522264866586662) (lf 864776899422322716) (lf 864776899422322716)))) (node (node (node (lf 11342520453) (lf 105565331185728) (lf 7231799291609604079624) (lf 11342520453)) (node (lf 90068884532267569981440010) (lf 7084387486198430908456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843418185) (lf 126456051843156) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007277) (lf 1080987064327864416) (lf 2007277) (lf 2007277))) (node (node (lf 936845489248239752) (lf 1117004867103031372) (lf 7305577262904345001996) (lf 936845489248239752)) (node (lf 12282405043) (lf 810742496564248620) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 1080966172667232314) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 1103503963892465676) (lf 3195179) (lf 3195179))) (node (node (lf 6862900449933387776138) (lf 6641602571436743295004) (lf 1071947980845924374) (lf 6862900449933387776138)) (node (lf 105565935583414) (lf 9150593961442522431532) (lf 105565935583414) (lf 105565935583414)) (node (lf 7181475939) (lf 6040485960) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 134701583253536) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414891845003001860) (lf 1080949679992766492) (lf 8191147093527231856678) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 963869284760207412) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957436235982) (lf 123151745499220) (lf 131957436235982) (lf 131957436235982)) (node (lf 774711497837576199) (lf 138004682588202) (lf 774711497837576199) (lf 774711497837576199)))))))
set_option maxRecDepth 524288 in
private def p40183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c1cd92f1030e0074017810f043a3cac18f8fc9062e28ba978cf9f03123dd40ce819b020e015407a813d01b602cc17986cf09221a3482d86e5148303bc0e44a31900a19ec5188a3b12ce060c9784803948219ec518880526263ffc13a82770ffe20044018a3b044606fc9858f7502de259c7cf819d0336015498b839b037e19ec07a838501b602cc179832b08a212447f2905b044e03bc98dc6fb2633031c34e86c4a62f06fc98ac67b07014c2e33d930aa62719ec1434223a6223e7a10dc21b003e088a988c1a30cf606940d38f751ea24c3e047930aa61b076c113530b822a061a984c2d1260f031c982c71126071f0435e4a3581e20b44388868d0d7a031c229845516fd10362068b45146a290c33d837f0cfa191431a838501a203640d181c3037e06ec14390631ea23dd47ff8063020e4bbc828842b074e168c980c26507354bbe7ba8f9f252e2e1c043867b0a422dcc5938275131205d40ce819b0dba1b8402a80b30d221a6421686bf0eae106c06383a101de40f4220905aa52f06240c5818d1e563c145c4c055015d2e1e22e845b16ff412495e9050968b19ec06a8384946b1034521867b070a070c0df906316763b3c51a86470c7a291c51d85410a7a28e451e851309e12cee59d8082948719ec51fc0cd070928d6129824d1f923f94423c06d0f53077411c44a5894a1a12352c0691689103620685d90d4a3b3c0348b3b16891a96206836b0baa172c3528a43146a291c51f8b8714811a9612682531fca3f24351c06d03ba08ea350c6a30f5110362068b9117120dac5a188471d9e4a5c52286a50b922e142c2866116fe1e5435087cd0d092dfe2d392ef0b511a965228b9106d62e3412a90170c1e0bcc3d180fd0d4a416c3e384830d122dfc94dc5390ae94a5e2eb85cd171a2e145c3c5850cc21a143e387cd0d4a1a843d187950c1a0ffc2d34847908e2cec5a28269202e3e7c1cd838f16712d1633d929a881b4a5c27c867b06d64bb4426840d0cba197c5c38b6d0b9217345238b451d9e2cec94dc083019a2e3e07c8b8187360e025a2cb8f168a191c31e851302a22e04241905b253613dc2db824d1fc92cee33e86450c6a014402985a2881b0dac94b84f925da2d145c5884d0cfa19d43db87bf0d4a1a8c3c8875116762e3c2eb85c9148e2e1c2c285a70b524bbc767840d08ea0fdc313903d01f2014c041440d9d9e19f4322863520b6103407d83b9010601442d152ef87fe092c82d8625202d2cee94b84f90cea1eec35087a70f6e1a941b592ed168a183c30682c309062e049778b870b9a291c167839b16754bbe3c88b45171616142d383db0a262db2976c65b0d0a4a069408674a52f4bbc976929717114bf6010803304314a5e977906116862e4494b8b8d0bae17245c286610b0a4bf43e686a10f2a169c20083fd07f23b3c82d903d25ff014c94952fd97224bee1b58684a52f4bbc5ba8b9106d6191c31e92970c1a1e8c35287990f8e1a2434285390a8218a45b585eb09e214840df815325f34bdc7ba5297908e2d0c830867d08ea0ff4201840908fe120c824903d1d9e2d4c5bf92bd252e014c22585cd25e703cc04152efa5de05448308b3fa5e62cfc27f8b3ca5e7141497952f78cf64bd60478186a5df4bbc5b852f182de3dd2977d0610c8e18f41958f5125de4bc427990490a9e131c8318b6516c614f45b652f180da19f432286350b6e4bc401983a50476096c2d152f18c8e18f41f783f108da13c2977c06d0cfa191431a92f1046a098412d8ecf0b464a5c97752f1a0c23d44323863d25e213cc82484c7167e4bce2858b54a5e301b433e86450c6a16dc94b823b03ba168a94bc3a5252e0fbc2368570a5df3d4483086470c7a13cc82484c708022cfa5b8c6490c7a0cda0f2c1e516e14bb631e86350cf14bae33d860901b20e020f2c52716b5078e0f181e50ca14ba696380daa5cf02040b452e582a20cda971c65d0ce94b8632d86868e3f1f1438f52df82664b6e32b92daa5bb19941ed84d0a5b70bfc18f52d983860e0296bc66b25a14b5633486530a2a19e2969c1330ca60c0418f52d18ca619e23b4c7bd0ed14b3e18f805b04394b363b2876f8f921dba965c67b06c60d941868284a5930bb406d4593805e00c42c952c781460672962c6450c6e1a02961c683094b18343e387c90f45127624e80cf09494b061b392bf8122077c1424423875a108a95ec09308ce0eb421552bb8cae0c7295cc6f30f821c421b3c67b06cd4ade3a592b58f421b52959c30106394ac606980d700694abe037846707d94ab6234842aa55711c406d52a98c7e192c27852a788c6128a952c5e70bc2199c33c52a380d203e41318082a54301a41338082a53f0f74243929d8e8a13d63e0875c8847024c233842289df13d432084eea537118c25180cd0aa94a6675f85211d954a4604983a725214a5e230855380de0e941f7454f8aa603642a7529588c2128a949c06901f6020a948c43908be108a947c46107d94a3610b820700694a2e3dc87878f8a1e1a944c6470c724a1e2fd8680a50b193c3208235066d4a0e3278641037206ec19a52818f6e49fe3e487c6a4fb04740c0527b8596185293cc1e1047d49de93b85030a0a346a93bcd170a1a350a93ad275068629c42818a6ca4eb31142818c48a4e70d0c53c527185960a5a937c47f09063792936c3db0815) (ReplayFast.packedGroup 6 0x6340838063170e4c4441d80c7027a1b3c368868d0d221b9436e81cb02ea05cc29e8275145100060f28f9f1e0a0a3433d8381070e00040c4818d15f23dd2000c0e1262202140e486e50dce1a3434886cf0d6a026c0008005008200e409e8f2b1d9e05647a853298f861b72993cf0503ca4c9c7cf80e126220214146867b053e0a2c7e4802f0066010c4178f75031a026c359868d0db64ca41c080d9038606fc21590631ea24144083852102e94ca64178fc903ca0a341c38f0500863e7c0709311010a3dd40c6809b0d6a1a4437381c8a64f19f433d932585620ad4978c09125e14c8e15a92f183be0a2a977c1e50cf603341c082e107354a7e21692bd087a10ec824903d20b6019c22a839f07ee1d5c83184690aaa15642ad84bf253d343e3e087448eaf115403381b1018e1af4360868d0d2a1d743a484870a760f72141c7c30d7d07960f292e91ffe02247cf93110506033406881c3037e06ec8318f511eea2e1c42581071a1e038407380ef1e0a3b3c82d804d016610b421d844120a240f429083a102ea106c37087a10ead343e0838063011219ec41d80c704de09c4687817319fa1b6c29e868d0dca072a41dc10700c620ea584c089056e0e3c076931e85073e7c33d828316122e025c7d2f10d891fde33d8b8e85074ba47ff883f05060cac7f282bd03b601947cf93110cf61fdc06e8381070e0e6c0e480f90dca3b3c346824d0de6089a3fbd2e91ffe07943ee883f05060cac7f282bd00ca3e7c988883d01124bbc99047dd8cf60234047819d0fee09cc3ee53218cf60e0406d838708a24c7e0e480c725f34c0c37252ef85063e7c07080e71e0a3b3c046804d261602bc956c15903350a0e41f8f9f262220f433d86490c7a3d44031833707020e1c1cd8283027a1b3c34686e51612072406e80e101ce3c14767825d252f01340414b0983122be47ba884b031a03d47824af98cf62136047818290974a5c0c6808d1e0920fe33d8384907b192431e806b00da0cdc5a2483b8d7a1afc360868d0d221a5437286dd0da6072c0ba853b027d20be0dd92f6905b089c401c6d50fff1e8437c440d827a01d41a3c6cf04ef1f0435341ef8f861b2a0f2c8030ffe0e1c13b81ef0482088c20681e525d23ffc044867b06d620ec10d8fc903ea094c127882f15f22c24418882d1d9e405c13a80f901b60bcc7cf84510c4a416c07780c70d7a1a34372872303a20d1c2b692ec907709dc0f78241081a19ec324863d0c6a0c7418f805b043a07747f2883b0709200e13b81ef048210340f2867b0c9218f431a838510060c7418f805b043a07747f2883b866e09340ac8ece9007090410d8b0d03ea3f223ffd31504ef1ffc401884c83df19ec0f787ff04ee0e023ffc83f1076088c9748fff0c8e18f406681c3037e06ec8318f511eea041c9779051257a212a13bc1ef107e1ffc9858f7525d23ffc33d8b2716e609d413b883d1076088c044838525f20cac8318fe5170e089c37a86f70d221a5436e87550d82031c06e80db1f3e038407380ef252e3c14767905b02ea013422f801301664144216841a8fff1ffc5b6c67b0c9218f41c28337165b097c1cd484ba09213dc2678b6283df212c9748fff03de213498a484f8f921eb2426c6470c7a070c0df81bb20c63d447ba852120a24af45b6904890974ba47ff867b03de2cb45c5827504ee213c425884d0ffe088c04486490c7a0e6c1738f9f263e0e1406d845104be3f9419b822726161bdc7ba86950d82031c077905b25f2117c9569062a63f0dec5904b6d89ee133c5b652e98cf6104e048828683df104c0f7880325d2418c97cc08900d61ffc33d838506563f9403281db057a089c37b86950d820e6c11182e71f3e4be406d845108c6031c98ec0ef20b54be67cf808d011e3c140ce8f75031a1f5a974c08903de01ac40182230cf62e1c1c2832b1fca01940ed82bd044e1bdc34a86c1018e03747cf80e101de3c1482d808d2616036c7ba845f255b14848284a318876109a209c803262907be401867b03de0e02141c101020e4be20f7c3871462418c7a888030ffe088c20681e50cf6192431e8385066e01b411882831ffe4c747ba810703f207bc1ce841320a2263604992ac88271064421841283df1b44348868f0d9e1a3435981070112018c0f78037002e07647e4805b00ae09647958f051d9e037c0c7809a83f3018c09e41ef870e018c36786d10d1a1a44391868f131a08841a281f91f9207bc00b498d870e0c441a241f984420d140fc8fc888273dd433d84190746104c594904916a205bc23692e913194c76031867b0c9218d40478187003a04040878f2b063e088409e8fc90d9e0c5c3468723068928c67a880631006088c206867b0c9218d42a08a310a423dd40478187262600740178101021e3ffc7958145063e1b3c110868d1f921bbc0ec9317862e011c0fd52f1844e2d9634e86fa946314f42a08539100619ec323863d20a2024c95e84f716ca14747ba8187006210ac4c3c45f0ae9200e323863d019a034406c81c3037e06ec8318f751f3e150429e8521252e414495e842709ee261c5b2819d087615d23ffc6470c7a291c51d88030ffe070c0dd90631eea15042908a3920a24af427b47ff8cf61ffc1c04a2f970e105c34485eb10031f2c3cdc7c50f351ffe51888031ea219ec40287ff1002088c20686490c6a)) (q (ReplayFast.packedGroup 6 0x1a9c36180c708ba116c22b93651ed94fb6030838707363d5407383450e561ca43bf87a10d5e1be403a930d007a3d6c12b8f5896db19ec0dd838103764c2c5b653eb846a4fa63008000a7cf119430c86048f8f1f243e392e0a7bb4f7400047f7819a1fda9eec2c30cf64f745c053e584923f629f1c2491eb54f8694c8e9ea7bf2dd42a08b6aa7bb0b0c06c81bf0c1216d49b753cf820e4eaa0f2c2c30cf607949e782c30c9218f433d8337037e2e029edc46f27b316cc30453d78c12174430253d588ca036a9e9c2b705723f2a9e8c4710aa94f3e161800107364f329aec0631ffa3fc49ae81b50ddd4f3633d837f046a4baa9d6c45d08b64eb29e5c0f3252d4f26087882ea78f03340688b88a78b4f149e38ed303163b629e3c193031a3c229e2cf0d1eaa063c76e53c38c0218243058451268d4e7e9cf8f2f034a3cca9dac13d020e040c7844283818e0a0c37f539da76a4e747735365a6ca10ea9e0cff3257a3fc29dfc0910cf60a2c0ea933aa77b00e404e53bb8f6a1bda9dcc13d1e794ede121824b1d4d4ed614a82911f4d4ece37493b18f6a1aaa9d7cebf257a3aea999c06504964cca9d6cfd9257a3f5a9d5c0632753031c9a68144a74f1f2439653a5874e113a9d1c0d9070910ee04992bd084e3bcc21d9042a74303b40748ea2a73f069c0d68f54a73b0a3c770539b8f861ad2983d30705a54e660768f7ca72f49fc3c25395a0864e2482b53938b32213e318884f0f094e4607b938f80ae02ba956d2ad252d1bd6044806503b64ddc13d86f50f861bfa9c6c46101b54d2e9a586f6a71701949bb538988da4d9a9c3c1a5031a031c04e93858d7a1f04359538380b202ca94bc08d009a02ba0cfc04d009e067a518c45f14611a7e3a7869d818e1a7c363468d8de61bec346869d0d4e1d3494b53818d82031a94bd29700f14dfe3da8748a6fb0a8c143537b80ca019c7eb537983aa0a2a9bbc1db04514dd60778f84a6e7039c7c24a31811a28c29a4d3490df14dc637c810726914dbe33d86490c7a0cdc0f2536d8746133c1f2536b805e0a2a9b4c0650cf6089c98681d505163f9a9b3c4e90ab14d9601c8074a6c7402c95e9008a617023c985441d874610729b0d2bd20894d7e03186e0a6bb0404083882f1ebd4d6e7b592bd1ed91a5603180e904aa031c35e86c10d1a1a5435386d326b301d4002813ca54301449505347a68e031a389c7c30e254d5e049845f01b54d569a680c6a6a71ed4369535181da0e3c984534f80da020a9a6c6d326971ed43605349a56a04f29a3c6c505aa4c9e34e8718a623095474f5303a5de3dcc0da8f2ea5df06b40d88f4ea52f00241ef4fb7810e02247af4fb3868a04f43918f118f821b3a5b8c08d0312062c05780551e212abe031803d01ce01d40638a2fa6061a9a377c4cf02891b8606386998d821a54348c6d302791a3e3d086e0879f19ec0668b8083fb3ecc75383fb1f6d07961cd837e809719ec0fe40018cfa19ec0f28001011a4c9c111804b055e07f60f0828a8097088c0368001011a079433d8b7100960dfc1c282db01b2070c0dd823920c63dd4019842b20a21484537404b96e2088c7cf9311264e3f241958f5100c62abc09e86cf0d1a1a9c025825d1d9e00f40738074809707941468001264e3f241508fff03b2088c5b8832b1ea2018c7cf9311155e04f4367868d0dde28bc36886910d1e0224046869920b6012c0fe803d25263b3a0fec1fd002e16541ce842920a20e841e7903c945f00dc02a81fb062e3caa025c1d90112110421d903d20a2012c1d080168d33088c1958f5100c63e7c9888aaf027a1b4c34a86c116e2079400082a11ffe022433d847501de1a641c383810386418c2ba8b870ace031c572827515111a661118f9f26220cac7a88063155e04f4367868d0dca03bc94b8f7500020dac977932700da07941508fff16e228bc81e80590daa1a643a586490c6a0c740e881c90ab6159c0c4818b20c63cac0e185550a9e11b4234813908a212fc8249051005e0e8c11d85a507c94a5e33d81bb15f20e040c4838703912abe0808107105e3dd2517c6351f9219f432283b90b464a5c0258f9f01de3d440318089262219ec7678075080a1a9c5578a8115522acc556868d04ea15fc35e8a2f018d2dc6993822300da3f2400092ef0482094c94b8ece84474c9c7e48fe5048a088c5b8533da5720b425b8d3271f923f940eb80650002023497781e5267a405c1508fff01120af45b89347044e1bdc3da883d0d82036c22880c6a68f079400082a11ffe0af404480650386418c5c39345818e4d0e360933f8d2a1bdc9864b7183ca000499e90171f3e4bbc33d80e701de3b3c82d8069009a4cfc0df8b7106fe4d0616d8082a67f19ec1c082db25254cf69938fc91fca075c000808d03ca19f433d82c3055e0a2c017882f1eea021c99e933b01da3e7a99ec67b00020234145802525de11445c380db0386418a99dc2b9267301945c7cb8f018d4c9e99381a3000207941518fff01120a9c80b82b70386418c5c381bf1ea2018c7cf80ed018e1b0434a86d303763dd499bc107027909de13b86f2a66b06b409e5333807601d2998c25901054cbe1c782d0a65b0b4495c8226a6571f04379532780020794153883b8cf62e02000c83b01a2000241dcf051f3e038404293271ffe00040e181bf0376418c7a88f75033a) (q (ReplayFast.packedGroup 6 0x1dea412c2630cf60e1c1bf86350c7a0d0c65c8cbb193e19e428a85171922153c2a090268f771ef43dd472d8d8a031a17ecf6326163d02131c67b03ca2a2c579826306d60dbc39642638cf6079454586350c92098c17e8f55279222b418f87cb14ba1f1417d872f06a90bf613181e5104a0bf433d8a8b0c6a1924456883f0f961f143978ad102420c7c37a8a5c95a320940f28adb15e62d9c98581511e122b440ad85410a4a3dcc5728b738ab2118c2bc4b679e5e4f2478347d18eee1e0c3e847678f8a1d9a17ec2630cf60bf41c38381104b079456d8af30376070c5b38f7285fb069c0f288ad0f961f14397867b03ca2a2c412835505fa0bec7d948ad95b62bcc4568af125c214e45b3c53d0a822b945688b378a2615ca456caf30c6a18f433c85150a2e2b442a18ae48e5b0e5c54d46f585f60d52131cf6326160794324863d066a29da0f2c6f503ca098c985872d20523e1c7a0863d0c8e4f5c232847108de40848138575203a13dc2b384cf1c7522a633d828a90870a2c7f4472da616210c39686490c7a0cd2421c6490c7a0cd43fbc3870cf62cb461d472d872a1b2e33d87f684c7079437a82630e5a1b2c7ad472d9ec61cb433d804b10862ca45c5836f072a2cda421c67d04b60aba3fbcb2d199d1b2e37a81e5044a0e54365472d8cfa024404682b110851b2e37a8f6103ca3d8c33d86cb03ca3d8c324863d06662cb2137c0650cf64c3411393791ebd079637a826f03ca3d8237ac2630c9218f433d872d1152098c456872d0cf61fdc1bf838505b60ba40df81c316e64ba47b98f5f0a8214f437a8b6716f6097458ec51302d11fde131872d0fee0b6c17492e91ebe097c37acf5b057a1bd42d2860104451fde131872d0c9218f433d87f6915b1cb4324863d0cf62e2c16d837f070206fc12f83368e5b1cb4324863d115a3d8c58e82db27e62cb25b6c23506652c76324863d27e62c72596ccbb06de313a456d30b072e192431e8335189e192431e833504ca18d4324863d063a2e9419f8cb90cf2145c3accc810a5a32a2396c67b16520b7c16d872d0cf60e0406c841d8c0a0002131c6490c7a19ec20e875904c622a698593f703760e0419b82e927d5098e14692e9083a19ec13188ad11523d7c12f8f5b057a076c13f933f0e011d6620e82630e5b192431e867b27e630ea20ec263083a1cb498586490c7a19ec19a8c3a8e5b098c20e867b1ec63d841ca86cb8712333a2a2c60b0c01107600086490c7a19ec1cd837f07024f341abc1bf066d09be33d81bb1701098e324863d0cf61b2c131930b27ee06ec19b8b2d0701098e1318e690a4e389a131c28d0d964ba47af826f1f6e20f45b683570e661cfc3e98263051e0a4c7b08ed9011a03d47aa841d1e5e4e7c031872d0efe1bec9868f5b04ba3a7c073803d155e01d422886a701b61f040e186cf1ee615140a1472d9eaa3cbc031939f01ea0234324863d0cf61b5c37693b50286015405781890a8607340e5838701ce0dfc74f825d066d150e331853f0d0d10769748f5f0cf606fc1c2838106560e1c7ad8065261a1bec379877f0f821bb4391808d06920d14970831703563c242b08055039a06240574263851a1b2c9748f5f04de3edc1ab872d0f921c7433d8f590a8606fc1c2838106563d6c032930d0df61dfc3578759083a098c7aa8e9f01ce4fb403a82fb00760c6220ec28d25d23edc7af883d00023d841488ed9011a015c1e780b301b610b4228846b08de3db420e8f6a8a87192431e867b0a860e1412d83368a873cbc324863d0346070c7b98f550a86327c19b823506f64bac000454380c615042a181430daa1e8436186f9018e4c340738f5b04b23a7a365cb6d1ec64c2c7a08063051a4c4c7f4826f27f23f3c98686fb0efe1b5c324863d0676327c36593fb25ee068c0de90270a82050a9fdcb6d1ec64c2c7a08063051a4c4c7f4826f27f23f3c98686fb0efe1b5c36583570e661cfc3e98101027a05040da86630d0d4fe698586490c7a0cd412f9001072a313c1c78f86a627023c98953f78cf635c60dd838486af0d5c5b6c36b1ae24fdc9858b6ca7ef0a3433d936588263d7a6b8c36b26ca35c41b793f704ca4fdc324863d072a313c12d8332a7ef192431e8f59051e3d849f9899a9ae30dac65d8d711eb20a3c7b086490c7a4fce12f83329ae30dac324863d0666095c7b08395071235c29b2d30b06d62db6365836f2616192431e833513370e5c62746cb8c9218f419a8cba86af0d541ab82fd05f609bc36547f7870206fc19b93cd00011b2e365936516da3a7c14687f70c6a19249f9819b063e4a5c9e2899aa7eb0a3c7ac53f39eaa4fcc0d181bf1e5e018c09e86cf0daa1f043d087230df20d14986838f1eb609747b053f38c9218f433d838507020e6c12e8159066d4d961468f631d664d94775930b1e823e1c0d393ef1e32018c09e86cf0daa1f043d086c90df24fcc98680471f9e09647d7536585260a447d7826320011b2e9b28f631f0e039c365530b83724c2a365d3f100c20a3403a86a70d521f043e186f30d964c347e793f31dd60a4c1488faf04ae40029f9c08f0cf64fbc78c81290312060c0c280cd003a02ba9f7c08f0cf64fba9f8c08f0cf600e401d8eeb1e324fbe087819703094d9603080890cf62db49f6838101b2068c0df81c31e5e3dcc7aa80e7027a1b3c36a87c10f42) (ReplayFast.packedGroup 6 0x50cc06c80d100c24af42158fd7073a0e9c26783dd07f63f4aa21d41f170d51063e98f9ea86b0e3416b5433a616266c79c941f1ea150b62b3848aa84b0e1c17b541f81b24d262da8608933706f40dd930b0346036403093491e663d047a780e7058250744cd941f018e1b043da86f726f2091c79b933f1e7a076c11785a50c123d429bcc0d10cf64c3411393791e79266e98581bb26923d041608f3301ce192431e8225067601841cc8f3f04960e34440899aa69301c49a494252853039c9d08f84a84b4d2498581bb0c9218f4112833b037a068c06c8061284a092c1239001202a3e1497894170f421b543759439287a506aa12c1a328520b04206540b81a219ec986822726f23e02206c06126b21dfc37d82270022001c2065349837a068c06880610cf65094a1482c12692502c9ac877f0df64c3411393791ff94d6603086af0dae4d629a4d42528520b040d1806101ce037c76e93ef28023c347c0810326924c32a05d42528520b040d180d900c250b43d086c30df2089c116800d281550b6a16943928654d2e9a5822ca8670364a13542d8dd61b54a129429261606ec324863d044a0cec06c8a6f287a311ca0d82e90c0a3e7aa14d30b0376192431e8225067606f40d180d100c219ec9f88f87204e039c03a86a70d561ab43e087b50f421b3c3749439027a050c65281010a7e50caa12c1bb048250d4a129429019a0904a1a82f7048e50b498581bb0c9218f4112833b037a068c06c80612862505c3d0943d037a50fca1c861b20c550fe30d8f9ea87b19ec652836f186d50ee7c892bd1f1d50e637586d503460344030867b027a050c080853b286706140c481caa86350dc99f9432a8530334120943505ee091ca169429286250de30d8fc8a86b0904123942d01b20e1ca1494311f4e4c4c17186051f9150c699f94312867186c7ff5431a67e03643028ffea85f3e0499f8f78a85b033407380df01d63de476e8f95054e50ae31282f2a85306f40d180d900c2505c3d086d50dd6506ca13d3fd1f3d506e0d180d100c219ec09e81c90202506a97cc0c725f20742a12c0cd05ee186c814499ba6163ccc0dd8f41071a06f47a7941d0346031c35e87c10e220b5c305899aa8473d343e98f50a8430e1c14682eea83f02240428f3d28023b52a0ec45b08ba3d2495e8f46a83706240c2541988b6031aa0bc2bd03b6022436186f9018e08bc2d28609282b2e1c8315413820e06b40448351282305cca07d33726a61b7a382c77f0e09503630d8600a5e319ec7d592f11fcd502e06385a50c122e1aa04d4091ee94cfe0ef933ea8130d447ff540783be0ac2a02c73b0e9d500e30d82f6a803023433d82a1050d4ffe2288fe527fb186c3025385a70a031a9fdc0570546077c10c44f5818e122c27a86bca7f3039c7be53ed820a040c7ad930b1e714fae0d18af9273d4f367f3835120014ed6048804aa71f03d4177533f8cf6024414f8288a6234ecc0e44fb383ba0862784c35102e53c1e03080df013601dc71dd3b10d6d36d61a882789abf14ec73a4d07811209e2412c825018d060e047867b05de033407a818318534bdc08781a098271b2c1318bfb80e2287698586490c7a05849e483348e5f1f14397473380c2039c0d381c9027a13169a986e884c71ccc7b08a1d1e121b2c1318f5517f6304c74f815f02b24f8c1cd8f2f071e13146a44c1384c61ccc12a8f6097f73d8498881511ec2192431e864702be4f8c1cd833509e600042e192ea8e672874784826304821ccc5c0c069009e03e4041473384c6090474f8733107a094c1268f591eb6077411d85b51ee91d4e25f854f1ee51cce1cb87330ea62e025c5c6490c7a0cca579c7630e761aea3a9cb8b00c2098c120867b1eaa0e0457980e7034606fc0e18f2f1ee601dc35387c10d9e1d4c0a1813d099e002c0098f6b257a3db422d841f0a8236d25c5c7330d96098c120867b17020e0406a80cd037e0bdc12086490c7a0cdc1298f5903ba189411d8f6f0b6e0ffc7b54b81943a3c2436586490c7a056c19a473397023dc431e867b0c8e3d541c081bf03863cbc7b984f10ae61cca5c0cf6317023dc433d80fd1ede3d542bc856d1a0e39ec1b78d5e9703098c5bdc24105ee2d9e30d8f7495e700e401e8ed915b73d64568c0f5054e0bba262c06d1ee212fc26284c71ee63dac23685b707e52876090826315a20cf40cd8a1d0736274c0928d38943b04841318ad106822b6c0cd83171eb22bcc28a85170a9e3dcc57293c51452284c29e8a1c95cb02345724af38336258451393c515cb03d4153938e95b7048431a863d0cf23894092819b144d2b4609086490c6a0c7c5688c2715b63dc45f5850b17a12b6e1318ad1184e0d0c5df8c29180e2b6c27c865b072e0dac94092e095b714f42a08c130a262fea568cc07185218d431e86790a2a145c5fd854f0a823dca34ec69d0ec52a2e31a8649063d28be3bf869a93374c2c06c86051ea122b61ff80c7145e01da44ac01d009a06840c248258f421b0a399c4c50aca38ea365c7330fee1b2c1b583968fa7187430247338cf630ec412889504c6090431a86490c7a19ec3238733174a0c7418f93c90f523d6c1268e9f070a057c0ac81c31ee213c47978f73098a3242399c26305f60d54399873f0fa60d0465c8cbb0c6a18f433c85150a2e32442a18ca8904b20944cd477b8f8a)))) (q (q (ReplayFast.packedGroup 6 0x4f3437583510f423f2c35c8287051a00e404d53cd820e021c5bd81729087034433d81d503b6210a9dec13b06ea07149e69021277a40641fd8407203a409426d856f0a9d4f361ff840927fe407426d9024a77b0dd47b18107010e04ec0e280e7034603640668061279a04fc36787c10d661b94a0881cb0ab6127c2168441277a3baaa08c0cd01a2062c0c68f191dd6015422080b0a79b036406a84bf0a9e15bc81284c7279a40729ffc0d901aa0ffc202901d20324f361d283ec96f71b7c36e87b50f861b4c373813f03960b1625f855b0a9d07f61c380e706ea068c03081fd0d223d6c04393370d9e1b543e087a10d661a9c3618b7b018e0b147d1803d04a601d2162c0e7019a034403082c500ea00dc01c8ee515ca02bc7e682a327a50b161ba8f5b010e0e1c07380cd04820b147e68ae505de3b94146803927992dee9d68fe103863f3c1c693ff1f991a460738375034603349f686911ec22b6c7ac933f1ebe0af45bd840c95b7039c1ba81a301b2018412381d726b21dfc7ba86fb28211a460d193ed0d22039c03093370d9e1b543e087a10d4e1be456d8ee906da00e41238074a7db039c12582b908192b6e03081a3266e1b543d086f90d9e1f0435380e701b22b6c9f68075000e00f47e9941184564fe62d28608a7db0334120824728620bda9e6c18d01353f4e7ff933f1f912b6e03081a3266e1b543d087030df2021c07380d9019a076c15e840d045e09042d282ef0c120a3413c941706a2070c8144691834603340308691266e1b3c36a87c10f421a9c37c899b0482092c123836d05ee2b44a1b436d81b24bc40ed82bd045e1694304901683fb0e1c1ba819d06da1a440438375033a01840d18691266e1b3c3e086a70daa1e8437c899b048e092c12086d30f6a1b7c083818903fa05d40b9852115b64bc480a826d03864f3256dd40115a23f147d381c328263eba4cdc0e703460364030840d00ea0ae415e8007007a4bc411594010b4a18247ff469181ce0dd40d18691081a0ae415e8f6128023d7a348c3750482092c123899a83fb06240738375034601840fe87a10daa1bac99b814303963db425f855b257a153c7b584cf1ee507f61ba819d0312039c09d81a300c21ab434880750482092c123899b03fa041ca08499b95b63d82348c6f90d860dd40ce80e70346036406880610cf600fc34892bd084e28c421e80ad205a40cc14384551fda0af40634691807a001c7dd899b0482092c348499b81ce068c06c8061081a08ac16085a5203e182411141fd86ea0674030807100ea01dc120824b048e07f47dd869195a2402a0fec0d901a219ec95e8427087a07f40568ad1050e4dbc9e6436d86ea06740c480e70276068c06c80d100c23d6c0438107266e1b3c36a86d30f821e843da86a70d861b7c0b9817506da3f6495e8427146210f47eb8fdd1fa60ffc01f807686db021c0d186490c7a14847f081c306763f3c3fb836d082e031a1bac1a301b20344324863d0cf64c2c0dd81bd133650cc1ba833b27f23f3c7f08f7d288e51147e5931305160a340178033030a10ac0c48fd901161a441c6943d1f9a50e4a0087a11dca1ae404d4691a88e4fe40e487330dd64fb43d08f130d724fbc04d8ee486eb50cc0de930b276a5134348944306e91a4631e8647011202140458f811dce3fcc9e092bd1462133c27b85751fee159c48f4375a89a4ed4a1981bd03764c2c0d1806106ea3fa47c080e72852031c360941b0f6a00143485429a76a3e0406c863d0cf6191c15d8fff1fce1824302861d0b8615d47fb84f71fe2159c2678e4106e233d2a0dd433276a3e0407381bb1fd251340d180cd01a2018433d86bd0d821f043da86b30d4e1b943698075027a506c1208101070e0e340c28fe703120bbca29828d01350dd635a94330376068c0308375000a4fc409e82bf26a90dd635a944d286606ec0d180d901aa0344030867b06ea06140178031020210ac09e86cf0daa1f043d086a70d861d2c03a80c704820afc11d901f205216942e1936d20391ad603880e7274251047c2437580e2513ca1481bb289e515c0c4944d286605b460981a300c2031c35e86c10d86514c3e087b50f421ad437286d30e6e0a4413981431f0a40040e5853f06e9515e15f82b72001513e0c4944d286605b460981bd03764c2c0d180d900c218f433d8647289e5104a2980c7057e09d47c390290c12181430e85c30aea408427b901d28ab159c2678cf4a8a750cc0dd930b03460184324863d0d7a1b0436187c10f6a1e8437286d3027a050c08194512872072c29f83351949514676e93ef1e19510606c80e701d651047ca544f831205b460981bb0346018406f86b5051a09c406386bd0f821a9c03a8241072e060a35ac0df289a50cc0dd81a301b20354030809b0d6e1ad43da87c30da61afc0a180c7097e133c15f901d2052170c1f9544da76a50cc0de81bb034601848138f9d1ffa039c04482bf289a031c35e86c10f821ed437286d30716506aa26d3b5037a3ff404480d901a219eca25904f257a10ac8228031074e11540c2903920ae418c0c4803f07f628c43028f010c3a3c1c1489014a897036422c904520c651262e18608a88b266c9d6943303763f3c9fc81a301b2018404482bf018e1b043da8749288a3f647f286090b4a4db42d98fd6a88f00e401d8ee527de3c4aa22c99b275a) (q (ReplayFast.packedGroup 6 0x1ffe305837503fa4ed47db94310ffe50740e0809500720674a1d829128823d8c7a093bd031a3c1aa20c67b16463dd2a1dc375038207f49da8f5f1fd23cf40c6838d020e1ccaa18c061007a094403a86ab0f6a1c541699435051e3fa2a0ec1fd276a0dd40d180cd00c21ffc0e0941d1e6e3ebc7ac8ee116e23e9c1a893cca83b07f406a86490c7a077412d93ad866a08e23ffc0d51f8a096c3ff52cf8d7a031a591c38d06a22c8a1b6c1fd2886182c1ba81fd276a3edc0d180610eae000434e825506d91ffe31a864903ba08ec2e492cf04351d5ea0f81fc8d3b515c15d8fe886db031c35e87c10e220e3c16b41fd86ea068c06c80d100c219ec1b687ff037e1d5c302860b283a07f47ad8f7d1f9e3f849d6808701ce1a741cc8fcd071a4d1c14682870c323f2c2ba8fdd28370d442b38ccc8d3b0a8c3ab41fd8eae0db406880610cf607f434e8f9d01ce50c41519015071a50bc0ea81db283550c634e875706da092c1519014a8370a2c7fe469da83a03643ab86090b4a0dd40d180d100c219eca18869d1eaa039c9ad941b051600cc0ea842b2636022c7b6541b9f6e3d7c0ed931aa6b7116c22e935a8d3b50c4a0e80d90eae18242d2860503460184043869d260a506c98d845b08ba50eaa0dc0e901d63e1430e8f94a60b034433d81d503b6506a34ec0e7010e50c40fe941d01b21d5c302860b0346018415194410d3a031c1c6930505ad510606c860901a219ec22d845d286e0e34a1781d503b60a2c9e054378b664022a18c0d90eae181412594370546039c30c869d08ae403a34ec3750eae50e404380d90c0a50dca0e81a300c21a74a18543985463d82a1bd43f1f0950c606c87570c0a182c30482a30b661864804900f0ace508e1ff848a90870d4467c41fda83a03643ab86090b4a1ffc0df836d03fa068c03082fd1f0e210c813808701ce50c498d824b284550c622d845d203e4af480e541d8eae1ffc0df941d05820ae4a11c2a3200150763ab87ff037e3f3c15d82a31f991d5e3ff81bf0eae4e1e7f282c120511d5e9bc87ff037e0db41ba81a301a2018433d8fe51eea3e7c8149063170e021c06386bd0f821a9c3ab8fff0516077c35c8fc88eaf0dd47ba8087034601845c380c70d7e1f0c37f86dd01b20334068835103b609e4146884b02e605dc00980050a42414495e84270856412421683a7270e40f478283fb14621d5c82d5361a6c2413aa0bc62509454f1e35c8ee0a6f3039c7cf47ff83fa3d440fe83751e5e0db47a780d101b219ec9bc8f3d051600cc2158f490a423ce40ef8f37048e0a1ca0e87ff010e068c03086090c0a16949e3931b05723cfc30e82df1e663d342ba856715ad4c6e98d8228a6f307f41b68f4f283a3ce43ff83751e5e021c0d180d900c20af47a886090c0a16949bc82290df61dfc36280c7278f03a40758f3f0c3a3d329bcc24b05463cfa1b6c1fd03823ce41b6824b1e7e0a8c7a8436d83fa07040e18f411e660e2c1b647ff81a219ec0ea81db05163cf21b6c06103fa07040e18f4106ea3cbc79c8f3301ce021c16081a301b2034433d93790df61bcc37b877f0f821ed436287110e6a031c1b983511e7a0a2c1438033051a10ac1688f491e7e114ca1141fd834601840fe836d282e1ffc160824d286250dc06f93c728163b7437b94010f6a3e0439a9410a86f093416081a308194f1ea18836b07324f1aa19c0d90c1218142d2860b285350a4116543186ea3d52a17c2b901b2182430285a50c1608a4a14d2b905ad1ffe0fe94291f3a0db41ba8f55049a1ffaa0dc28b1f01505e0fe8375282e50a4a0d8f54a853070c7c3541b86da09340fe87ff1f391ebe3e287af0c611ffe083836d03fa0364030867d0ffe3e44290941b05720af47c28f811f3e4ba4a0086051dba187416f8f95089610cc55b541b80c2068c9b8940a8fff068c06c80d10cf64af42158f8f0066133c14581451f021b5415e87ff2619505e1c3836d03fa0dd49e38f5494c70dbc53153c7810e0b040d180cd00c24cdc36a87a10df21c0ca0582410496091c7c2942f05de4dbe0ed8351051a09e25b3c62505ed2b6e369933686db07f47be42a381b24ff20fecadb03fa0a8c1b681c31fc20dd47ad80e70346036403093370d9e1f0437281d10ace3f743e98fe495b70a8c09d936e86db039c1ba81a327da0db456d8f611eb24cfc7af899b857a1a46126840c86db068c9f680e700c2041c99b87330d9e1b540c687c10f421a9c37c86b90d220db235cc061048e00f403a469181ce068c3488ee1267e093477382bd08191a46126899a854707f407383750346018415193ed0d223d8c8008107266e1ccc3678189031a1f049de8eeb0d4e01dc572803d1f5d1a460d182a327da07f407380d100c219ec160840d0482091c35c828716ce041c99b87330da606240c687b50d221cd41cc837306a23b9c5728fa696cf0dd40668f6116ce0bca35cc2a303464fb40fe837501b21ae47b0869105c618147ba46b98346039c160840d048e036403093370da61ed4348873507320b8c1b9860506a23f4a151c13b06ea07140fe80e7034601847ad8fcf020e4cdc35c87330da63b940c4818b0f6a3c4c39a93c705463f2c15f941186a20dca151c28d00c250041518fcd1f460aec128803d05a201d49ffd3b10e291ae61ba8f5b010e07f407381a301a2018433d818d0392) (ReplayFast.packedGroup 6 0x4fe4a48549388e24f62a48c0610cf63f5c7f8900901220a2c12581d50451523e0fe84710ab212fc030940f07464fe41f2548d9fee15bc7fd540fa7ce503a81cc47127f9147681c851d20c5522e0d28f9ca913033c17b54879f2a52160499480a90703d4227548188be03f4a2ed45d085551fe0009028a8fb01847f29049202e40f4125803f07f601e2a3dc039013d342e825867b0aea3e442b38d0aa8ef0184126930ca07307f428e947701264af4235842708564114216839d074e40e41fd947920ae4cee049846b0856009c99d8604a8f3115407586050c12182c2d28489253a51d2a3bc51d0a3e413a95cc24b05ae4ae4986547388a601841d19472a8eb0184a39c3ff07bd51c698686f30d1a517e3e085a50e22517c3005383851a4e0a9e6c0610cf6012c1458fe103be0b049e68fc4a8df03a406f8ee896f72dec063546d8eba1222a35c1db04964c6aa34c83d2591519e049842b004e4ceaa2dc67b01220a2c012945aa8cb3bdc158946385222c8a99dc0932676109aa2dc67d0cf60244143828b01b6077ca2d4b898312033c069818b031a3c8c5c48ef6a8c31814a2fc60b05ad517601380daa68b0adc34a43cf849a07f433d838100c2415c0759345079e413a9a2d057010e114ca2e8ffd057a4d12a2ed05708a6103c043816d0cfa19ec0488287277e4054a0082db1e02112c0ce843312dd0f3e049846b01b6181417683cea677126406d497b810e05b40fe867d0cf63fcc80f904b0122012c143838101d60a2c7ec81d5049a4cec805940105c60b6c0ce844b12f615d44bb848112dd516e07b82b4a8b319eca27c091051600cc235842aa88b024c06d540f80c219ec7f9904b0122012c075828b07fe3f640ef82c11f764f360638247007a2dee36093b100f12dc630294492012187482146b5a0c6133c7a843759e0a28c482d436d9ffa3b9c7fb852114623fca0fec6b503fa0dd406c8b7106da3daca2494448eaf0d440bc436d8eae0db40e081c316f60dd40fe93b51f6e068c03093cd1ea240a40838351281e05e29e6c75703fa28d69da8ffe86db2dc40fe80d90eae0db4000943a86db1d5c0fe836d16e228d45bd8375276a3edc0d18061018e000435f87c30dfe1b747db81a3279a05dc7ff835120514f360d180cd1ffe212e7cf902910960d441468179002209e2784c6c7018d3bbe7a785211e912dee5b881fd0346036477781c3038214aca258b7b289240a41a88f511f3e01849e64b7b8382070c5b8837503fa4ed47db81a300c23e3c7a38f09020e2deaa25d3b51fe251247ff543ba8760afc80e9449205150ee9da8fe91fe25124a214f099e8e3fc480e81071e1141563da86929e3b510c8144a3581b23c745c39045289628d278ec60528921874822845720853bbe5b887571dc3418c2908b7e96e31d5c0008b710eae40a25b8cb710eae51125b8c1fd276a1d5c7ff8eef1dc20dd40fe93b51f6e50ec0d180610eae510c06386bf0f861bfc36e835102e600440838279051a2dc420083ff20aa3d340ad81051e4d3bbe1ba81fd276a3edca1d81a300c21d5ca2180c70d7e1f0c37f86dd06da033406a80d1031214ac77793c5284a0d44a2681790022041413c8f1d051a016405754259f02062c78a4eef8a560624770837503fa4ed47db943b034601843ab9443018e1afc3e186ff0dba0db406680d128b20d44a128179289e00447778279051a02bc5b883ff1df551660c48ee106ea07f49da8fb72876068c03087572886031c35e87c10d4e0db47fb8f8107fe06347738ae51f4e00f403b545380c204faa27c18d1f023de40ec829304f13bbe0fe93b50eae510ca1d836d06ea3edc0d180cd01aa017402a8ee7289a3bbaa12c1fd06d60354324863d03ba095c11c814d06693b860fe93b50eae3ffc3ab944506a20dd40fe93b51f6e50ec0d180612886031c36187a10e6e0db4066825f276a510c312942506e52dc61ba81fd276a3edca1d81a300c21d5ca2180c70d861e8439b86bf0f861b7435e87c10d4e0db4066944f0482095c03c8005007200f40b98f7916e23b82a27c2ef070e0dcaa26c061018e1b0c3d087370d821ed43a486bf0f861bfc35e87c10d4e00fc1fd839f07be01e42d282410476075413c9421a8420dcaa20c061003e00dca205447899e3d22a22c3751ee9510e15f8ffea88301e4120823aa8771d5c1eb81fd276a0dd40d1806108ba1154a0e8f751ffe0004831905b146240a40e08f0506a23e7c7a8818d279950c625f941f820e04fa9dec7610ec61ed439d87490d8e0f7c063839d07460afc2158ff289eb159c27a4cd1a7621d824dcc18d13712b6e15f8351002600540bc841904fd0db61b681fd283e405a1b6c1fd283e0db47cf4a7f851e0b4251ad2bd209d1ffe26793aa86db0e3c1b681fd01b2181400083990ffe29fc9da869d06ea3edc0d180610cfa19ec8148f751ffe50245918ccb199e0ac412a9309146a105c82d8a3120a129fe06c860520520b2416580d90c0a07f49da867b15b629fc7ff828f04b63f2256dc0d90c0a0dd40fe93b528111ffe0fe93b501b20db4302800107320dd41c7867b19a25024814436d86ea07f49da8fb703460354030867d0c160db43ab80010c4e0e6434e87ff051a0abc15881dd04b628c411d85b7283a031c9a386c1071a1ed47b18adb27795076824845920a14ef681381c11e81))) (q (ReplayFast.packedGroup 6 0x10cc6e9542788d6115435f86c10f861ed436e874904fa51d4a12c5a52819260606b851d8c9218f428e833302ad14760d780d3010e19ec0178101021a0a2c0bc817506a2509213ec1af02e2021c00983a302f20d44a07417183fa147413e817101ba039c06f80eb1f0e3b740468f9508c626023fbc6e503a105c63fb827d28fe4ff40b8883b83fa20ea0b8c27d0fee05c481bd3d9203940ce28984f299cf136c2bc4a818aaa1564324863d0cf60e142bc84df066d1d3e0fe80610cf60e043028609070e182c2d285b3286e3f5c125942882e31fdc13e8171269251fa38dc07700120f720b8c27d28fe40dc673851d03fa1fdc2aa874f02e2116438d83fb209a024c21583a70c0a519c819471b8fee339c81b851d03fa156425f827d0e9e07f4030867b0c0a182430585a50c3240847ee900f284e0e0412583e1070e1c6a3a7c6050c323f7415c900e82e340dc673851d03fa1fdc2ac84bf0aaa09f4030867b02e2100454083810c0a18241c3860b0b4a1864a138fdd201e0f94125871b8e9e0b5c39d871aa84f0e741d18b2520952a06810856f204905c681b8ce70a3a07f43fb8559097e021c0308171018e1af436087c10f6a1a9c3a483dd073a00241d18b2500f2402c1258fd882e306940b88f850cf618149eb86191502092c7ee539f82da19ec0d2939f1f0e4a7e1958384a53b144c2bc503783fa14743fb85550ab6156425f827d00c20ffca3f88af88aa1814304860b0b4a22ba673c7f704fa337e9fe947e964b024c2154981907a036a457c3e3253a122a3fbc27d0a3a0b16238947e84fb09f407380e91f0a0b14a13474380da036a21dcf8128023b721bacefb28023fda162c27d01d6523428e427d8a3a1fdc1a8827d081e11a4162837507874d245bf437581261474234842b074e4af4816839d084e10b4136816d0cfa19ec7eb837527fa40241e1843b012a0a441588f8f033a06344c043c3849600fc030840500f21aa43e187430a4e0f0a1bac40f16fd0b16162851d04fa11a43fb8351057e11541ba93491157024c234842b074e07f42aa842706a209b41b5867d0cf64ff44558a310ade12541588399115e26e466f8b250596330a4dcc40107f640da457c16d033a19ec8028ee91f0a0fec4dc48ab857e01847ee900f2066092c01f83fb00f21a9c3e086f326190dd6049851d08d210ac1d381fd084e021c0b6867b207a4a7c1ba83fb1f3e06744dc42c58a3a07f413e84690aaa156c2ac84bf012610ac1d3839d084e10b495e87f7057e06bc0438061018e1af436087c10f6a1acc3ae8749058a40b401f8411201222ac21d8291013d22ae20284868823024c21583a7004e109c33e94852906036a162c061058a0f7420083fb206e15bc819427d8fee0d440d7851d010e07f4030827d08a215642aa84bf0ab650c4208903f00de4e247a48107027e1b3c36987c10f6a1b9436f81731f2207440c6838d1dee402c04694a2882314743fb827d286207f4228855506a219ec2298411082e339c45588af2932416c24b80daa933181430484950b66410aa18c3d708b21154a4c941c84fb1fdc15f81af0a3a021c0fe8061018e1b043da86d304fa147c81f938908da50c47a4541f83fa52bc2ac84bf00c2507ca5954b580c2169498d824b286d52ce82493891ea152c60d78087279d52be23684712091413620083ff209a15bc82554238ab6122a13ec51d284609f4a55d051295311c49a45423a8461fdc15f8087035e018406386c10f6a1bdca558fd92016092c98654238fee0afc04381af00c2031c35e87c10eba14740fe94af04fa4144238860527ce1554305904b0ab6508a13ec06d0fee0afc04381af00c2031c36087b50e921afc3e186ff0dba1af43e0875d0d4e0d4428e81fd0cf62b6ca5483ff28e60b141ee85a5085a105421984bf288222bc13e8559051a033c23880b31e0952be28e94ab20724142a55c7f7057e021c0d78061018e1b043da87490d7e1f0c37f86dd0d7a1f043ae83510a3a2b6ca5594a8a95b100483054ab83fa01841ff82c507ba105425f827f0ab2076c2388fe4a95307f4030948d0ab2155425f83dd07ca10042d2860920b615bc830548d88c611c482d42c580c20ffc1ee82c5090d1fde0d7851d010e19ec3fb809308d210ac019948d05164ceaa53ce3b013d4cee0fe840f278211547ff933b1fed52362348093085600cc33d828b03fa11a42aa855b012610ac1d3839d084e10b4207806127823fb4a4683fb0e8a1d243e087b50eba1b0424380c71fee4ceca21548d83fa01842ac8555097e0f7420083ff291950c6a188558a94b024435e87c10d4e018433d828b03be3e8c01e825100e9528e23685590aaa036c26d80fd0af11fde28e948f06d607f4324863d0cf63ffc82880910096528ca0e841727120cec7a887f7020e3e7c61d816f0e65528e7ff809100963f941b59387035e021c0fe8061018e1af43e086a71fa6405c125937d20924e242368f510ab2041c25f93aaa6fb07f49be840107fe418482d84630ade15529bec09100c219ec03c8039007a3c149be8fc89fa71af43e086a71ffe02440258fe50d723f4aa47c471269211c481c9497291e52869ec949ca93f092c206549da93640fc22993e72085526e22c845529334f9c825549785760b047e6548fa07211c40d7808700c2031c36087b50e921bdca479493292b) (q (ReplayFast.packedGroup 6 0x15d49b794671f014dbe2b3942d125e4ef2734c2c503fa19ec9b7836b07020e149cf8387065639a4000806108e211bc8228f471f1e159c99b84c5898a0742734d36f1cd200029e3c3dd00260e8c0a28f489cd30ffc9b782c503fa19ec1c2832b07020e1c1b5939f00c211c47348f9d1e9e041c99b87330d9e06240c687c11e021a9c572807d04a63f12734c64726de0b140fe867b070a0cac31e83d708e213dc23a857506d64e7c9da8171010e01849e39421018e522c13a8e691caa14fc718548b8cf6340c67c853f19e55086235936f058a07f433d838506560dac9cf80610d821ed436994211e92041c37754218d821ed43a486bf0f861d5435e87c10d4e0ffc9b782c503fa19ec1c2832b0702033c069806d02e2021c03083a328e60f7420d85a5099e10b4219860128823b5417180b2a78f191c31e83d709ee11d42ba8f811e7a159c2678e2ca6df50849b781af287e11b480e536fa78e51fc16293b5278e3c740438061018e4dbca10c2c503fa5084a3ac1af273d50869e3947f058a4ed49e38f1d010e018406386c30f421cdc35f87c30dfe1b7435e87c10d4e0ffc06781711fa60d440bc8005002201e413c8241284150fe0d781b1204d4f1e162934b8b6a50327efc06100f90f3e23a85670aea0f3a540c1710cf6509c1a8853f1a050f3e33d8cf91cb6395413a83711fd109f636087b50e921afc3e186dd28e651d413e901e858b0b141e7881788a210769fe8000879f0b141e7841d102e3f743e98000902f0f3c40b82c4883b0f3c33d82c503fa0e040b88475150215d440b8f7d1fc2159c49794690839205e33d81fd07020dac0b8947f0c0a51a4174824d102d3c4e030824d00ea001c11343cf858a000406981fd058a19ec1c08171010e05b4030847108ca25ec1e78fdd1f2a0934a128cdf057a0dd47fb8095031a0a1c0ce82db12e9337e9a580c6879f0b14238897b08ca15d423780d30cf607f41c08171079e41147eb8f8f0ace093467c8e5515ae0b6c1438b6f04e63fc24bdc1b129150f3e1ff8465058a11c42ba863d0c9219ec0fe8381070a0cdc1c3817100c20f3c7f08f7d0ace07440a886e91c5a1ed426186ab1fbe01dc0ad803b1e250f3e1ff846508e20b1441e806112f63e741e7824d031a01f478086a728021f047fe86f317130af4986497b88ca0b14238857508d619ec0fe838106d605c40438cdf057a50949e38f9112f6159c5c4824d05b62b5a9e3c3a328e619ec0fe8381070e05c404387450e8e1f043e186a70dca1d5420d8433287e4cfca0093c6a87f3e04a0ac56703a1337e1ff8061018e1af436087c10f6a1d743a486f719be51d400a822e99bf1694300943f0c1650b2162c2c519be4084a0a87d328fd50561628cdf20421194a3f4cdf858a05c40fe86490c7a06bc66f8451282a15549fe855b295a41249c4833b287a507c3678f9f0f821fdaa56c1fd07ae5074a14d48520b55056a0a845127f9337e0d782c5010e018466f948d27fa4e1c06386c10f6a1d2436981fd0ab212fc2aa806120b6507c2b794ad2851337e0d7808700c2337c9fe9387297a031aa60c0fd297552f69c382c50d7e1f0c37f86dd035e05c4043905b1fa603f41a8884b909605da66fc2c519be4e1ca5e54bfa092118482d54bd835e021c03080c70d7e1f0c3aa86ff0dba05c482d8fd308be41441a88adb297305dc673c5370835337e0d782c502e2021c0fe806108d61194237904b20ae3f7482183a30582031c35f86c10f861ed436e8749284a4db41f28f4d0a3b12fc4c042c599ce14741628cde9de71f0c3aa4ce799ce114422a845327fa2dfa673c51d08ea07f477985590aaa4ff49c38ce7297152ee04880daa97307f42ac84bf27fa021c0d78061018e1b043da874929724122213c093084d52e603083ff28513bce28e8471270e3bcc1ff94ae9de711c404381af00c2031c35f87c30dba1af43e086a702e23bcc1a88179000a01da779c087035e01847e980c68a3b147477993612972337a9b0c45708a64d82a5ccef327fa4e1c04381af00c2210c06354b787de169411754b3849a526603080c70d7a1f043538079000e4c6aa41c67b01220a1ca18c2e501b53bce28e8ef3203a11bca3f4ef388a214740b8808700c206bc7799387018e4dbe35f87c30dfe1b740d7808716fe3f4c56d86bf0f861d5436e81af08a2033c0698171010e2dfc7e9841b06a210b4217843302ee40f4782818900b202c2779c1af08a2034c043867b08d611bc81f8fd70582031c35e86bf0f821f0c35986dd0dfe1d549b7841b00122b6c7f89401050e3bcc146809ea6df0b0406780d3010e10b42178433205a3bcca0080591fe24dbc059451d8a3a4ff4a3f851d27fa4e1c22a808700c206bca1880c6a8bb024ca2e546786a2336aa18d3fd108711d42ba81710cf6418c7cf8fd30ace210aa14c3dd073a0e8c59290508a3b14748138fcf036251fc22a8171010e0184235901f074650a4a129472a8531d1c3a487c30f6a1d54360841b018e10cc15e940f9dd650047f4451d88aa021c03081af281e4e1c06386bf0f861b74a1484bf0d6a035c0b881fd0a3950a636087b50e921af43e086a707fe115438dc0610e35509e03086bf0d821f0c3da86dd0e9209f41ee540f88d606bc22a847502e2021c030867d0aea509c06382bf0582503c7f08fcb1efa50042b3844b1dca) (ReplayFast.packedGroup 6 0x42613e868b03fa1aac08481af035a50fc80e810ba6ce3d02084c27d0d161aac81b827d0d160b140b8808700c219ec15d80c70d7e1f0c36e874506a233f468181790022042c084898119f6161433087af8b4e1e4e3d78792930316cca5a8fd68e8b0b14043806104fa1a2c15d80c70d821ed437b86ab27b25252355c2c5010e018433d80d308e211bca1f8fd7203a0b0412580c70d821ed437b86ab0b4a18043059307051a0a1c9868ff08d573f5c030937729211a2e162841fa7b6402213ec27d000209f42a2827d28fe09f420f93b51e3a021c03080c70d7e1f0c37f86dd0d7a1f0435382c508ea19f4313901707fe3ffc1a88410883f0b1413e808700c24e1c20f8545018d107e1ff86bd0f821a9c80b8061083e3f9213ec27d07fe0b140b8934927ae2aa412a824d1f99107e125807c85b305c433d8cda84fb09f42a282c505b24ed413e800108ea19f431390171e3a0ffc0438061018e1af435f87c10f861a9c36e86ff1ffe10441a8947e882305c404380610cf605e467f8005002201e4164827884fb0b640fe867b08e209f4a1f929f25dd09f6235847105b24ed41ff83d7058a05c40fe80610c7a19ec323827d07020e141c3832b09ee104420f82b70d1638c413a8cf2883f0ffc162808700c2031c36087b50e921b4c9e3868b083e1a547a7441f883e511a345d015099e3cfa208c3d71ffa3fcc79e83a326ba133c36c940507b909f6235847105b2033c06b80d307fe0b140b8808700c21044a2b80c70d7a1afc13e87c10f861694353875d0dba1804a20860b09161224216868b209e409c21983511e0205dc0c480b08d171b043da874907fe05c40308a81203e0e8c4c083dc882311ac23882d9276a0ffc1628171010e01847f48ffd1fce0aec5b842d985b210442a2c1af28fd104616282d9083a104413683ff202e3f940438061018e1afc3e186dd0d7a1f04353817102da092c03c800528fe50240bc441d84464e1a208c67d058a034c33d847505b23ffc143828b03be0ad401983d7010e018406386bd0f821a9c80b841108e63f94125937c88230f5c214843d28f90b661ff82c503fa018433d847105b203040d8943f1fc240541c0824b070e1044a388ffc8823034c33d828b050e0754146932c85b311c4162808700c2104416c8fe1202a092c15c80c726862dea16cc2c505b209b420e93d3057a3f3220ec2d903fa19ec2088381070e11ac162808700c2031c36087b50dee107420f94771fb1107e0438061018e1b043da87490d7e1f0c3aa86bd0f821d741ff8171074651cc20f83dd0b4a12fc30093c30c1609cc245855b291510760698fcd049a4da216cc67b03fa10441c0838708d6034c1ff82c5010e018420e828b050e07540ef828d16f61a2c15c8fd91f4600f412880790d4e1aac3e087b50e8a1c54a3982d90b4a1512345c2c5010e01847e6900b25e20e8c01e824700f21a9c3e087450d160f7400b84cf0986041479f901302b63c5a5bdc0d30cf60ffc0fe8381070e1074143828d08d6018406386c10f6a1d2437b8b7b27864c242d2824b28e63f625bdc0d31f9a4bc41239368883b01847f38fcb0572092c063949928be1af2208c47101a60ffc0b880870cf6104481393cd273d104623580d307fe0b1404380610cf61074208828b03be39a47e790011f5e0ae4125803d16f539a61ff82c502e2021c030949716e3031c35e827d284e1f042d2875d0c02182c24589818a7e368a20ec46b019e034c1ff82c5010e0184a2b80c70d7a09f43e085a50eba1804305848b09122a042168fcf203e4004219842f04964c1c77593832031104623582c502e2021c0fe80611fce3fa415d80c70d7e509c3e184bf099e1b744c08f3c858b07f416182c500da107422887570822512c5b8947f170e05c40fe867b20c60d4482488a5294510463ab845107ae116420894850fa65072208c41120951d5e228845508a62dfca248411207d107616281fd28ea10743ab82c5276a01b4161817103fa3f4c5b8947f1ffe19ec7344fd3a97e22be232846f20851076457841d115e0b140fe867b070a0cac3ab93b502e23f4c0004ef3818e3bcc35f4fd387ae021c31e864708e21194673857509ee3fdc7a6948b020e133c7188275275522be45793fd28fe021c03082c5276a1d5c45793fd1e3a031c036817103fa19ec7e98e6986a2229406d80fd20b5339e238846520ad22be3ab82c5276a05c403088af1e3a51fc0438061018e1afc3e187550dba033c3ab82c500da05c47e98351289a05e40bb903d0026416c9488ce720a122be043846b08ca412c8108ff707460afc1a880c70d7e1f0c36e875529711d5e16281fd28ea1d5a421c567125d1d5e3ab8e6908391d5e73482c5010e01843ab943b018e1b043da86d310864d24a0f90629087021c0308e69058a1d5ca1d80c7108639a49fe47579cd20b149da808700c20ffc9b788af1e3a031ca3f86c10f6a1d2435f87c30dba05c404381fd00c2418c2ac84bf07ba3f4c0098756915f0ffc16293b5115e508481348af87fe07f403085590aaa12fc2ad88aea84305c433d939fa8ce3ff29b7c2c5276a021c030936f1e3a031c421d47f0a72210a9b7c3ff1cd20b149da8171010e0184302860b26de4e7c7c353bd886623e29cfc539079e13d29b7c2c51cd218242d286050c164ed429c83ff08ea05c404380610cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x407c8138b8b203933ee0478af9030e008c0878cdb99f6036a1bac7d308760dd49fe443b81ce03ac7ca437580e611c4208846f08d611440698375057e02243e981fd00c219ec06386c10f6a1b4c67e843b1ede339c985818719b63d3267ec07303fa018433d8f6b2616061c7a38101027910ee03981fd00c219ec21d8f6d209e4c2c0c38f4919b704043774a8780e611c4208846b08a2034c0fe867b08763db48278757a616061c7a481010ffd0dd63e9807303fa19ec1ba8a87276a3fdc7af8757011e2be40c3810f19b61d0c67dc0f50341336e0398f5f26163cf433d808f03fa061c0878f150076304c030846b08e211bc4c08ffd0d3e2e2e20c8b7b87fe133c03b8b7187ba2b6e68786a68fa711943e94a87a7fa0dd403980d308d611c42378a870d3e260420882c115b50dd606f80eb06e92b6e045845100e6018406386c10f6a1d2421d8f6f19ce5094985936d1e991a7e03981fd0cf63dac34f8ff0950f01cc0fe867b1eb61a7c7e5498180e607f433d8f6d1fe61a7e9b58186887701cc609841505b110460d981b71e9e4c2c7b942d981160ffc0308109018e169435e86010f82182ca36410980c2022c34f947280e701cc084817181d6037c07380dd03fa3e5476e808d107a036c232800080e7042407480e71f0a042403980e71f0d01ce21d835102e20b6433d807285b30b64a3f817108760d44208443b821203a49b9810901be039c21d48a3a6521d1a16cc1fd130211943e9810901d603a416c900106a219ec0b880dd28de023445180da9303042407580df01d205c433d900f20420dd41a8841100e701cc12f8a8680e704240b8867b00e6336a208c6490c7a19ec1998c36858b018495c4109858a20ec16281710cf61044084901713020d441cc8f9f15030e346654981a05204269f3810891572e2c13ec395115d0426208827d08a204240b881fd0c9218f433d902126920d444559043257a412c22d9395067630da455c27d08a24d24084845908ba412c4559056915f50f46234411858a05c4208841f202d1d3e1c68c46883f192431e947f1ffe024402583991f3e0e341998c46882309f41e18fe908224f04207845b291e3ff2208d33b29350f0e228945929410b6616c900e84fb0f0c00083c304fa04240fe867b070a104415b841f27ce021c7ee832b26923d344578ce70d57041c0d687fe883f09f420882b703fa0f0c33d8381070e0424043806104964c3437d86f30efe1f043628711018e0b5c0d8860b19ce1812208c3c304fa04249f381fd0cf60e041c380611fee024402592e905163f7414681d504960ae499643c3882251fc3a784110212107c043806104fa0b141e193b50d3a031c35f87c30dfe1b740b8867b06a222940bc8177002204140c48279051a0a44147905b1e563c147e4805b0d551d3e2088a3507851046084841f010e018413e82c507864ed434e80c70d7e1f0c37f86dd0e9e26042089020930304240b880870cf60d44452817902ee0044082818904f20a34148828f27ce3c9c77d8fbf2692016c06780ae8e9f4ed47fb841188ca4d221e1c41f04fa021c0308411270e031c35e86bf0f821f0c35386dd078651fc7f2841f010e05c41a88179000a018412580748d5703dc05743c38822107c0438061270e031c13e83c3294a3f2a1e1c2c50212104482d81fd0786516c7ff43c38822107c9c3827d0cf6034c7ff83c305151046208841f835e06947c344118822107c162945704fa05c404380610cf6031c35f87c30dba1bfc3558fcf06a222940bc81770022062413c828d05220a3c77293911f451aae36087b50dee1194030824b26ee1694345c6190bfd107e162810902e2192431e867b20420d441998395287a332a208d3e704fa042433d8fdd1fee40841608091051606bc1e1c1d50d5509f6162827d202d0b66a2d8fe684fb0b1408493e7201d0426162817103fa192431e867b02121144062845508a64d845bf83c30e9e0b6495e9389203e09f4a4742d988aa114c5bf845102e219ec80e903f012610aca2c933b074e0d44816840519b509f619d810b86a230da084c1090002042408593b51e3a021c030817104fa11d4162867d0c4e107ca3f81af018e1afc3e187550dfe1b7435e87c10d4e1042085c2d9021209f40fe90490d1606bc0d6810b287d1a2e084947f02124e1c0438061018e1af43e086a704fa107c824806f05b23f94125868b00f210242029061207a0e941f684bf09c252c47a8468b800e1aaa16cc41f02120b649da8f1d28fe06bc0438061018e1afc3e187550dfe1b7435e87c10d4e4ed423a82c50cfa0424313827d02e210460b6867b16fe3ffca048adb0d16104216cc10904fa4124236943f0212107c9c382d928fd1d161438fe885b30424069867b05b20a2c0ea8fe50d57021c03080c70d821ed437b824b044d0b660438061018e1afc3e187550dfe1b7423a82c50cfa0424313827d02e205b433d8b7f1ffe502456d82d90d1733fc23f841a883f0b1480b810984fa0b14043816d03fa19ec0848385083e1a2c9da9349065611c423793031e8e4d147f8468b858a107c345874f05724f647eb468b810e0184238846f1fae411412582b903624efc06393431fe1042613e82c502e2021c030868b02124ed49a4869d08e211ac237943f207e40747f880c70d7e1f0c36e86ff0eaa2b6c218c4310835) (q (ReplayFast.packedGroup 6 0x1a2e0308699018d107e228845928924072084c07301860bf408481a71f0d04261ba80c3200201cc17e8f630cf6023c0fe8187021e3c644c093330d4e1f0436786bd0572022c0808061018e04fc228845b097e156481340c386ea01cc08480c3276a1a7416c841f03522a1c9858f54883f103c5bf809303fa19ec3778187130200c4087842b08a2117c0308fff1e56416c044803b11590b6623593488187042495e837500e607f403082d9016e030c20884690ab22c9454384bf073a0e9c98584df1ece3d847b58f5b137200fc1258b7100f10b661ba8109292e09f404981fd0cf60b640c38031085633f422f905a85b3525c377827da57a01cc0fe806108d651645928031074e4bdc7b38f611ed63d6c7db8f5f007e0fec074824b00f21a9c3e086bd0de6031c9bb84550b4a1a2c7b7410982121bbc9858e31021209f49da86ef0cf6023c0fe8187021e04041ba89812616510c16c806100e2107c81f8f491fe6022434c80c708a22e1c35a904e8d33018434c441f821209f49da86ef0cf6023c0fe8187021e0404018837513024c2ca2182d900c201c4045841f018e1144a0e845b20c61ad62ac84db02c5107e7a886c10f6a1b4c0368061209204fc25f85b707e109f608486ef26162a1c1ba810905b24e1c3778981261609f4554936284fb04249c3837505b21bbc047930b130219ec0fe8187005e040413e807318261ad41368b7b202e105c20f4b7b811619ec04781fd030e04044c0930b00c22e2a35ac67b011e07f40c381010062008c9858b7a85b304241ba82d9276a1bbc9858981202e38c4377867b011e07f40c3810f28860f5ca0e80610d6a33cc7f98f23011200ec06386bd0f821a9c03b83ff209a52342aa4cf3a886018404580c70d7a1f0437281fd15f206247cf838d03911ad6377867b011e07f40c3810126160f5ca0e806119e6022c06386c10f6a1b4c7a886b5027d33ce0308ff31e92413c04484cf27510b6608486ef26162a1c1ba8109270e1bbc33d808f03fa061c080802f0c7a4c2c4c083d70c8e09f421d8109270e1bbc16c83d7283a3b9216cc08b20a109f633d828b19e5042613e9349021209f41ba82d926162604a4b86090b6650dc7eb8a87293e3d1a16cc07327b23daa084c27d269209f416c930b06ea192431e833b02112aa67ec949f1e912a1e0d981a91e65260607380e91f09042633d808f03fa061c011802f26160f5c31e86470c1218149eb80db0516169406e8619021210ee2ac90330aa90426a4b83d700e618f4323841109ee04248058fd91e92413c12584cf14d90426030808b08b204247fb8fdd28d6403a16cc27d00e63db49a4837500e63d840398f5b04960e8c0398c130c0a4f5c30c8f6f07fe51e420a8aa884fb0dd403981fd00c219ec069845108ca11c4237843b08220b649858187005e0404145869d04fa40fc7a3808b0dc109f61ba867b01a607f416c8187005e4c2c06b827d0b6a33fa34ed4570d3a3f9a13ec67b01a607f41ba82d9030e00bc145810f02024c2c03984710822119421d845100c2525c4c08089018e1af43e086a704fa10ec7ee8f272666403a13ec375292e01cc238841108ca10ec33d80d303fa0b640c3802f05164c2c08089810112192431e833b150e09f216cc07308e21044232843b08de114406780d300c23d847b68f6f1ed60aec04582d9021210b421784330b4a3d9c76c805901660a341c493c286eb0dd4734947e96f701847a88fff1fca41240d981db16f61b543d086f9296d3b9633d808f03fa061c080930b00e610447a886b526f24eaa734c3751cd207f43778cfb8cf633ea734cee501ae0dd4377930b0cf6034c0fe8187005e192431e8e689dd73cf43998f809dcb3b94a4683751dca07f4a14807308220dd49c380d303fa19ec377930b030e00bc080828b26f233ce228806119e6260622880d300c2260404580c7269a4ee2772c37519fa1bba734c25f275933f633d80d303fa061c017828b02024c2c67e8e3183663d4267ed44301d611440308fff19e702245c5c0c70d821ed43698b7b80c204f47a847578ace3e7a377c0731ee90dd603981fd0cf61f4c21d83751ec640840478af9030e008c0878cdb00e60bf47b193f100c21144235847108de407c813901d07462dea1bac37527f91a7e33e808f011a024c76c844b277a3db21bac3750fa610ec03981fd0c7a19ec32380d308a211ac238846f08221a7c3778f6f19ce412c985818701163d3427b8101099e38d4679837127551a7e0398471082211bc22880d30fa610ec0fe80610cf61a7c7b58089057e4c2c0c380c71e8e040434c46ef80e611c4208846b08a2034c3e9843b03fa19ec37789811eda413c04482bf0ead1bbe67e93b500e611c4208845101ae034c3e9843b03fa018433d8b8b2616061c017810119fe1694a3981090e960afc3d08ffd1e7a1b543774cff8c9218f419a823e971733f49da807308e2104422887d308763d7c15f8b8a99fb01cc238841108d6114406987d3087607f433d8cfd1fb226047b6904f058202243ab4cfd80e611c4208845101a607f433d8cfd030e00bc1458cff057e340e1608fca99ff1f4c21d8b8a99fb01cc238841108a21f4c21d8f5b05822e2ea12810886eb1f4c21d807303fa19ec1ba8f632042023c57c81870046043c66d807305fa3d8c9f88c1300c21144235847108de) (ReplayFast.packedGroup 6 0x3a7c7b78ed906ea10cc19d8f2f09ee133c636409780fa07f423784710cfa50043e9844b0cf60244145826d00e618f432380971d66407c810940f204e40741ba84330a423d0427b84cf1b9d07f633d809105160094a418604812f021c04b87d300fa024433d8287051a0a2ca00933f26f640e4a4e81fd06ea10447ec8f49207e412c77b904f0582041c26780e52755104681c863d0c920cec9fe80cf26f6021ca0087d30cf6024414581d5004a007c143828d267e1044083843b0a424d04457443ba0ae41147e28f010746010c21980e5013e005c82a86b6882319f42258eef1e9a3b542198c6e83fb01cc0fe8ebe86eb00bc01286490c7a191c199837502ad07f60398ea91d863a9c74a82c1008610cc072810ba70a027a03ec07d012e15147ba4097812e3d8c81c8410812f40e4a1f407d9f6e01f40fe8f750a3a042c04b947e828b09040414097a0a2192431e833b01860f5c20e80f906a219ec43d887d186e30ec20b85211ea210640838fe520c652bc0ed8559097e52c40a286d50da61e843da86970e061b7c00b827902e600dc04b828d031202bc782410b83fa51fc0fe90510a3a07f47ba86490c7a01f419d810b0876118c239443b8c7a191c21d447386a2107433d8c37019e035c33e867b1876105461984730895042e08580690d2914760fe8ffe88e70134215c269010507f6324863d00fa0cec039867d0fa607f41318f6d1d3e3dbc03480f9085611bc06d808d0a3a1a7a215cf2f0c7a191c81c8f6b09ee3dcc267851b191107f603e847327b6192431e833b01863edc323903909ee10ac80f901d204e07f47a0442ba0724ff43e9835108a24dec3678eef0d32041c81f904f08561ffa367c67b186d1a6622885211dde3e74673810701de1b82085c6490c7a0cec039867b1d664f8408544738fa6192431e833b00e619f47568ff300d203e4239846f01b6023444b888d0a3b112c20a888688e73cf431e864720723fc427b8ffd03fb133c2908c8880fb07f403e8f7508e6147420e947f1eea0d449c483d701f201ac33d8ee1114a036a345c68b20c5147620e947f20a218f432285c701f201ac34a85550ab2137c28e85788d2b18f432285c701f2418c290851d0d1715d4345905a88e701f4828807d1f6e01ac0fe841d08e64e2423180c328fe4dec22880cf06a2416c28f8f9f01de031c35f87c30dba1bfc425447388e60f5c23090510aea418c2908fd328fe1a2e33d83510eae33e2239c0cf0c8a18f42e384730a3b09a43128b3b0bc110760398ece80fb1f4c061841d1ede3d54077807d27f910769fe87d303fa030c238846f00fa09f4215841d1f3a03bc673442ba09603bc7c8441d86a209c42ba863d0c8e1484a45837582ba13b213ed02101de3e1a138c0731d4603bc76141fd9ffe1f4c7fb80731d5a03e47af8ff300d6030c7c080ef00fa40e406d85751ffa148442140c381860afc15e8fce8187340c7f4407d88de4dec23884510fa63edc063807d072e1144237937b018e1b043da86f7019e034c0618f5b04de0904a0140c388a211bc9bd80c70d821ed437b84710c9218f419980c304824c347e78fd91fc2148445740c3819e500a03ec6c30f421df435f87c30dba11447f48ff31ebe3fdc7fe8f810a42159c28e854880e7030c0fe867b07020e6c03980c303fa19ec1c0838719f609c4238800080e7030c03981fd0cf60e14195807d260652a43774073818601cc41d42718cf6023c0fe818702022be40c4930b00fa09c439981b51f3909c679981ab1e9d01ce03e80c300e607f4324863d0cf60e1419b930b1eaa06ac7b98109a072000203ec0c3021209c403e82d9000109c60fe80e701d6521c4c0407d8212024c0fe867b00fa061c018842b08a211ac20e837480fb042403e80c300e63d6c7b082b904fa000203ed2bd0126030c03981fd00c2192431e867b070a521419b930b1eb63dac7b7824d07fe01f435387c10de609bc15e81719ebe51647ba4109818605c4061810903fa19ec1c2832b276a1a2c33d827103fa030c5fd838484e319ec06181fd070201cc60986ef1ebe0adc13a82711ec21f4c34a860528d20b8c41946959ede3d54797863d0cf6191c238846f1ee613dc2ba94551ed51a2e061810903fa19ec1c0868b073619ec04781fd030e040457c818901860e141958381070e4ed4036806119f63bac067845101124c8406386991e651a2e061810903fa19ec1c2832b276a01cc7b686ef1f6e3cbc3458f610d2a114422c94491ed51a2e0fe80c30cf60e041c3807300c21f4c7aa8f6f08a6031c35e86c10f821ed437286d303a2050c2ad85670ea5042606186490c7a042434586b5a6160cdc9fb468b81ce01cc7aa4109818607f4324863d0cf604241c2868b26160cda345c0bd00e63db47ad82b9057a3d847af8f75267e500497487d31eb23b641468f6f007a1ae421994a686eb19ec04781fd030e04040178af903124c2c061806107020a2c1c38eeb0112031c35e86c10f821ed437286d3039204f47994109821220ec0614109818601cc0fe80610c9218f433d8385066e4c2c7b68f5b0116042440b80c682131af436087c10f6a1a9c37b8f12818701cc0fe867b01863d8c04781870062042480f842b08d651fa084c07301860bf47b1867b011e07f40c3810106ea260404581091f9e4ed434e947f083e1a2c0da94a9204d))) (q (ReplayFast.packedGroup 6 0x3dbc3a782a3067650cc9c4428781160a1c07681a900ca031c36187a10e6e0e3433d9347051a4d94131827306e509be03e80971ec23d540768f63071a06a41cc8f5b00ca3db404594970c9218f47b9935b018e1b043da86f706664f8c441826e88e7119430242a380e63a7c07d824325423d6204bc09700fa407ca3f90011f0e03b40d283991f9e0ae40328087071e0924151902708e211cc0638459206d11ce23880ed05721af43e0871128c10a8e043867b08b6148498488c51996355414682730e890a1e238860b0c0909fe23685c684f319ec665852120c5025e04b905100fa147c45541cf831a147c4e6417780ca08ba0a2c0910cfa19ec9918286812f025c33d80910516077c143828d00fa525c0d78087028a3f648058fbb1f220194121838d01da0f0c984414580fa025c048867b0516077c0ea8025003e051406680d90c1218140bb836d00e63aa475193a1276e01941c6942e82ef009400f807306da3ac20a2c67d012219ec143828b03be0ad40ea8025051a525c0d7808700e60f0c0a2847101b603cc0e78eb0828b0e64a4b81af010e05140e780f301b61194237857526f605dc7ee8f7d05463f820bbc087035e525c34b86c10f6a1bdc35e87c10e2208bc2d286010c1605dc7ce8fc501da090ca1a41cf80e63aa475193a1276e01941c69308828b01cc33d8eb11f0a4054079852101b611942ba900f0ace353c67c836f1cb5025e03e8097028a01cc75f80d90c0a182406680d507323e442ff81ce828b025c06c86050c1618242d280cd01aa01f4a4b81af010e192431e867b07321b740e0833b115e11cc0a283510dde013404182410de609e47be93991e720e34a1a8063199e1c6420b931884f30d440d7808700ca076c9bb86fb0dee1dfc3da86c50e0209fc13c8417051a031c94b80ed0312504c79946f3a92e06bc7e68f3f00ca4dc49bb46ef80e619ec7588ea3071a30ba0a2c0d90c12169430294970c320512239c6490c7a025c06a80cd01b2182430286dd03820cec30c84728dbb01f41cc81c70d3e17fe026836d8ba2020a04bc07d0c9218f433d809720163fcc1a88333072a0e2461742838cf6332c66a904f0a8214f46648b371999073e7f9900b0cfa19eca324097812e119403e9497035e021c33d8399039e3f2c7e68f7d06a20e3407688a1199e332c20b8521018e3f8435e85550f82156c3fb41cf80fa0e6404b8465292e06bc043806506da15542ac855b0ade12fc14180f7039e0d440ed86dd0dde013445586f31f320e24232867b199e10546628441092a3e2c2ff8cc307f216cc7c746f380d20194232867b071a03b46678415082e331424a85ff01061694120931a8ddf15bc039867b1d463b1c9d0838d199e332c20a8417198a52c42208e9b1d6e330c9c483f91d751b7603e809700ca0db4a4b839908ca15642aa855b0506073c1a8856f1f0a404c455838b08ca19ec6678415198a110424a90050bfe330c1fc9436839f11942aa856f0ab60e64a4b867b1fce3e047fd838d01da22ac0e78ccf082a3314a4984411fe23fb41fc8cc2839f06bc04386490c7a05bc0e786eb0f421b0c0638417293a2cb49c4833a850712fc03281af010e19f433d82b1033a1bbc1a881db0de61b743818edd0522038c5948279082e0a0a381c70306a21b740ce867b071a03b45918ccf136e0a4420b93c52962056476a470380e619ec75194631d291bce1a8867b1f0a3ba40c6838b136d1bbe0d780871fce3b9c7c0818d01c60e340e789d3139a1bac20b88248d9f1b0c063436d80ca01f41cc9497035e021c33d869f06da0d4436788ab0a423e741c680ed199e105c06386c30f421cdca0846cf82ee40521b6c09508ea0db4455469f8cfa19ec158819d0d3e0d4436786dd0a423e74a318f008dbb19ec6658b27071a0a4476e46cf8cf63e147749015031a14844df469f9fce3b9c7c08ffd031a0e3429089cc838f01cc33d8ead1d623a8c9f083511501025e04b8fcb06a201f47e6867b07323df41c68ccb0a421a7c7f041778a4222aa04bc07d012e525c1cc81c702ee1a7e23886998aaa4a742ac417781e601940d780870a8a0d440ed86970d7e1f0c36e86ff04f20a3494b8695031205dc0b981071ddd1a5e34b900f1f2a415c07694188d2f114c06380f126e91a5607992ac8a8b15d47f38f811ffa3fdc151c38d0a42159c6a741c780fa0e64324863d0cfa112c0ce81c708e215542ac857909be0cec23941c78cfa0ac433d857505460d442a28521137e339467c8ccb164e02640e38edc854715d47f38ee71f023ff47fb8433071a159c6944097a92e06bc04380731d523b0c7568eb100ca03c422980c70d861e8439b81af00e63a8c1c6941080fb01f404b8f75058650e204bc097054651fa04bc2a3012e4142345c5210d150a8e151807c828b021c0d180cd01aa01cc7568ff71f023f2c026845301de01940a28cde88e719f4225819d0d2a0d4423946959fee3e047738433031a26922a2c67b1e023e7482b818d086626ea28ec57500e619ec9f08ecb1d863a8c2b38cf888e719ec61d8c37082a30ca04bc63d0c920ccc1cb851f115d01f604b867b00fa0244145841d01f2009400f842a887703f49c64411936a267c1b789a086eb03f40fec46301b5025e33d807d01220a2ca0080730c9218f433e86470fa6112c0fe847108de025c7b98f6b1eda) (q (ReplayFast.packedGroup 6 0x3cc99841e580963e4402580c320164f947ec83950c9218f403e930b066a3d2480f83890cf630bc44081b300c60aec0b686cb01da07947f99313051a4d441e1905083cb4c34139933c830719ec0a2cb11161e0dbc590404b811601f40b686490c7a4c2c19a80c3072a012c0c18241028a0bf47c3900100c6069c0f28fcf276a096434e8fe91f5e0a3ca3f841f26a107961c7816d05fa069c031808b0d9619ec15c8c47185e105c9a8828d04e64c4c7f441458306090403e80c30096022c0b686490c7a4c2c19a86cb072a19f44578417082a07949da82590d3a0abc1378419028a3de47c08389051e2c420a2c1b300c61a740b686490c7a4c2c19a86cb072a05149f7827c883319ec7c285451fcd09f60d9806304f909be045930b04de1a7a0f2c07d0186060c025826703c909f633d80ed071a4c240638c2f0d8209cc3da8f150da604f20c1c07d0186012c03e85ff00d2060c0668082830f19f4949844a830701f42ff8069011e19ec57c8187021e4bcc0d0404b8c9218f49858335072a023c0398eb31d621a6415d83890306299402582491d5107961cc930b079e192431e833b0d32022c120816d03ca525c45784170832105434f81b30d86033428e8f851efa3de4982940b0df61dfc362869b018e038ca28810304f914760d9949726160f3c0a293ef0d7e03b41c680c726121af414687c1252e1b940c481c8828b14740a286dd071a4e7498446dd9dd23eac7f382930086042a361d30b079e525c34f808f0cf6061c080810f0d863df47bc8f0d03ae011c1138017145e1bea361c67b011e061c0878af9031206cca4b930b079e1afc076838d263d1afe1e78fcd1e2e3eac0eb882d02791a7e9858f331e7e3cdc0d480ed071a4c24146828f26263cf234cc08b048205b40f2930b011e01cc324863d1d663ac474d82bb00c606cc1cc93a11d46060c1c6931300960a3419d9309082e1d3a137c0671e8e09bc7a8418381164c2c0398eb127423a6c751806303660e340c18e9702061a640de8ecb08b61b8234cc07326163a6c031808b15f206240e486e90dd61ed43d086d30d8604fc06384bf08a2116c2ac8eca830701cc7568eb10cfa4fbc0878e9505624bdc1488b35037a146c765413d820604f2061c0c30306097434c418381864ed4036807d2616192431e867d072e0cd40c187a904720acc34c801f01ea020a34cc0c30d2f01cc9a58ece850700c41e9427d808e005a117c031003a0f42061c07d00e60a0c759901f04d201cc7598f872616192431e833b011e18d433d864701865004145802f25ee06140de81a1204e0e5c0af90250cf215cc27892750aca32aa061c08b1f0e05b417e81a71f9e4c2c1e780c328fe1f4c810827d08a6031c36087b50da61bdc117813c850701f4141826900fa0a0c2ff80f90d1701a404145ff809e023c33d88948a8b0e2c6178273162110c602892a2879f018c0328f38845f0194080801125ee08bc06c93f88507023c0398ea91d7e3a8c16081a9012f3b3c045806500e619ec3e98ec304e2114c06386c10f6a1bdca12822f03aa076c1458eac80fb01f404b8f6d1eea09bc7b5845907460a0c7b0826f1ed6019c7b193b51ebe0afc0398e9f1f6e3d540d480ed071a0f3c120825927ea4c221e7d3b51f6e3d8c7aa81a904de3dac0338f5f057e3d8407680c70d821ed43a486bd0f821b941c680731d3e01b4324863d079e077411c823b066a16940e8815d07be0f942808f70879f3d841378f6b00ce4ed47af8fb71eb20a3c2da93c28507025c03e934b1ee909e65818b75067e2cd20e7c06d0b6a08f20e3c1331515067e2388742812f01f49da8fb7012e067c80f947f27ce107c7c381a5200203b49da869d04de407403380c70d7e1f0c3aa83a320424d2423890270a4210c20cfc097073201f49da819f20163e447f9838d06a252ac141419f80fa025c1cc81c704f2073c1a8819f04c203ec9a742a383ba08720e7c0fb07324ed40368fe71f020e341518f81033a073c773427980fa025c1cc81c704c201f404b8399038e4ed41e78fff06a2067c13c806d01060334067869884f315143458351202a3e741c682788a3b03b40708ee8833f19f433d804f009a067c02993c5089a26fc4e0841513750f3e03e80970732071c9da806d2692033c238869f054701341308082838f4ed40e394a90839025e04b82a328fd025e151807d083a025c1b6931d1f3d0db631283ce812f01f49da8fb7012e0a8c20e80f9035e3c740368a35079e0db428e846d085616dc01083ee8a3b5074063806720910db607c825d00da1afc36187c30f421bfc39b851d05de0a346da81d503b208ec1b680511f9114760d7838728210f3e07c825d072e0bda151d039012d0a1e1438f9501ca3b72143c0ef01c23bea04bc07d276a3edca1f8097203e409c290947f204e116c0398eb31f0e4ed43e9826f204209f480e83cf0ace019c06386c30f421df42a484cf09863d040ae9024812f01f49da80971fe60d4482880731d7e413c7c8863d0cf6191c3e9826f0aea412c685856719f2150467a84ed02ba13da04bc07d276a025c1cb8fff06a209e41c58f9e812f01f49da87d3012e03e412e8397280509be2379448812f01cc75683510a3901f604b8f6d00fa3d8ca4b8f6107323d541378f7501da3d8c1c68f5b00ca098c324863d050e116422984171ed6) (ReplayFast.packedGroup 6 0x1e8623687a08d9b026c09486cd0d6d1eb6361880304591eae66884868f5306fc06d47a189d20fca3cfd3b303951e6623683ec8f2f1694303477d8efa1b121a9c2fb06a51e561e885f70895187e30f86808f2310247ef478b8ca61a02364cf110d911e26267813e8f0710b42444781a76201e23bfc39f07bd1df637c86d506891de63ae84868e071b1440186c28c631c0c318477781e61a2a3b9c107034a1adc9a981f88edb4ec47ef476381ee1104059475b874a0f421d5c3ab075219423abc075068e1b0a155c2ab0d011d565b286af00e90ce6124822686630cc4321833882170214085475380ca4c6a3a8c06519bd0b1615c82c48d1b019c346474f834e2aba3a4c45728591d1622d936c8e7f0214783413d834e04f2215c06f085510ee037843a8e7b069ca29473b834e4fb239cc08528f501ce03993e08e6f01cc94c407980c201e203ac06100e901ee030807a80ef018403b422780ca089a04fc085013d09ee044827a82eb021c0ba4179810e05e21f0c06707c10f7e03383de8137021404d43dd80ce0f721f2c06707c90f8e03383e284570194115422980ca08a2116c065045904fe031813e8283018c0a0414380c6050a20dc08b08350276042809c8e571ef43ca47298f7a1dca393c7bd0f111c263e287088d271ed434947198f6a1c9a366c7b50d991c4e3e092ce8e1f1cfc39e470d8e7e1c3a381c7830eed1c063c1876c8dff1eac3cf46fb8f561e5a37bc7ab0ea11bce3d5878a8d371f2434d46f18f921e62377c7c90f211bae39d87808dc31cec3bc46dd8e761d8a36dc77f0e551b563d087288da71e8437546cb8f861bc2318c7b30c611b1e3d886308d371eb431840178d36005a349c693002d0796073806103c91b160328b888d87041c031933482e706940b946c180de4a3a35fc0fb252902d604680b48167023405943218cae0c8211cc06d0471109604984248853024c214423f80da08fa11dc06d047508f6036823c85170244145428581220a12144c09105110d8e33d836287df01bc1f7415780d6055a058c08d016102be04680ae8b4719542d1431f8cae0c7a191c65706450da633d836886cb19ec1b243618cf60d8235ec08f24f90606047818082ff023c0bf4185811e06121f8c06f07e10fce03783f287db01bc1f6407d881e01f235ac09111511a7e03993ae8d33195c9594695875a4aba33cc0fb254118d603692788bff01cc765454580e63b1a28ec0731d85107e0398ebe883301cc75d441780e63ada20ac0731d610fd60398eac879f01cc75443c380e63a9a18ec0731d450bf60398e9a850f01cc74b427d80e63a52137c0731d3d098e0398eb2844717dc34041e5a62201d20b9c087020a062c0b941878f561c320b7c5fb055d042638986fe818f06bc0329336818701bc1fa40838efe1ce203ec04b0c9218f435a804b018e290c5a2867b070a01f497480d11152007c04581a3037e070c99f9401051a10ac03980c31d3501f6063807d193e01f4131804b0cf6031c1c281bf079e070c0d180730c6a18f49f08eef0a423f847fe82bd266e30ec36a816f0f4226c437c819b02664c340af8ba50cf20d0465c407d8096031c33d838501a2068c03e82690096031c33d838501a2068c03e8109009a2d1452180828213012c33d80c7070a0b0c08494391ee9042602580c70cf60e1406881a300fa09a4063804b033a042433d838501a2068c0df807d038603641bf8a4304de088c3e986050aea0b8c0c389bf04e626220c3c63d0c8e4f140f2818702be13c2137c27d1f0107967ce818d1e01061ea45827316ee2dbc0c1c53f16c50426025867b070a070c33e84150a423e748318f010fa6063422589a4818f012c31a86490c7a19ec19b81bf070207940638091267e500497488a9033a0b6c00f8159030e4f140ae86790212060c13141098c9218d418e8109082a26444f7834112dd04264ca89750682285a063c1e50c7a192419b8109018e098c0ce8159278a060e28f8a128213012c31e8649066e20f434a804b037e03e4026867b26820e02063c04b021206740f2863d0c920cdc33e80c71eaa3dcc7ba8ed90fa6112c7b785750ace10cc13789e4818f012c0ce81e50cf618f43248337037e0e040638183050e3e720c1c19d03060a1e29087e904df05649e2418381a63ff483181831e01031e025897b03ca03e431e8649066e06fc41e808b01b611441378f7d1f3a3e0476e8065057a148411187d308de0a1c7ca8f8f018e10cc1d186c7083609d639d875a84df012c4bd81e50c7a192419b81bf107a09bc134804b0c7a192419b81bf107a079407c80db033a022c33d827d04461f4c237828726f605649e289bf04ea4c8213ecfcb1dce06344ba824525423e9a137c0f912f6022c2908fe11ffa3c0403282bd031a038499041e58cf6012c31e8649066e06fc1c0883d00e63a7c7518ea903ca024499f940125d23a9c0ce8e9505b60b84122818d01b625d49f084711d9d0796025867b0c7a192419b81bf070201cc7568e9f1d46069403e808d01a63b3c0ce8e95030718140c682e30fba1f5a061c0731d3e3a8c9f08ea71d2a041c021818d01c2026c0ba86b3012f1f0436d407d80e63aa475682bd012d012e03986490c7a19f433d807d02da4c2c0618395066a1b2c0258ebf203e402c0348389185e07949da8ff304e6060c15882af009a)))) (q (q (ReplayFast.packedGroup 6 0x102e41080d501ae155c47585d50bb6169427c894d0db61894205494d80de01a48719259049a3f4a475c5a501ae032c251860724d1208633b867301ae0354065806f00da01ac0348027003214542ab88210946438c90592591f8a093419883371f920c1c1e88381249a0e1c01f83fb06923c6403d4821804e006401285db0b9e1754410889311d6243c4a683d11fb20efc10f886f03ea47c2619cc3325753f762fb8b3a9fb301b403582ff066d3f5e29688889fa720541ed880e8eeb01b43ba825504a6476a3bac06d00d242a4127909a8817009c00c83d100d23f5c205890f129a20841df8249049a42ea205c06908160f6c7e9881488173f6440a8813103a129c1df92dd08161bdc3ba4fd980de01a4124824d21793f5e034880f1fa7092412690c29f9f238c29688e69f9b14b448046318cca18c496e4fcb903214b44094fc98b9617644104fc580d2009c00c8885111622247e28fc907b6224c2e985cb101222441e8824d077e433a7e4c889110a01bc03480270032435c12688090bb222441e883bf24893f16442806f00da01a40138019240a42bc1ed83fb1126480c2e583d08db7035c06586da9f7f26e41594fbb803e08e238dc6ad0e960ffc38d437383520dca7d7c34702853eae15c87528d1b1a341144fa785160c1c1b14fa3873e0fe41ee47818f021d827ced2b107dd3e6606786089f2b06a41c5931e9f23078c11c4f8f8a4205e27c3c4ad1f0b0ed43284f81857a05da7bec1e105093de632b92869ee706740d0810f25e93dc6036823b0056036a7b7c67b0d013dae1df8f678afe165a7b1c19d0336015405943d58afe0f542f54f618b0a17aa7afc5fb015a0ac2141c01d05053d6e0f982c705393d662fc86809eab1c9c3d34f51811a02442fc821305651e56049808d005a006c3ca8448926f24dc786852b0ff93d3e4a3852d12293d3643b81250ff91c1e38382969e9311fc3064f479e8e444c217910c9e8f10cc21a918e9297252c497853f1275252e29d854112951b6e30c84a2802f1b6c00b4f418a2e4b42288c51118253cfe93f86849e6f17cc79b4f3d8a6e14ac47c4f398de61c82791c08d01220b8c7914f378126023424a844a9e6715fc2cc4f2f84e63c760488f1d1e5e06340c791529e5f3c74046809121ee062c8914f2b84e617b2793c03900e916b62d686509e4717d41584f1d811a02440479119234a064c8a74f198db61aba78bc3231e2b10c41cd488d8946112a3edc88d1e1a14ac3ed4f13807201dc71d87389e1b0234047819c9e0f023404781989e0b063c8934f0183c208ea77dc5f10d013bde0ee825704753bbe02c80b29dd72b1455a83bd154907a6314862b09a1079e0f381e90ca13ba604482b70e593b9e0ee825b04753b96045845b0e253b8609a83229dbb3b742b1856d23993b76928856723953b660dd835f02fd3b5633086849d9f11bc1f94ecb8c4a118425047c78f8e1eda2cdc57f0b353b1e219842f21f93b0e3078ebf8d421efa4c0c98107b93aee290841a9d6f040c08390ee9d67046c97a4eb180be00d2756c58f1d5319bc3284ea7819e1812084c2b705a2042468340b58b4617dc2fc80b484f70adc0ec828f04f53a8e0678e9f84763a6e00f868a9d2f06e408a81569d2b136c23683f29993119c6644e69834e4d540a14e3186be0a226dac5ed1ae30dac13683609a1703d40594d0386ee0c1c1b04cff815a068267ec4a10ae933ee1cd87f70af133ce027868a99cf15f42cc4ce58b52337e377878499ab15f49c94cd18a2e15ca667c133063d332e087817e99930eb41f74cc58fee0e5a1eac5970e4e1e721e5c3cb00420f52661c43d07a931b607b80b2986719342d14c2f877e165a609c66925a12fee18083668a4715042914b8f86020c825c5c301063d2e260a88b878ce213da5bfc2ff16892dee338833496e319143404b678cb619d25b1c2ff06411c1e3788706968b19c40a883349677195c3404b378c761a02596c2e907352ca6104884a964f19541114b238b1a162c01a4b21811602242f74b1185c60e6a587c6550d012c0e180836095f30b8c313435985f60d6256dc7bb0f392abe16d83949553118c24d80da95170d7c6b84a8780ca1d349bf8b652702003411447c1a58e036c046819c8f271e4c2d4409b83921f0404d4a8180b202c2521c427274a2c9251ad39b0e8d28be07580df01d244ea509c3df15b601e24e9d22d057648fa4e0c063099e1d1495b813e9377010403180e1137604f4359cf110d6526ee0c9809a86e70aec1c683729373195c32a821e936f038c21a8045013d267e01f83fb07be260656d807692f718742328602918b17ec22648af84ca50aa456c61b05e922ae07c8053110522a60d981f8914b055c26f816a914303940228437013d225e0438065058206bc5c745bf8c661a022dcc5b90b7e194244ac3b1075e1942443c0c71006089a441c2690d1522061c581e490fb075c35c8277044d21ee23783ee90970bfc95d4047820a011a421c0fd16cd20f622b87128f5301ac3d4483b80361a2a419c2bd03b6022499c482d8c360bca311c6230d0120961548680902f0e041c1830706cd1ffe1bc80da8fef070c1ba47dd83864aaa3ebc39f07b91f262f986808f8b04340ab47c3839602743e0d39b0dcd1ef6028868a808f011c18b81288f6b0eac1e847b388e2181a3d8c3a507d9) (q (ReplayFast.packedGroup 6 0x418e19f8c4ea0af0cfc6a24e899d1235aa6a4c33f1a911bfe37f87cf0d0941561e482150b453a1e19f8e869d130cfc7445051867e356a734c0631cd12b6e56d92e2a09f141c28489dc95370d0454d504d83c20a2a825c5070a1213ec6cc50218f7619d27cdd0210ac615b47cd50219f2e159c82e4ffd8a0e14245e9479f81ce1e7a452c1c111493f2e1fd90208f8703843e14fbf8cfe3efa7dbc6610b4d1c6e075871a90d7234c4354f8f81da4cba443c2c1110d0b1607482c49d9706c47c748af81fa3b2a3a4c0fd115d148e25585228e8b03bc3a4473f80ce1d1201cc0390e7d3ece12c8fb29edb017c7fe43a188a60e824b4c1bd12d13c660de8180909b01047e5413d80c604f2215c0f908551ce606f873882e3021c0458f6d011205c20c2c67b030a00c442680d9164a06ec02548d38cf60094145802301aa4bdc7db806b00d20bf4137810700de106401380d7164a107c22c88d300da0f3c15c8f190bfe156425f81ad27424eaa3bbc04d0eed411602b8220a08717441f7503f803e0a1281ec08701120d6281cc2c3073140de1838332a0670b0c1cd502d8f3640a63d2860ca04f198c3415025805e007410f47658eca08aa810c39f007e093403d86a71a1e4cac1ef80c504591d563aa822c868f0d1c03b501f8c9e0cda7d9c0511f65407612b8846a0331f140b5501788d6180a346c7650d1940560eb8245044d404e238900f838615527c0c1db1f013f8602d813893c7149c29a853313c53c167f08f0523513a36332865f0cc63a32805c367053e4b02804c3c1077e2a8a802c59d20033d543074fff83ae0b041134ffd84ca0a7c2d081df04393fee2c880349fef196c94086829fe70e9436043a1874210bc20d409b818202e40c682930086026a7f8c3670709262e2d9887a92ff039c03a496988d215524b3c96712d225fc0fa898a92d307c40f9899892cf259c4bc81f712d122060d488809fdb024c035832f0652078c32883b5006933962be8ce519cd3fa602c80ae9fcf00841f649019fce242428189009fcf142427f891c9f8b01ac7e283fb07fe463a30bc0d70c2e18123e1c0410f85090e0eb82429dd315bc2a84d079a0e1c147744fe581c2026a7f0c1930316446a7e7c1b50f113f2e0c980e101391f0e0c987c29f93424c84b83f721293f16035806920fe0fdc8414f198a72035c06a806f00d601a401380230c8e18f417e8b2525ee13dc267807312311e7e3cf8074942703a412582b90e264eac353800500e9253682084052055250e15e938a90fb091c43e48fd8bea1a02121c2431f55234e03488d30829235e0d381d091a7035c0368069004e2c9403ec07d083d233e86f843520e522f68e383ff239122663cf86b891271d2c9bf92b52702002c09f464b8c9618fc27948918bce17942c485a290e7032c31085e70bf20bca437c57d0b2d21ae32a86810bee17c447e48538cb61a0a404c2c11cd119de2fd80ad089d18c60d693ce881707dc2ce41e99f9e102c0f485db0c6219da3b8c57d25ba165c3c387708cef3c644474631901214540f485d90ba63f3c33b84f900da01ac19b82f910a6242448e893d1282129c318485388163f3c0f485db1fcd07a67e7880903d2102c03780270032009428a8fcb10d6232443f88bd1182120c47588d70baa173c1e888cf043e214c46983bf07b647ba435c8090a2a3f3c205806f00da01a40138019067a21ac44788891116120c44c85cf0baa224c44883d107b60efc7f090ca90d7202428a8fcf0cee13e4205806d00d623ac19b886710ba218417c8483094e21cc2ea85cf10d621bc318c57d0c611d9600a800714251bce21683d283d33f3c0f485d50b963f4c0908809081614543b286f31212120c48846f3901213e42058fe509061bca3b2c809081614542028fc483d33f4c09081e90eca250c2e7852d1221250e7e9812103d21d944a1852d1219250e7e9812103d21d944a68fd310121454090840b03d21d94013801907a201bc03480250a5a243c480891107b6176c5888813043a20e40f991ef080a427a3b5c4a725b91d9640484f911ce242449e89430a2a0efc2e786f3923a250425392dd259a12f20f4c40b10123f4c09084f91fd2239c484893d0a2a0efc48e84a7097a1dac3b286f30ede165c0f483ff1f913fa6241894c9fcf120c4888fe58a5a250a7f0c24d24013f4e035806902c13f2606b80d500d2009c00c855721a60f442e585d50c0e43aa7e2c40b01ae0354037806907ee155c86d4f19890622624a6c52d11c522167ac821e90132024205806f00d22534873925d07fe4b5c442480980de01ac4048f191032253427788150a02203a78cc94d25a201ac03784ef01ae199c33585db0c0e3c6444548eb8cd63f62404c40b00de01b4035894d09de20247e2920711d645f2404c06b00de13bc034824d21b620241fe88e4933f0e7c4cf485390a607d44674fc580de01b403483fd081242b2404c06f00d601a48739085098e436a205c40b00de01ac034894d09de2024873908521b6131c96b888a9013102c40492d09e3301bc035926b24c2131c8d148eb898e2392404c40b129a199c3358f191012176c47588929e33035c065806d049a0954905941723fd253606b80d51826155a410c177100604fa205c5151042035c06a806f00da01a42ab88eb0bb6102c90590b3240e18948ff82551fa5) (ReplayFast.packedGroup 6 0x49ea9cfc52f0a4a31ba9ceca7b067a314a77dc6551df54e662c28db51da94e5629f8d4096db19bc5b650278a82409a9c9c2cb0c1d4e463dc87b70f3649fc2f7851b10a54e2e655833f18914b2e0e192ca98e332642948c70a6df0c1c9b753898cc61a129c2c5eb0c521a1281bc3771a0619c481b47698ed21e9a9c1d1f323dd4dc632a9370a6fb0c1c335936ea3e714b42928e04a3df3954708517ba2ee45ec20283f7213d45ee8bd84cf23e545de8f784cf22ed4de61ed8fb6a6ef120c330853f25854dd61bb8396a6e70e9c21453718bee3dba94fc53d253d375629785251ba937960fb81f51479376e6ed85290a4a37926edce590a5e376a316c62d06314dbe81b8360a6db19bc2c88650a6d7397c2928e72a61b015407a80aea607150429e8e3ea29f437c72c852b143d437e2928531142d434e1a18a549ec330342928c189bcf0a141b34ddd9806149460749979bba265c2958c009bbb1494298899497b72f6c292852f1bb936f61a08a7297b7379c2948e5a95f3346451dc50d0b32261e9458674900307dc51d44ed8be63dba22fc5411c6d0ed61da8bdb0a6e265a1dac52f0a6226421cad0df17d50aae4c382ab072a381498c85251c210e564c382ab08520ed41d983950556261c22f8beb085200cc142930c88bf261c1558429076a0ecc213846b08be2fac2fa8af91a720cfc1cace2515b63202155c3950be64c0c15543958556261c276930308520ed42e783b315b6188464383951c0614a46e24395881e0e547b088011da913b621382ab01b210a41d983b515b60e0c23592bd0b9e00cc4c390d3050a0d8432184ed26d631e42948dc51aee453c6de536b9c164c7e2948dcca1a7194c9ad4adb8ca619ec183866b0ca10aae56d936b0be60aac98c89871ede18cc98f849998f2149463d42ab8be6126486982aa893317cc24c536b95b6261c213842908be11ac019936b050a340c635852918f14dae2fa8af8a6d34da4292852b13ed4da66ff853113e94d9e69885251a654d362948d2495b74d3456d53658a52372a56dc98715b6103c9b38d311a7e34f4699853d26ca34dc4c383410ba22a429b3c33f266b38242928e1486d30c1c1b44adb930e2fbc9b39335081e15c427c8adb17d2261c5d985d1252d4d9e4c391a2a6cb3d8440091a4a6c7149c73353618be61e2a9aec4a71c654d6e2fa8f6e961f17c4587535583ee07d451944ed876613b29a8c53526a14d0e29385331ba9261e9a185f326aa261c2135355a68617cc6e944ed8a2a13b272ac5270a5a39529a8c5270a5a28329a1d30326864d362ba933588be4cd29a3c5270a6637725ecc52717b144361d3910ca6874d1c9a69342a69f149c72f534d8a4e14b47b78633263e3262979c23525e52f662998bd8a68f14d49a182e32186109c293852d093228329a1d343268e4d2e29685271cb14d266ab833d15b94d1e2968527067e353a9a2c5331bb54d0e293852d18014d061a18a569ba7149c299852d1ba54cfe293852d1cb54cf62938e6ca677149c60653398686298299bc03305094cd624a8426a6670cfc54c53318a6e2d1a4f7c53313dd27ae29989eaa65f09b46814a4783ea291a996c3071a060ddc3358f7d0665260e29a8982a3cf18848f353298f7e1bec2d350978b0a425a991c50d178d4c863378336a63f340c1bb9036a63b19c40a884f0a6370ba43135319892a15d281bcf7d206d4c4e29b8dc2a62314dc5eb49e78a66279a4e3c533138d4c3619f8d391a063202983c33f13a13e161d98f84a60b03f417753038ca63dba97bc30706ee0d8a979c66f206d4bc61e685a293cb279497889df0a5e27da978c5310a6e37024f2c5330a5a14d44f252ef940214dc6e552e99a4a14dc4e452cf867e2f5a966cc8525234a445cc52c786822a5a248c33f09214ae610682ae9a9b197c6a64a9b867e2a6a959c33d157945468a89157031a4422547c341151d29461a18a50a187117c861439586d60e52695c33f1a55365e27f850b1b2d4ac633d83071d59124619e8ae8855719ec17182af056212441558b250c7600c41b3836103760602957c5050ce94ab60678b2495b72b6c7b04a79868229e2955c67516ce197c64b5281a50232ca951c0d907052bc65788d6ea53f14fc717479d8f3a1c9c7b352998a162f5294bc34314a52a561a08a94a52b0cfc1a08aa0a5230cfc621528f867e3562940c33f189549f619f8d50a4f305b40ce50e3895a00d26b5c33f1ad5126624c82e321c612440138b24893302b4049846b164a009c1d386770932036c0bd819c961f19ec58750e3815a024c1718af9092210e424c90e302f6036a93ac2450b51468e8d18be2a4b314242858daca49b14242858da8a47f0cd4905c1b9022a06028ffc33f1a6d47c62358604a393149460551c7890618328d4c2db041a0ad28a7c541229d46963308682a34714945f2517d89f24b5a8a9c37d0669453e1ed9260a2770cf453e410b81ca042a893c5030a1a35f288dc4af0ca1052e0a584f6a22749fc2a1510d80be0f42578c33d067e2bc286fc33f1a71434e04982e309222c9401383a721a6437c871c67b0d02113c31d84990ffe0d8a86fc2e3092219ec04980a501b61a041bc863b06c5434e1af839889231244861c46b0c4d406680c8168a12f0f6c2d3509596ce19d432f8bfea1273ff45fa508589f24b42841c4fd1b65))) (q (ReplayFast.packedGroup 6 0x15043318b4b26fa0dac2948687168e2f5c0fb9434969714a46354ab78cf61e2c2fe932f0bb6086c1e58dff0a662f645a58d27156e200416391e6a65f34c45f185db27b11c1e383931f8a4e4c7a383d3471c151a0e9b2868282f705ec9654683a8264ee499e87072852150429386630d061f2c3cd85ed265e3212383cb75199e302c0fb8ca31a060ddc13683990bda0b0c38353b9a772504e9b18e24a773060c33d93b90be62cec155867b0be62cec24a9412a853149c6fd5413a852149c04a8b5f28262fbaa14c09516ea302ca09c1f7282605ec2ba855908e2189c1618f33284b509414e541386ce09b414d53b9a67a4ee4293877b9aae2dd47198e6b0596198ca098c0b03ee1dec342836b06c209b49385413a5be328a9dccdfb16be34f471486631c1215045b781ed03ee4aec5f7533da67a38aa155c5f3092a112c155846914854d960c19365206705ec9dc4d71a066183a2f7cd710a3617ba9dcccd10a2e123e2ac848f0af14d960c1867b0f1606742218ffaa68b033c2ac5037a06e149c9b25037a68a38227fdc5170af138b61df8d7a9bff0f041df8d789b6b12a42558dfa892f125c24780da8307060c6ff8db523de38326ffd42d030737fc71681829bff060c18394329a9f19b43288ca98b1e3fea5b7c2cb0ef61a0a0c1c18316de353c9ba8ca896df2dbc6a7941328ce060ca318dff2852149c81b8c989bff4ee42bf8b591be237fca34c1f70a8216649cb8852a8c751a481b8cac96df504ca33818328c6196ca35852715f22dbaa35c65b15f22d626a7d41328ce060c19f8d4ea8d3385c27f8e40a6db4db401a5467999e060c600546597ea14145e6546383064cfaa30c0330439134e3e884d2830714940c1545f946e2cb45ae4b33867e2ccaa2dc26d0f3617b251dc1f32515148e09d83308307148c0c18a3b206e327a51dc523030640dca0993e10cb6333ca2d8a3b16314c2615d80f1261128ee2bf81f71476316aa2dcbe30a12301c947cb670f721e1c7b58bca8307504c66793e1282247cca2f865b15f2060c7fb4af983ee4a2a291cccf0a4609e4a2d81f7251e504c32d833f1aaa15fc57c545f8a0614246f7528fa8b64a3ca09545b999e5042a2cc52d15fd0cee7be833aa8af080c1078034a8ab0cfc6065453867e2fc2a25c67125c9504ea09944aa8a317cc227544d8a4e2dd2a25c523266941468288c0ea8930cfc5f35429a06e31ea938d42924e1511e623833f1739510e57f833f16611e763ce85eca883076c683c2b71a0d50fe2f9844ca87b0cfc57f542184da0a5a945c67525163ccaa09c523269550263b787b6948f07dc52345239b6a50842918e0d0a4650846da91ef8a4e394279fcf3f0f45148ea1091ef25aa148a9c4c2cf20023cca291d4210a464cb4a1c53618afe129c34d87850e3a166c25d8318a67f4cfc70b45238a4637020bec02f02f91dee2bf87cb0f9e1e1c384879b0d42166c14e85eb28261842291d4210ef6148c716c30728711deea10943a8a475084969867b26c2353c32994390cd64df4a04836b02da38b42938df11c2e2f9470993890a8207dc16587cb1ae21e1c384877b0c22166c14e94130a4538b66ff8e2d0f961e1c7b58d9ca71337c49c48e169c5b38b49c48e5aa8772dbc2938b589a9f353c2938d32a87331ec2938c98815302a40d05421a84214b49968498900307d440054378a5a389aa1ad3971e65291e5238b0ca8433704a10942d9b6a5062a10c67b26c24ef4292942d25a650d4165852d17c6183ca1087a49cbb149472e5413812a0ee42079412a86b14b42928d30a86714b424c542f8a4a50b62968b56830714f40c1542b8a4a35629cac53d27291bfe37f85ed8afe17b214dc1f7053650a6a128f32a84f14b46c154258e1a1e3a9dec52d277950662969418a8431e1c0fb8f3323e5507e29685251afd50767aa8614a82314b4a0854198a4a3802a0bc5251c05504e23a8448a82314945f14f8588d63e14592540f83ee339aa04c67b1bce0d9c0179408a81722540615409806612c40f354038bfa1a022aac4f109e611b42aa5401895a4a329fec2110d314fe616582c915213afe75f8614a7eb0c0466753f1895a19429f7c40f0772111a9f6c137042e0c82600cbe50a4e30029f2c53f23494f8e70382cb16ad4f86292852d1c154f6e1c183629b2b19846ca53d9867a2b029ebc6ef0f45378e2998de2a70b0b2c1648a969b6b4dc46e04d718f4a1e8c3cd927f0d061a243148db48bdf1e943d1879b24fe17bc6b893849ba7183475f92e29b83374c6e053d3965a29ba8d1cbd923454f3e00f8033079937066e0852f0a4a36fa6e0cdc10a5237fa754c6550b123aa2524ca4906862e4a555c34115554f3670b850d1b194f1e655850718cd4f0e1a08a6aa6474f0c6994ffd9ffa2f4c60b850717dd3ff69e38ffd26454f1e5e6850b17c94f0e2868d14a78331ec2858c5ca77f14b42938d4ea75b0cfc1a08a64a59703449655127867e0d04548488d811a024c06480d31119412e034806b02d138fe71f904b224e4eb29dec5251c0d38fe9de93b91c7d4ef66f88e150a0a36029dcc4ff0a1636429dbc06b00d2059a9d7c08f0056379a71fcdab09fa38fa9d6cdfb0a02362a9d4c50317914e962c285eca6734ce4606853b17fd4ce629f853d17e50c3e99c8bc282fb05f46f3430d861a0c3c01a53a18906) (q (ReplayFast.packedGroup 6 0x292602c80ad079a00cc14544918922292257bc949127214ec495430f861e4a5457b833d1ae946f633884af061619428bec4ab0a824b7269dcffd067e34ea283cd3b1ffa0cfc7fe8d3b17e6124419e8507156134866909259279944ee0a8931d09de12b41f7508597e634f2819c0ad089540a60a883309c9304cc1914dff971214626ebcffd1a760cfc69fd3c7190934ee69d8d231a7a141c6b14d3ba646142c2848d1a9a4336ec71585071d0133662858cd898c70e241c591bc987b384c71e84fd1b512fce565833d17dd2f661b78c3c97a3149c68041118222044c3284bb9959614cc55e430f861e30b21abc33306ae0e02580d2f503312bf6530913b1541124624892c71ac5292660b8a5906862ee2341c36f1da917be03580d507020cc225ac65d1c910f061e0939d1751123ea298d3e87834eb4524417b87824dd40be848f02f6318c2858c8082f7060c27c857302f615e478684b50a16222424b44b5830613e42b9817b0a7215e4786849711e212d4471448f82fa123c5ec859a891f060c27c857302f6123a1e0c17d09f2060c9b183c08a370cfc57e43c182fa0f0428d86830bde4b7c580850b067e2f42580c50b1a4117be69c92df23cd146e1e0851b02fa1a0c2f78b0125be19cc293827896034b7ca2145ef860e17bc96f8d9f0a162c0419f8bf31bae2f2a5f9c33f25312c0629390328bdf19c496f85ef16022dbe8148d3a96030c1c8be8bb31a7e07dc32d8f330f0a4dbc93f92fa8d070f0428d867102fa13e43418b01289a19c48424b01a5a22d7a341cb0102fa0f0496f851b0ce20c1c842868296670efc6db4b0182fa0f0428d867109f20c1c9688dfe8a3705f41e092df0a364d94a09839509fe352426e451b82fa0f0496f83070a362dbca2184ff16662c025b7cb6f0a4e13fc5f9833f1a812dbe2f78b6f205245f66eb945296df15fc5d98d3f28d234ba2f7c5ef1a61146e0be83c1060e2dbc8be851b0a4e2d7a5b7c3c126ca4b7c1838b6f0a4e146a5b7c51b1c562fbc69e8e291bf607dc331854116dd4d960be84f925ae0f029b1c4950af14a462258a43084226321e0d3f5078205f4948850b18b7149c62d4d9f8a16149c6cf44b590a612d49a3c7cb0f0e3d9a6cbcd971b0e14146fb532f9a2a14146974d7f9afe142c27f8d8e9aff37bc2828d7ea06734c42858d188783166c0c1851102fa13e457c81830ca640cc1e0532da57e2c0a83fd18f20fe0ffc8c5531f96ce19d419f8d4ca5973a5c0cd528f892615627adc6611c8d309e066838295e32bc461343c1830619ec9ed92cb078135560fb81f514892be632192d0956f0e941f84a3b8afe17aa3bdc46b28b9146e3bd8e6c82fb146c9ba817d1902149c64f417d8a3605f451d863b060e2be46aa84ed156d3556180860b060e3d6c57f834128bd2be628d8a3b060e0c0457c817c9477146c0be8d5526ea28ec831cb150a4e2c6251dcf5b0a4e329432d8a3b27a53d6e643865b14762cb45354d558a36333c0be937515f32be42938d5495f32c545cc8af9190d35566508ca51a074bb4603cbd7166b0dac81c4ab78a4e2ada28dcb350a360c1c1808e2d02f92cd60be851b06020c1c948451b82fa146c59a8d55180e340a6aac5271eb5340e2938d54966b34e468191e68a37146c2938b3502fa146c6679455067e4a3a59ac51b166a05f428d8ccf0a4e2edc57c8d588a37146c0be8ccf20c650f40be833f02fa2fc432d8a3b14a62d9c3dc87b70f3649fc9cc85d117d1418e6678d3f17662cc457cc65b15f12e96831833f1749418e8318bbe9c5b149ca2345ef867e2f8a28dc17d199e146c2f78e2d067e4b4e2938c089c5b40a42f7cd3b0a4e38b228dc17d199e17bc28d92d3067e2c34976838917ad4b4e19f82cb17ae4cea28dd1e70a36514a2f7ce2d0a4e34e42f78b30980f149c19f8c06a3cf0cfc5f55029867e2fb2802ce070a52372228dcb670f7e1a843dc879b0afe3fdc30785eb0a364f8a7c3d45725753d6e96f8c9e9c5b35646aa92ed16ce0dac3dc945b06c112a625484a71a81340e96f8c8097af3b0c5b345ef9a6234ec69f85ef0cb62d9c945860f051e4e421e0cbd703390cee1e08e2c82fb05f419d83070b352f5e34084430ae917f6605852717dd13762938c068677060c3218f4082fb17f40be8bd9206d05f62fe8bd9282605f419d852709b92b765c681f7185513766518da11a060efc136879c8677060c7158e09067611d424a8bd71c510cee0c185750af2137426f8c851a060ddc19d459ba3ce3212155c787205105f66ff93631bfe060c33d817d0be62cec1558527012a355c5ba8e6d181607dc6d083bf0b361e143c7927f0de21c349cc8f5b1cc6174456e417d9bfe51346ff817d0d0738142938dff181639ac0fb82cb1b420efc802417da89a05f423a8e050a4e39ac6d082cb283a3daa0bed1e71c0a149c338865702fa4ebc33d89351cd61a0c56e831f25764b04a2b81971f0e0eac22451e78a4e328a702c5271aad37fe0c18b5f1c56389469e8e091bfe12546eb8e289bff060c2bc85130305375e16585ef0c1d2cd62938b3497b314440c14bd78bde1832341c1f3271117f634190370bfa4cb45a5cbd70a4e2d2a5ebcc79156f14cc63745fd8bfa2adc29385291b8d2ade6eb85331c0917f633d878b0bfa4b4c55b8bd70a4e34bc5f085db067a2afa5ebd31f0a4e) (ReplayFast.packedGroup 6 0x3f64447517f9202035c303490180da01ac8bf89450682219c44782ff0662512c480836b25da25223f5c9090a6a1faa8bfc1e900de01b403593c722fe482426792d512394f1e0f4853900de01b40358069111e09343358337210e437432784cf170e24729e0c66f0b8d4ee69d880769f4f079c7d3539da5b6087a672c66119c94da605688c4a6a34d449b450558bf641523afc67b0ebd4e3e3358f40a093412400092bd0095202603288089133039c44c489380c6224a4c0c405007e01da39ec6f90d5a01d400382288e371c6c1ff92b50e7a004c0028980a717021c318538785c2036a9bec5f91edd4d162998c80a64b082495d531d81fa0e6a981c05d0799327e1048698936326c42958c9e8f8f1f1c5b352f180b201740cc528d81b21812024c5d70091487e04680930899054e0a984f326ba13c28f2c153066d446e94a911aa387052419b4b7b82a24c743278b7aa187096419b40f381e602ca631cc63243e0e3c8e14d27a3ca349c2998d3091f3149c29988f89eb74e2c5cf4d3f867e2eaa587c64d0c7e0cd22e0c19902d605842898e968a0f196c7ad41ef808206a47f241c78b821942085c1ef1a7d01262f88049251a071c28382130b920acc15a8f0105ca2c3c86183c90d161a6410985f1056a430c21685c9051a1954525937d005e4d14312861b19920364228846916764bd41c085ff07864e1c9bd827d0a3a09bc0d88043021539661c081bb0339141e2e480490be2195458792f126064a3458792f10782141c02481c70be2195499286250d024a248198677199239644558dff0a894bc69b88b0f809217c432a8b0f25e14df62258d870c454c0e24a86811b0e113a72cc969033935d69818d751cb1430e2f886551ede430a978c68103420674614812b24360364213804a9493163452452b3860e512a861c5f10566168c2c6828a960319c49f844b59d1a12d2525c28b0565071e0e3928d009217c432a83c1149613e42838f6f218642142bc8573092a126c58092b31a4613f46a54b0182a215340b48b010d15430e94b850b1a5b34b41a1938e9a5b2ebc1a08a8c94974a3402492f1149617c424a844b089e0f1c8618b24949719542f88f6f251a292c84292b31a59292e1879297149614cc54752b38a664acc5ef4d2d8a6634b25d8c47525352a3e5478bb0a5e34a3424892f127394d369a48c0a9e571614795532f84320774a254a95952a2eda978d28d241f4df42484ead85fe3ab214bc273052d47ae99784ff0a16345a8f2c527269944f69ee8414a1874bc48615135811e02441b34a498be22922619c093186544ce09981a0852b0a54907913d052647aa14ad133051e0a5489a5133a2660a448f253af882a4f7402553ad81920bba9a2c5f10c4a2c9421383c7089d30a63408c2903392c0600e813116014bc606782eea51b01242f886550d0206740d09259a7920e5a90dc1bb25e9361e469819d0342023c3af810f279201740258c33874e00d2214c4290b160e9c2d14b7186822a92524c01f00664bc23b1c2e30569071e2f88655038e1a02024c5f10092195434087770ec520be1bd85548ec70e6c30d841c8ebf00cc01792f5105e0364143cb25009507be9e0850d251904a632a911b2801012658787630b921ddc2f8860b0caa49645248b7106221a0432286490b464fb41038c3305120fd4099851d082e0a1c0248545080612e466b8d8704e62cf2024c417050e012428e855b031215d4138819b1d2a4c2c20c82fd08aa0fdc081848b025207bc3af4b718ec617c432a921b16e2168a90dc5f10ec6292492c8057043230cc01985750af2144c87380b3131a111a873c0cd26893d6e7468f5a986712546364a498ec61ddc04685f121ce486c27c85071866015c524806b0266059a90dd0e70ec602342f88655243630cc02b8a49245f234c340521b878249643b185c90be248bc2d1864d0b1a0a2490d823b289548be1e092fb21ce4964046805704324fec94a81dd2896486e18784910a32153c9d693951fee486c59c922f15e14eb6248830f14964e762969084a6bb11b41f7522f84e6334a906d2f50335439e0199259004217c43b1858b0b460864667864916750b16873921b245e0b1490652eb8a8a2cea912c0f525d542fe85f922507f6489a92cc5c90eee17c432a80ad273a1a042149259083936d66da935d1c114e7605687630b9217c432a858b0b460a9c340939d24b20004025539da186109a946cc5718ba14246334763961e17243b143578cde0d5a524d28d26462922629c66f252a19425eccbd918a530c61b78c309ac7358c69e4a4b94964e661b792eca7232a349c7c33f149d298e5318a649ac714b46b148a5914a05829c4cad3067a352a9bec52d252d434e8698bb526df0d045495297a24e4a5c5d953659a7a0dbc677533fa7c24cfa9b1c1190ca14ab60668380949304bc18f476394924e3c3b1511b8ce2446a777c12f00691d8e5248763074e10f49568eeea6470c0c18280348ec729242f8865524b21d8c313529586124a5297dc06d0bdd496692c8680a5d73e64313476380b21d8a963c1c102d14a66a0492dc949316845245295861600d224fc463093d4966975804aa3cf065c0b54a1380ca284a524c0ad26e62922869c33f21a535d629f8e32949317c452482af00b202b43bb8655079a00cc11d807d0d01292e19f83431495)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d45f244b7909e165a040c08107c213e4090816a87c309a41cd40819bae50f4040807f283a502432a83d1096e0e7412086530bba4a8413082690b4a50b418b8fa91f423ed415c83e10e9a2d94116542d8c76195ca2b44b7a87a01fca0e9409285a12dc27c86330ca618e49fd84f31bf550b627c86330c7250b428593fb09e55076a2a943d0102194c32b92a104c209a4a2d941d062e2ecc2858bc0a8b718cc31d86530cae3ec425c93fb066e4b32a0ed45b062e5072a2dc63b0ca6195ca25945b09724b32a2dd003071e3e22a2ad43d010218ec32b9455254209847d8831728af5074a258b94a8ab194c32b84b91b16514e5e3833f1a29513620384092061510e6c0812513b550f627c812102ce12dc9fd54338d4e01d2a0ec6530cae50b45fe53fb8ca6195c9668151285a37ea3a0cd0f0e814f1e0758980a087194c32b941c940f195432b8a0717ed375e5968dd7278e13e49fd93ff208650cc06d94358a9a15caa19c54b092615c2821c4f92085504e3298a170a4e28029fdcdd709f204843298657285a3d345fe89272826066c2b993fb0af150b68f58657285a0cfc2858be090c70cfc431542d8cae47ac19f8bc8a853070c2b9541d97fa504e3298dfb024a28226ebc4f9024205943298e3f02a2195c5968dd6a08718cc31c802d01a6410c27981510fb54f1e27c93c7093615e29e3cb2d010213e409086530cae38fc9e38dd6a81319543ad54018a4e36827a6c1210ca6195c7838f4d12294ffe319863900d601bc27953fb837a2aa2503c125140d2a9e2858aa6a7e306843bb816a9397195c6978bb5024a272a9f6d4350d094f8e2e38f91064a1942938c27324e14f7626d8694a7b7044401a511ba23600d29ecd41d0b394206030806300ce42029e9c1ad034a41e286dd00104a2436a2a1c67102a213ca269c4a70cc6150c29f84fb09a503ce02680f2a79b015c6364287850e0e9c02553c99ed6142c4c353c782a2059a9d9c4710c094e5e30d9016a61319849615299892a111a904c25903ba0cac11c5207835203bc7844ed788c20fca0c5c18b1ea6064c76b418b831e062c76d4b3f967e21228cbc0fb0d8200b406d4cc5998a0e6a8c5caed14be07dc522517f83e207cc60f4cc580d615e42b98cc50af203ec00d8882a00300f4800517b807a01da8bbc24b0e790f6603383d90e2544662da823aa1b74ffc168502da76601d2800c25100e9188e0c2826e887f1a0421f862301fa12827ebc0cd01b212827e6c32b07253f160448087223104260ec828f02113ab607c839a898b069c26281f89ae3078411c40c388ce0eb40614a8784360a8c3a9c2ff00b60c7a00aca8707be003c00a87529883310419f8b9695fb05440b44af788a61222506d323006a04b418f49f78cae3ab24b2c60d1eaa165a4a4c901166a25224aec3bf0a1625664c3859c92934004673494588ae06dc984494186f60e4a49ec36b044a0cca48ec6fb0f9d24664fb852714192426108884a92033b549cb8ce691e3182c2d2824111d719cc2f248e78cb60e5c1b586850f9e1a846b845eba05a17aa472cafd17560cf462a4805812202341568804916716dc2a9488f84322e2c144484784b2211a0fec0fb00d2070c0fe487988b20e8c1ee4875822a3c62359c84d0d6604f224fc0fb0ade127a430c52d004d1fae07480788bdf01b403585ee8cd321843f58875209517be33485ee90eb009c4738fd70a7e13e448047eb8fd621867e68026903314fc0f447eb804e20640f487ea9033009c29f88b28cd30c1c19b435986b213e482543598cd20d640f480270fd7149449a466986b2009c40c88610cd619a43f54861924e19c444e481986b2009c25f8819004e14fc335889e8db7009c46d81e90cd221e21acc35910c21b6c013887510f3230429f88de90eb19c443f4861867e1b6c01388510ce2223c43046db86b201b403586db067e2144198887510f11b6e036806b10fe0cc443a88de86b3239436d88eb06b2009c7e68909127223c444f84ab0cde257494c92e29213009c7eb890190ea23b2472c02706b21b6c281850d11c923b6036806b066123ae36d886691cf009c459c52d122d21d61b587c686b31b6c013835910ea21840f4888f8a7e21e2433c867004d0d6636d802706b2219e57b853f0a7a246240cc9650a7e249a1acc0d701aa155c01381e912ca249c476835907b62564337889c86b314fc1c3806f00da01ac034919721b6481c44e824d06620d241b583770e46150c4598f1126561f2c36186c50e5e0d623f5c88b0a7e227a36dc0270ce23f5a363c5390f8d132e036806b0c9a18fc19b402780da01ac447833106d6252482584f9004e4bb44a2402783d214e436d881900de01b40358027111e19ac19b85d30bb2193c17c8941127a239c5c3857d123a19941ed84cb0d8e1bec7db8948804f1b6c40c80d7019601bc0358069004e00642ed85d90fd6239c2519193210210141e8918a8fd71b6c40c85db01ae032c25188e70bb2009c00c83d11f891b6e44787eb128a07a429c86db048201bc036806b004e006401288eb0baa19ac433821f127a0cdc0fa88e70c9e2e1c48e890907a20efc8bb47eb8682219c44792df0fd51b6e904886722fe2404120806f00d601a40138019004a0d044a281e90b964b5449e821f123a07d436d88e707a245ea7ecc66f1fb148268bf89010b62) (ReplayFast.packedGroup 6 0x2fea39fc73f11463b2a402c827100a09cc4054845908a257c13988b092e7082472448c99a6614c44e447df919214c43ef496d930e3d9a493c5310a5a27e22b4c5690a56149c4de4569937e14d467543d5889e112c1dc840f07a915762ae8569258502c607a80b08e6319549be43b58a060202177c1210ca6195c1778317076a0cfc4b68731124e2e4c5da897319062cb49664973a53a2ed462b8a1f18f5249e32a8d2f1be60e5c1b58dfd0cb64fb46fb473192da0bbc1da8341067e0c5c0408125124e1cc42938d408e6302041778317076a0d044b68125124e1cc42938c888e6325b404082ef062e0ed41a08125124e1cc45058a070cb625744ec4731872e0dec1bb896d0e620bbc18b83b5024a049c090819b133a3ddc4b98fbc933b18cc31d8257261e0cda4b9c0ef06820cfc1348ea50a5a2fd2398c39706d602041778317076a0d044b68125124e0484536897306ee066c5428ad502da1bd432d90210e61249e090929d1396249c4b5899d14e1272e94e8bb512fb14b4a1c496d85de0ed41a0833f02420e6c4be91271526049456981a112d925f6090839b05de0ed419f8081062e25f44e581a11a5e049409181270caa35141a086531a2e0efc5278bf31f12400c076903504ce146475a855b17eb40b40e94bf38342015c32a865707960f4467f80332089293e3298fa91eee3f047de8fb101e2146402c94090ab63ed426283ff1e6a0574752497d87364a7452786530cae4b342968c48876b194c1da897d0736352c94e8d6295a7194c32b8bf3078125f61da82ef062e194c4be8dfb1a7a2b4c5c9c92727f52b4e329929d1c2a2cb46c58e29143f120c1328fbc92fb25f413282ef062e25f409283b51f7a3ddc077824106921c64374852d03a525f61778125062e0204090865312fa325494e89b3195626760d08a1f1eee3f047de85671f861ddc4ce4a1f8caa195c50f497d85de0c5c493865312cf149c7194927824205440b080f91bae1a2c3bb8f771f7a3cd40298edf1f6210dc35943b585de0484329833d17260ed44be812512ce06844938ad317e705445e1c77702c1249e09082ef067a2e4c1da897d024a259c0cd8bc3062e3ddc1c58fad037602041c38f4d0ca62ed44938cdb0ca619547218fc10cfe366428c83bf0aea3ec42348381079640cc0be4bc3876a0484177833d1726194c5fa826515a525f632986571bf62ed45f949678242194c8218bb512f90ed65c982ef067a0c5c1da8bc30102259c09086550ca62fd46fd8e4320862b4c6cc81a1077e015c69f8eaf07fe3e0c1c78f890eb63e327c1c65520061d6c8034d3f8c6618ec0ae90c297eb18cc31d92e502a2058412c8dd697873ea41c78f7697270e1c3298657192a4b3494e852d19550bbe329865705de2ff432b8653253a2e4a5dac6330c764b940a8825d02c12e4e60b86530cae47224b3d011071e3e5a177c08105de259c32b839b176a3e0c3298bc3071e2e4c7cb4bc38cae0e6c5da8f830ca640445c9c51928ba15d24b3c2ef01020e6c0909443149e0e6c32b8b931f064bb44b34a4f8c6618ec972815104c205824b3c6571a7d0ed67c9838f20190bbe0908657076a293c0b5816112ce0bbc28981510a5a2e7a177c3b50cae2e6c0908a4f02d60e1c1a182ef0c6618ec32985190aea516c9f94a4f870e0d0c13482ef82421954329865714aa0f0494b8a5b02a2058407c87770d16293c1778053077e0a347a18f8913763bb21dac0810ca6195c1da8bc317ea3fc4134933907813fc61348ff09323264429989929fe30e5c2ba865706d63fc499cc6550c6618ec329863925ca2e242db85e297eb15d432b8bb517ea0e5c1b58bff26721f1a5e1c3b50aea0204090865302d6058428c815117860dac2ba86571fe32e7c5d587c70a7a2e72716c6550c6e18cc32985e70bba097c2e34bc38cae0e5c7168bb2876b0204090945f076a05ac4cec4df02c10ed631d86530cae0ed41cb8b4504d20f021dac5390cae0dac1da87c717850ed607c8069076a05440ae87db0fba417a1dac0f9024218cc31d867f0cae0594289899d25ca09743bb868b0342014c22783b4933b04840b28513038614e41c2899d1fe206040d0818305b61dda7f8c0f9003a220a4cec36b024218ec32b819b1fe2518c0c587c71339518e15093caa8bf020432b8bb528be0e5aa2dc36b0a72020432b945aa8bf0dac32b945d8a72516e3e38bfe9bff15d46ff4f8387160e247c154578ace06ac0e84eaf9d420e3c7574e3b9c761ce25dbcbb71765515671692cca8871954319863b0ca619fc32b83c10bc6179c97285b50c4d50f61ff8fb4976f149c5db419183221bd29c4c6530a314dbe9c4833f26dd50b602c844aa83b171c2f153fb8ca632149e186571731424e1a08b9ea09f194c32b909317c13ff60eb824704553e8670c81f51595379632986570781020627c8121010205aa582ca59181e07cc5824cc59bca2de40f88ae0943f0a9c10d49678cae2f840a88b988103048404084f902ca194c9fd8cc5097338fc0a8810a8103020427c812109721ddc0d08a1f0af24bfc7c484b909f2048432a86530cfe195c3bb8dd70bce068450f857925fe18947d889671dd9287e32986571ffa04948278a1f0a16510a4b3c193056a259a6ebc6570caa014410f81df043619fc3bb84310561213e31285e68e9b195432b8e0d1586)) (q (ReplayFast.packedGroup 6 0x122c94b43b58ca6195c1da848b89a60c3a1dac6530cae4212040c6530cae02041da84fb2109122603585790ae6124c0e0836888473bc47a289bb1e3d0d9e0d384c7028507ee77c8f2513763d2a0a5c10326bd025e16f82e3129500e60a580970542051c319863b0ca6195c16f82e3078218942bc8575007201640ad8197066a070c40b403982960b8c16f8039140e18942ba86570ca60f040fd807102c23c94035814d07fe0da42368f1e83f7052c01c80710caa194c32b82df05c604840b5851304a6281c18b8a5b14be294c52a865f279229720a5c09700e2051c329865705be0b8c0a5805902d62b4c28c414b85be0b8c32b8653078200e41298097054200f4038828d031202b41b3842302c2065c24481d903f63d4c798875701d6052a0fdc253007a194c4bf86a90d9607ec2468f2d034a122a246c653034e122e0f2833f1bb512267ae8f3b1efe039c3ab44238ca60f4e0a8851886cf062417182df0cae194c01c82530782025c150803d00e218ec8f3816906ce05340a883d31f2e22041c0902287a7194c281936f209d05ce9998a5a812f025c01c82df05c6281a04bc6250c36416430d803901d63c0c04b803d04a601d204bc3ff080a195414686a927361ce42168433079640bc211902a80b3015409c403b80b21954661403985be0b8c01c80e701be3ddc5688eda807317d431280970072186c01d82a71f623ef4499943c80773f1c497903a8073025c312865505be0b8c14680391f7a40c4568829f00be3be44ab86f31e2500e604b8625028e195c1468173091600ec7c48eed007206240c98fe11e3500ee16f829f12ae19542fa828d00be0f4c216844b00763c4c76d403b8caa195c16f805f043e0774012829f12ae0f4c2168147051a182c2448fe11e263b4401d80770d621b743a2898d1dfd122632a82df12ae0f4c216828d0312067401c8ee309121d849d8824d1fbd1226305874509123bfc22881bd06d1122e32b8f771f623b7c01c818903263c3c141c05d027105ce04b8655054e3ec402c8cc3012e0a9c7d88059028e195432b860b1f7205cc03b803b1e1e04e405683ca82e7114c32a86b10dba122421683ca812f189416f82e3051a182c1dc803f09160a0c1538fbd080a01dc9d886b10ec2025c3a68fb8812f0a9c03b86a7012e3ef41508fa5028e195c30586dd0e8a3f0c2348427085a19dc055848d02723c642ad8f0f1eae3f1c0b9901306a23eb2141c28d05c60b7c312848b007e0ee42fa860b089e0a0c77c8edf080a0a7c4ab80770d621b743a28eff1e0611c43a684251de91d362178af68507051c1468283080a2a62141c03f0e9a0a0c7de474d807e195c03b80390d5206240c9939b1fc22284792448b807e3ddc7c98ad1080a3b6c141c28311410da632a865705ca17d4a1894bb011a0da41594283a7721ada0a3c48b005e0b7c319863b028e043417186570ca60f0419b823b0b4a043c3a68655204a00c400e860b0c4a16dc141803d04a6281c1e88783080a2a4a3c1cf650eae3d0a141c6551e6a3d5c7de8fb50d8611541ff899f0db23ec436e87830505281e32b825327222ac2245c74d01d6039c0a5c6251f25051e3a680710296051c0b0414b8cae0b7c32982e3140e0b7c32b8655204a1d345268023005250c40a58a85006200743058ae91f7a114432a86330ca618e41e88fb1080a260435886dd0912122c217855b1f721464234846709ed2ba616f86550e9a293401180292862052c5428031003a2ba41e886550ca6186c2f18af30d4e45ec35c898107fe3f442db902a95e7194c32a85e30b4a11445798b929563195432986571b5e2ac40fa8bd29727169481d8fe3133e16dc8234af3a6563ff2574ca4d004600a4a18814b1533186c82c4a9387f64102542c0eb01ce3e4a0a5c023005218cc329863908760dd4249814b0a3129363a6807105be0b8c5264a4f8ca6124c71f4a4d8cae194c5038166938315b4248474d85be0074172868b1395140e3298657149a1d3427d850317dd1d3652686530cae27043a64a4d8caa194c526874d09fe39cc0fa8ae8949b195432984fb0a063e824a5c6330c76194c32b894a943f194c32b90531f361242505c6330c760cda503c1490781272e30d8ecc938313fc60b49bf9e3e3b447878f251e42115402180e50866027c5798488937b014c34549879e023bdc1594957806600847df494b866e0f02499c059281124be32a83cb00be22ea490c3a707a1004e9d5889300260f7248dc36703760d82485c52d0a6225c2483c11b02fd240e5269355153123363318d9491770f441d3844a90bf14d429b8dc4900f0cfc403485b90b60cfc45d47f58fea217a3f0c9070a521f8241ac1331e0d20c6418833f1069216619f8858917f3cf43f44845867e2332420c84109fe142449048419206140c48547f99296246a3fac33f117d049609291508333023404781990fea255c79788408fdb023404781990ff2211478e47e5920e1f94299852d0fc23cdc3f649078a6214ac79e8f37125d23e62fc91a886d3006c0158369043d23d647c89070a5223d23f8c9330a561fc21b4c2df04410d960688091011e0da41c1836486d30244047898706d122362fb888c91bb20ac43b833d11b9267649f85251265261e06888b10701257e064883a91630c1c89a48a3a80a481a413c1ad020e2702405c091011e) (q (ReplayFast.packedGroup 6 0x90425f8faf00e90cb606e80f920ca43c44cd90f5034e00f404480cf1da63b443d990ff138208ec11f824100ea1d3c35382bf1e2243ec0a18325065a12fca0547b3a1e203e483280fd2206037406780cd07fe1c6c267917b097e441c35886dd22121ecc30594230aad270601980cf07dd025e7698ed108a6115422b910121fe441c04b80c29337069c4cd44f1897e133c27849bf835643c227ac45709e9261e0e1855892af100c551494b8cf24054879492f84824a8434590f3004224bc12290f4925f16dc75183ee892301a407c80da806f01c40b080bb02a203f488180dd019e223c3d890ff28e60ffca0286b11fbe45ec03b8241049a43cc01b90f50b421242447c0fd220643c406e80cf019a43f47638981080a1ac436e84870ab6159c2a89106910306a415d87128b630ca41978ed31da23e12116c089057e4e0205dc5b102d616c483280bb018a11440a888812206115422990ff220244243d880c321fa16942e1898121ea1a9c126932b045922062d89065017603142288151029a1d5487f845d1dd2441a3aaced31da21ec476b83ed21fa16943378895007e0ca487a824d0ea916c60ae85b090eb0ae415e90f9298243da40bc4651dd116c640b85b12205205e0a8845508a643fc388d101221216cc06145b18b6218e607d816a8b6305ac0a8814d00d611448cb90ff08b2511488043ab87563ac21e0c06d1da63b44800807521e600dc0ee803f006a0eac87e42d580ce114c04580ef0b620fdc1fe90fd220a014c45590f90eae18e438986e50e221b24241838f05ae0b54124824f051a43d487985a1078118e60d3815d21d916c6077806708a6022c31c90f90eae16c49c08781834e069487690ef0342482a3a6c32b21e918e631c910711563b1c87e80f904d203bc1d184530f020f7c9bf8761090e1d342ad860b05ee442480983968f0311d420788ab08923b1c07c82690b4a4a843458aa321e6007c122823b21e918e64558ec701de114c2b384870ec24dfc31c45b1a6fe21e43c085b1220d1e063ab845307464dfc1ef85a510f212fc9dd80690f0206a40d381a521f643b4877808f1d2e0cac87a90150492089c362910921e6075487b87b30fba0144133888f06be2c4495647818eae114c9bf8879097e03bc033808b0e261b943c090f325421b2406680cf0f07156c2a847818eae019c045845301de1c4c38883a326fe0f7c2d2838f049e0b5c3b9d1090c161eca3a2c08b07ee43f445590f90eae43c4077845500ce06ac38987448eaf0adc15c90f721ea44240f0826122311d16878856703560fdc87e88ab21f203bc37947398572115403380f108e211ac8839101011643c40d585670e261bce37286c9871e074231cc8790b63133c26190ed0b5b05748824503851e43da278c15721d9139e74d80cf006616dc1f744e383ba096411d44d3a1fa098497f44b981d601e2248c1dd2739123612e8fbb0d150da60d181ab034e441c1b490ec891708b43a8932b000650ca206c40d21d9122687781a110e9108e7698ed10d010f660d290f08783096415143b5810e06fc03583b520ca057488290f107fa0fe40d2910321fa03ec33c92ff08c622aca5d90f30482098487c90f7051e43d415c80ed1f1e250c1ec8710876b06fc20083ff220a440c1b4c4df05cb118c77441fb8b6216b20e5c0a10341062e0c590d107fe492a0c5c3f707f643820aace891841051e566836f1505027e625836f1871025e27184e703c502065ec8cc080b33ef47d884371dbd01360aa867109e1011e0239169086a440a023c437085e4402021c0eb0f021d3201cc039008e010c75040478ca6195c16f82e30782013402186530cae0b7c171804700b2122478580811f2d0166245804785be013402181470c6618ec2fa815d1e620cdc19a84910eee3ddc78582b303423b647a9818b0d861b24023404d85be0b946794043891a01340b082e305be00e4026848d1d3218947608de5012e01b40a386330c760b942fa8335008616dc02c8986808718cc31d848d05c60b7c01c804d1bca0cd474c86251d82025c036814705ca17d402c8987046e010c02d89b88087025c17182df007201346f285f51d26189476080ef091a3a641da806d051a3a9415980430972070c1b484691d7a4134219835f013e1dcc74e4059834e03bc32b808d00b2065c0c48e9d0d864d4c3748ecd03961f742b38ec8809b0ed40af82df05c6194c32b83c105be025c24882e3076a123431284f900da051c319863b0ca6195c17285f5051a182c19a836b0d16007c0268053047616dc0fd84230566068476c84b90a72070c1b4846909a6062ca0987c7061d134e78d83f7137d12e632986391bfd124602882ee891b0ed401c815d13950ed63128579012e01b41da848d0ca612e2246c57905be0b8c6f28a1f029a0da4238905e876b0ed4245c2df05ca33cc0b243b5876a05a2177c6550cae077410f40818102124204bc6550c6e18cc31d865305be0b94171809700d60bbc6f2814d02a20da406983b506664e24249857508da1f74a0e43b580d60b8c16f80391bca05341b481510ca6195c7628489149e270476042ef812e01ac329865705be0b8c0ac815d09120bbc79483c1092205340a8856d06d2293c79242ef812e0b8c16f815d091204ec319863b0ca6195c1e0849106660dac1da862505dd0ed63298657076a) (ReplayFast.packedGroup 6 0x67e1c584c48007031c88182e5033e43c40019065068e43ec0df90ed0386441c2b381bb1d6e43bc00f90f50d86131436b838f16ca43e421890f303ae09141154347818e440c172819f000641941a390f1003e43d403281a305821b3c369824321da0704883856709a70e2c0e84243803e43d4063910305ca0d1c0d182c101d243fc1218751097e090452a4347818e440c17280e921fe007c87a80d90116021c05e910121de0eb40dc81bb21da43ec12184bf07d9000e063910305ca134c0438003001643bc0dc81bb21da43ec1a388a889a743c4063910305ca03a487f801f21ea036488485b30aa643f426982c1057243ec87c81c3272e441c4c080470ace1eaa269c0c722060b940cf801f21ea068ca5942e581de43c20cfc5a521e203a487f80c72206007c87a80d907de0fcc66483a5097e4404224808b1d8e053c876880921f606ec0e190ef220e14846bc40e9803e43d407490ed037e43ec16080c7220643c4077819f20ca0ffc22a84d305ca4422269c24d0d190b96063910301d243b487880ef037243bc04381a3003e43d403281bf21f60b040e09107033e41941ff84f50c1603643cb419f81d243b40ae819e853f0fdc3eb419f818e440c07490ed21e207048838567220a15dc1fe84c3029e3642074c0c72206115400f90f5034643c407780e9099e441c0e181bd21f643bc75b82c1139503a6063910321e203bc22a80e921f606ec877938b003e43d415c90f901d243ec063910321e21154077871b20ca007c87a843121e6091417240e9818e440c878845501de1c6c83280e9220a0334950819f21e503a687884c7018e440c1fe845501de15b41b386d90dba1b8424385330a1d031e074906521e2007c87a8ed31da20a7c87c82b901da031a14fc0cd04d2189417992871fad031e06391070c3a134c043800b21de06e4876873d053d031e06381c121d9031e0de90ef038643ec00f90f5018e1cf6401873c8c3b117430e90fe8e7b007c87a80e912964192269c0e920ca19e4879801f21ea01940d1872d16ca007c80a90f4853f068c0fc40e981d243ec0df81bb21da43bc14f92b50d850a7e07490fb0386441c0dd90f101ce134c87f861d21de021c00f90f500ca068c35686b921e60a7c367461d88b6442430e9100853f007c87a82bd05720a7a269c0e921f606ec877808721e2039c0e19107037e43b475b801f21ea068c22e84cf1f9e284c35592b521f20af435690f70d72079c87940e9803e43d40d180d9019a0b0426990ed03720704877910721e2021c07380e921f218941c5873d0dca07442ad84a28e7b007c87a806503463b94389910108ba442487f861d875a262a074d0f101ce007c87a81a301b20334125838d01d207442ad84a30c324422074c4d321da43c407381b921de021c0e09107003e43d4160806503461b9436987130e7a11742d280e921fd134e00f90f50582068c87880e70d210a7e87b90f903cf0a7c3a441cf83ce0a2a074c45b0f79007e00f81a3039e43e412e90650f1228cc07490fb220e1ab436990f101ce0e2c0e884d30ab6440c517861d221128be06c80cd0945073e0e78a0781da43c23c4c01f037e281c87641cf839e140e1c790f0839f073c38a93b1145d073e0e7801f149e140c87f825b21e616dc31a90f7056e29fa281ca851e22007c527878921f60aec168825b051a140c8794789834606fc0dd81c321da3adc3c49106950b1a9c517c0e920ca098400f40e9803e097c12d90f921e603a480041cf829a43b4503801f839e007c88444e789ce16dc11d401fa232033400f868b145d2a0e01e90f294ab03640668fe70d15073e0e79108949f29545274a5b8db250141f14a55933609040668e9e949f41944cd8ee70835293695b814294670704517c9c121d9073e0a681ce943f133c1f14a0784c227024e5c08726bd270609d8160910f1ec487e4631837e055a20dc25321e505d60ba85370835134e075945686db090423a826104be096c2da906521f228bc879803d06da43fc1ff84b90d5a1b4c303847121e2441c0d5848d871e50521b6c5b508de180a172d0f101de01a417285a522120b54880836d01f243e415c838f202a134c37c436d88d6024c3ee80db220e06ec26790ef010e18c415c939721f10b960eb90f1034e01a411586f9256a134c0a181f9071e133c75b90f9220e023c88480f90fb9067e172910300ce43c40d3845501de0db487a838b09a6067c9a986e90919067e87881a700ce050c0fc84cf00163adc88386cf011e06f415d90f9221203e40cf44d3a1e203bc0d386d3091b15ac0e8436d83ae091416082270df24eec95a9381001607e2172d0f1034e0db487a81d7048a0b0411388870df243bc95a8143097e133c88381bd05c90db61b684d28393074429881c886db03ec878838b06d607b409d83b9091a2d8c587826106da43e41c9824f1382168c2fc8a330a073df428149c1a1f2093c0f68903055a3c044cdc5b52211208612e8392891b123487c8393049e098453247bd99924402121c1b300c600349c093ab277600440bb400d8016003441041db8112076c1218fab21e6090412587bd20c91ece0d381a90e9f43b413bc32b21f5091e1958157022e4d8a114c1d9057a091c114407984ee01e2196c0f920ca00f487880fd220603740d3899b21ea0cb42298455012e440487f823b0186)))) (q (q (ReplayFast.packedGroup 6 0x45487680bd020243c40d393aa823b0464883811b022a43b408e84bf022a43b405e810126be046488380230052000c045910108d2439c06d411f84823f7a08ec1a721e1046e01180290006037417280db08c6440a08cd109022a43b40da800721fe133c05e81010b8a4eac074c03101161a4a03bc45d0d550036006910900ee43d408a90ed035a02f401480030b8a03a4248869120c903a6884811521da06b4043800721fe018c05e845108d611c42328f092202441c88194050746133c1d083dc801b43e4503807721ea003400390ff022a43b401180290006114422a80db220603ec832873b21e101de017899b00ee281c15f90f880ef021c08a90ed035a02f4031816d133601dc36792b5020207e203bc00721fe04540118029005e000c228845d220e08fc06d830b023e12bc873400d822a43b404381ad020202f49af4007800e11b4883811521da11440da846122060b9408080bd08ce4404045935e800f000c0039103001a0474832400d801a43e4503803107de16941f680bd02824ad48bb80e8801b001c8818029000610ea003c03107de16941f680bd05ca003488384db220a031c832811b0282102487c86d7256a04645b286ad21ea01dc0038176823700c41f6800d220e136c88280bd02821b5c95a8b6508121ab40bc817521e90036172803107de16941f684af097e045487680bd02023b4c76881b508ae4eac043800d21de43d408d85ba82f3281c4c088b321f90466014802f000604643a14175849615240038226828304548768101097e050208cd1090b860c3208ad10902ea046408b80311da63b4430485a50b7243fc08a8b25220104560d780290046000c0ba80db01ba05e487d81c721ea045487780bd08b207ec88383d900ca021c396801516ca0ed20fdc08703621d420d7d109022e04640ba8ed31da2071c87a81fb0c0e186c12490f882eb071c87a8065022a43bc04380bd020211440d7827502ea43fa13ac46f221105d6884847108d6441c88081b10a420e8c3678f090d1e09d40ba41af8b8a44220bcc11521de045c080802f06d644241ba868f02f211c423585bd220d05e601886df02f226348804179822a43bc0d7811706ea1a3c1b58101005e0d8c87b83510a3e05e236fc11521de00c408b83750d1e0dac080802f220e2c942ded1011d960d442de46938dfa44021bad1090b8a045487781af038e43d403280870232045c05e80311da63b443678693220e0dd422a845321fe440427485b901850dd601881170232442408a90ef035e021c05e81c721ea01942e286cf0052008c001845101b61a4c88387170df20dac017910306ea03ec87890f920ca0e3412582d70c16181c2d289430b791a4e7698ed108ba43fc2dc887a8b8b008c014800301ba0b9406d8465220516f687b836386c60a2a0e3c149038d16ee2de85c50ca1071e7688ed30232045c017823f038e44221afcee721e50afe12f823a823b008c01480fb271902f68848101023a1194237847108d6440c87f910722020e8405e90ed099e3f3c95b8878817b00bc05e835f047e3b4c768811502320cbc19590fb1f4e0afa1d0c3ff0e8a41921afc5b50179047605e8023005200bc00180db023a0a2c87b82b721f216d4186c60305d608ea08ec029004602f4018801d1da63b44186811d0c12071e2dd81c6823b00c41a680bd0202000c08c811d095e43b459290ef220218242d285c321fe1cfc2ac9106817b008c014802f000643d415c82bd221243e487b80bd01b60a14a188ea6817b43d415e90f7005e0a2c884846b220211bc87f83a308e2441c011871b22060af487b82b921f20b0487d80bf017a0404018801d00520d34186835f21de148476586df0dc609d41d090fd201643cc0eb8693007a22ac832471ba212000c23288748dfb11ac59246eb80c601943a690ec857f0afc87b46e18a62074235fc7912209152612587ea885711bc0018491003610aa287c0fd04d2000c034895f27aa442227ac0e700ed002637e932b280a1a9c1ef800900f5127e234849088ef186c88443af8b4a43c416a910100d20ebc7cc9108875f11a4049800301b5090ea5d90f6833f224c1ee40c780d2000c23680c7074a0eb4023819f04860592023c021085643e43ab90f101da0eb4880808b074a43f41d7803100063b448818449008e114c23b91050ada100c24388e10eba1c4c44081a7034a43ec87690ef0f4213a40ab92b1243511de1a38e94848713a48cb419f8ade127ca1f86be81d316dc87a40c7868e4d7200fc98b2211000e0d1801f21ea031c88182e5000643c407491070382070c0de90ed21f643bc75b82c1010e4d7c23b819e81d3031c88190f10ace115c172801f21ea01940d180e921da06fc0dc90fb21de0b0404386cf0da6134a074c0c72206115c27a906521e20b9407490ff003e43d406c850f037643ec16082430b4a0fcc66484bf2202022c734450f803e43d427a90650a1e0ae487c843121e6075c87780c7220643c42b3845701d243fc0d180d90d86091436b86d916ca1bac11585a507e6332425f91010a421522287d0ef010e3adc063910308ae0b940d1935e89eb000c063910301d243fc06c840521fa154c1a3c5b32211000e06391030006114c8808457220e03a487f834727ba44121a3c0c72206000c22b9107038643ec0e090ed21e206f475b82e50ada) (q (ReplayFast.packedGroup 6 0x2248838009001e43d415c8a0700164194125808b00f643ec02390ff00de00343ee4089808e43fc03780030111022e02390ff00de001c00180bb02ae13a4883808988ae116c88193572201020e4df9106808f031c00790f500164194004824b0572115450383ff0d1a169488483d7022a1822007c0c71336022487f80090006003c11d808b1ee1003e04490ff00123b9c879800b20ca094401e80470d5e4c9c8848a0706da182c00790f7010618d2007c2b7001d020e00482c30016419404190f0811344242db800308de0222004c00b20ca43e4004817521ea16dc05e41758016419412690f900f205dc0ba800900de000c06d8347104505de87c8275001105d60a0910321f20024037807900164194001826504be43cc87a81750d4e4cac11490f7221211bca5d41758016419417286b8827f4a1c250400988ee00243029108823b08b49dd8f8082373bdc80e85c9150d002603c90ff0012002c8328ed30236047417986211676094c12690f321ea086c2e48ef6823b002c83284230552106a08dc07921fe002400590651da63b440a09103221220b4235910128e650143588047007a209487940098482099412f90f321ea0024884404787fe12e2004c00b20ca002488182e507fe011a044c06f01b600b41f740798b4a503488440479ffa00f403c4015848e43ea007c28f05a5002e878801521da018c0d3814122060b94007824104d2098413390f921ea43cc3ab838f202a1be49dd8b65256a1b4c38a81f901120b5c005847b0e59003e0a0910305ca43c400a90ed034e018c08d90f90eae442400790ff0b66262c66480472202441c77285670de5003e00a90ed000e003c2679107023a021c87781a11e31047608d90f90eae0054876806321e2069c0a0910305ca115438986e5001e133c88384bf22120b54880846b00061e0c364400fa1e20054876814122060b9408d90f90eae1154734811b21f21d5c00a90ed0282440c22a90f1034e0b94449800b001e04fc1f293530dd20ebc2469106802711540d383fd098e04740078012823b0ff408e411b92be44240a0910321e2000c215811b21fe0b548804015802a031e0a091028113281c3644015a1e21e04001801521f209a44af8175018e43c488082d521fe1384044910482eb442408dc46b0921031e0ae9105018e050487f910302360ff40ba91070aee130c6c841758006050488180c721fe43c416a910102ea005487c8093093d05d687881ab034a1224883414180124422063c00302ba44148788069018e1a5488381ab0112440c23091968113440423a801521f209a445580f921fa1124763892f12ad005608d8757058643c41728475000e000c00a90ff071e057406381d1220e15dc372845701121a540ab91011dca1bac1c988c6811343c47688ed3071e074437287570586054427584e501121c4c03290f504c23e42044c089010e232c87b90ef15160e4a00ac01507fa16b200ac015023743c42b685ac802b43c41c782d52202001c00a90fd00d2014c61981d50eae05049dd815d02360ce487a414185ca1ba40e8401582ba0fdc87882d5220211543ab82e5220a15b41c7814103a243d43768249264e005416b91090b4a182c80b4141a1e20b5488083f7023504760d384c7033d046e878838f058609840498069000e3b4c768811b049e43cc0ee8051006a0ecc4238fed02c9046e1cd8a8c823311541fb877e822b43fc87a87392211022e884846b220211c488383a10746022c0ea806705ca11440038003044a07740f090f321ee0adc14789bf0e5a4e04683870526fe09ec1ee83df0bd213c426684c9099e1e4c876834f04ed02f613a8097000602f2041d0f9012208c411a838f04aa281c08a90fb0576020c144828d21b60d7a041c7b3140e001c1a6830706e61cd404193b126b20f0419790ec822b01c41958160812f025c12f823c812f3bdc879803d21e203f4881806101ba1ecc129807504be4ec411d8f01012e43dc116832d0e9d040601e84f521e103a61258a070ed9007e1d2801e808743f401f840904961dcc02187bc80f743b40d9840c8013002487c861908ca000c03d80c9019603ec878906501d243d4080873b21da045487b81190356441c26f8816823309541c78a07023243f401f897f03ca1ab436986e082330ae4503887d21e6077c12a800700be30cc01a9101074a43fc22c879709150456004807b21e203ec83284650c3203a487a8101001243e412a838f140e1b1437c86d306d20722080c63900f743e430c8465000601ec9db80db012243dc08080e921e9040612491050c32119408a8503020104563cb89428203092415c8a0727764cac38a86a705a20a3c879867920ca3f7c203840121fa43fc1d2898a80f7186423284a321f215bc88390f10c3a06ac07490f50f2e01ea074c5b50c0501ee5038003057209240ed848b21ee4194048806901b5002630c84651da63b4407e897b0b4a143c2da85b320ca43d487f84a109460024882856f220e43c430e80e7133e10fc87e4009849a10047e590fd0872440422c83a307be0024a0289430d6243dc03d81e7150502f612f8f70804703f49ea400d800e00ac00d802d0126440422c90ff0b663e72003c0030052008c018800721fe003487780bd08a2117422c8455220e44048818425092e25a205ec119220e4424074811b023a) (ReplayFast.packedGroup 6 0x134e14f84d1946a22821aec1bb06ba241a22fc45f1ce9133629e853b1b3511ee23d92a8899301a402793da897307cc0fa8b0c896b14dc29989d6831f07dc4804105a5de14d44f740e38082038c1488105031e1b3202fc05f03ba087c6b884ab85fe1ed224fc0fd094512362258fe9088d122e27c8164809b153402644898062008409c447ba6ba192a0ecc1d903ae47ea23bc0df1e4d11ae46485350a5a273a233cd2b17b9116e547833f14a10ab612f904d055911666208c74887f0cfc6b0443d9ad23a1c60e409f813e32d2215cd1d179e0cfc6d7442586de1bd20e7c6430c76073a211cb9f0a1a2e5208bc1170c61073e324864f039d106e255854109a1103632d8c96880f15fc25b43ef9aea39b2147c661051d0f7622e8a1e802703bc00943d98cf6361a0bdc59502f505f62ca817c828318dc0a0429f88aa0a7a021c55b00850f062f99298876b144ca1a43af848a3ffa1b6c67306d90e862fa8762870702147e2437583724c3a1b9c311148d0db632d84b486d3363c6d1853f1b390d8e34a8ff308950d7ea238ca28317190480f407b80f6062c20083fd07f2433a03dc07b06be101c20190d686bf491420490ca80f701ec92341418c7e19343228140869f0b940c1434d85ce0e6a0fdc5f505c607ec3b14347a54e118c06685568673501408c432f812a49e2196c47526110c6626e8bea861b33ec1cb42e58bf63dba16bc66725a10b562be8c2e80f701ec92b42d38bf20b6c95c42d1879650b41e842c18b323ce413b42bf95e22a6c52e8343177d0aae5d38c51067e32f207fc0ff14190a3e2c285a8851315f48d2891d1f6d09ee1558f6684ef0bec18c427583760e0a128caf92575092e1b5853916f5091e1bb8307168903a60a892fd01d24a549974243a5b6212c09a82a2847f28e45b585db16d108b60fb87870e3e18b42cc41fb8436087c2fa940683cf079c0e181fb27a108a631d944a83f7070c238822903f61562114c617245d07ee28993fe83cf070c0ce901308e21564047860515524a720f1c1a703c9025e234809683c3433c21990cc838f3d1c8c641af835e071c55d41db912a0fb20e4c1a70f3d071e77581af07762ab20d7d0091dd506b622d8eba8357067402a819a8353044c871419f90420cc20c0c54b0aee118427741798a0a0f6c99492e282ef0bfc4fb936c82eb043c0c04141912a0fc2094c33f1831047e6ba8e80823b00cc1444115a84a1662080c14d060e454a07fc753109502f617f81350641010e32f865d0cb6196449c8e5b1c6a3294732893b008630340a8851306822b7c11a928509e6512c1f4929500fe05a2021c65b0cb224e432f8e35194a1974732893b0086054428980c7046a08dc42580bd095a0fa427940bd817a03a602d805102cd02f601a812d2739010e32d893b0cba3994652865f1c6a24e432c8589017a30340a8851301d20fa44258217008503a617f84f30c8e04a442540c785fe512a05ec65b06822b7c32d865d0b9a399205dc5fb0569025e1d38b24811719043278334811319547ac408387b616aa03dc18b080a436203cc5f50bf61282030d3b30001011e2be89648087081c50640378772103c9b4401f85b60e6a00ad2cb02c1003e0e18556801b4d2c99a400b8bf640ca004c43d26e5001e077883c8007000c876800b1381000e001800b001e001c6878009001a03f48818003097e002c83283ff08aa21e41f19109220216949cb400f82d6138487f40078012003407e91030006037400590651da63b44353800f21ea025c3368007220a138426c90ff03c60ffc00a811f04710056004800d01fa440c8788003000e441426f91070ace003c87a86e501ba0cac3d984d321f5001e001800900164194006800f21ea025c33686a701fa440c06e80cb0192001c7698ed1081204044c090f321fa40740ee83290755003e353800b20ca0934004800d01fa440c00180dd001641943c8910509c243fc1ff8fde8007000c006c0090016050407f4003801a43fc003800302ae02ec00480dd0016419407e910307fe003c87d832b21ea09347ef86a7265601e43b2400f8012003487f80070006055c05d80dd0016419400790f5058221f487980150b4a442430d8265003e223c80b9100803f16842f04015801203740059065058221f487990f1035201844cf90fd1eda047487b400f8012002c83280070006055c04b85a5006e44042d89108801b001c001815701760024067800b20ca1ec400680ff111e1c42006c0070006055c00480dd019e032c00590651da63b4407e875521f21b0476b88750576163c337801521e9002602390ff0112002423680828013011c87f806f0012003c87a800b20ca092c001800d0d4e4cac3628242801b00340a09103008e43fc00590650012003c87a824b00f6221a006c1412206011c87f806f00164194004800f21ea092c5038003297643dc00685a512864cac353801f09c21afa00fc003008e43fc037808921da06b4877808f01b5003604481412206011c87f800b20ca002400790f5001a43b40da910709b644142a98042801b0504881800d008e43fc00790f50012281c005906509c213a488291070812158c66480e922021d84243801f1d8d022604490f70122011c87f806f0006036c023827521fd02260068009001e43d400590650496281c419407b807e101425c400da212))) (q (ReplayFast.packedGroup 6 0x2fc76e4045a3ae032427c856301ba033c066804500be15e42a8405f89f215dc93484c308ba364448f83f91cd2463a022c55b0aca1544934400784b2014434580fb24b609643bb9147000616ec8cc91d500c6021400184f900a209643bb81dd047210c434584e30cde16bc033804101f6037417781a70ada03142d884e72492021c8b3804502220e3c26288d7020e1b9c37291af2736001c04e850f24c1000e001805f02be497a02fc00304b21ddc8a3800323aa0304001805f00a209643bb81dd047210c4271866f00ce459c062c5ad0d650306001805f04b2014434580fb08621ddc913914324ae47440af916313760a341488f7d2425000e12c80510d16138c0ee82390eee10c407d866f00ce000c8a4825900a2138c0ee82390eee10c4337806700be000c12c80510d1603ec218922d04b2014434580fb0eee071c14682911efa4862033c2ef03ba1684151821f09e212aa001c05f04b2138c2d2877700ce030408c874b256a000c0af914a8007000c09e912a8183019c12c87772281019e0ee82590eee014411c84310d16037427185a50082017c0338455019216bc33780cf019a0bbc04280bf018a057c0608f8b22aa040c9af81b3036a47048e693e309ae439a060c45500c6069c734871326be12fc26786e5020603048af40c588aa04ec03180690ac6472c0d38e690e26133c37292510183155c2ad838f11ad02fe08c80c10e8e16549cd82a3051a2282033c05100ce057c9184067a73a16540338003224a44e4194813c80cf115404280c12372456c0d3814a80bf014412c868b09c6077411c804100be019c2d280fb0eee02fc0af939d0b2a16848cf91152322030621b804507ee0e7c08c8741078902fe8d0806784b2014434581dd047203ec06e80cf019a1ddc904815902ba05442ac91d922da452c0428067032649ac921926708ae3e5202fc43100be46140ae922880bf09640ee82390eee017c1468fb31efa0c4496f80bf02b205749059165228a485407191ac817f443c148918080bf466412c84310eee48240ac815d18c645948a2923b23a6064c0f7404184b210c43bb804109c23df4146805f017e4664904815d24760aec91440bfa28e497c8ea89bb02be459a02fc4310082138412c80510d16138c03481dd047216bc7be82a5276a03ec066877705de03fc02f85cb017d017e0ee82ef09c20a349da80c5018216bc33785a5043e017c17f92df0ca21af492d92490806134a07fc04100a2096427181dd047203fc2e5939d02b2466207fc4310082138412c80510d16138c03481dd047216bc7be82a5276a03ec3bb82ef017f140c27c80c9060e152471f90e70aed01060ee8259047201047d984311efa16e405f815f25b502fe91882b72439010606280c100d2014412c868b09c603240ee82390b4a03ec2188777051a02fc9da82a5008205fc15d80ff038e072c8ec815f273a455c2d08103239e0ca40fc41cb84b21ddc028868b01f6077411c828d038e138c2d7866f0b4a032421882ef00d2072c0af811124860e3c19283b30756140c22492530b1e0ddc1fb8d1283974e742d081cb137604f48a0832986721b620e5c00322c2134408c41c7a4ce475c8a4815f137645aa07fc0c50182131c0a186d9280a0f8c7d183e507fa493c1ce85a101fe087a0bfd22d237e170c1fe83668083014412c868b09c6077411c80fb086201048c3922d237e48240ac815d1f9a0544910939d24620e2c2e583fd0395010602882590d16138c0ee8239017e4ed414680c5018203ec2188777057601040bf81c7241205647e6815113a647149ce83fd071e172c0e5d1eb1a45071e0bf825900a21a2c27180c903ba08e42d7866f0b4a03ec06e877705de467c88a918907fa0c949f1816509920ecc1ce83a9233a071c1ef89b7232101060ae815f22e644548a6804103260e3c7f2417fa342482492140bf851a031406080bf04b2014434581dd0472033421887770b7217142de920902b20574194814906c245b40e591d9246248740bf8f05161117162e182b7243a44dc8db815f137645622e1d231227e46fc0af89bb22b916f621885bc8b730964028868b09c6169407d80cf086216e42dd85bda3060adc8c345bb89f20964028868b09c6077411c80fb019e03340ac8151273a172c2ac85771c7d16e606280c1098e050c36c940507ca0f8c1ce83a307fa2c9493144e1a4560adc90b44d389a6041c36184e10da249248a3939b1141134e8d791ab09a644721eec1b5099e29341ee4435a286495421a92448767024c32883b3099116c62d485ad0026494c21b914a8b5b492421b91468b53473c21b912a8b1f494c21792648adf4a0c0ba456781a2202c1c044c5871e13120c6c045031a3f922b1c67109e6192c323864f0a91154e16382cf1719103632f840c89d713ac4ff45499602446a273c4e7237d021e7cf90490026416a03bc08700ed14865368c950686311228fcc43068629aa269c4c709a50cd633782ff0669143e0c48f188a07413415844f592d626841a189b289e319f49da82b0838f3d1c0e39111086e466a1efc6b70d764dfc36e83df090e46542b6917089d7278c29b8dc889c313840fc44e7802648aa272caf5148a0b2c54f436786ce13862638a5a89bf094c4bf406180c2012a26ecfe10506168a24dc49b0c4d136e9e99089034e41da26cc26109cd) (q (ReplayFast.packedGroup 6 0x144c1cf46358a6a14cc4f6462d8a6a14b44bb4275960609d4960461d8a5a3d6a30bcc45067e2e6a2f7c5050a1637ca0d9c657199e04cc7248649036517a6562853512f1170e2e18c7c8bbf317c2858c7c8b8b31f429a89ac8b87149c64d45bd81e606822ddd42f287512be02b805b0341054e25781528a7b14f46f085331c1d16e62dc8e130a5e37222dcc52d1bc50e961d280188b63149c2998dd88b5f0e5c2b981cd0af116b655a853712e116a6299896e8b270334179458f81fa0bca2c5cae70a5a2b22020c50d008115de0a681608adb074c2ba45658ce6483a1bec14d06fa0cc2269c37b09a5158e1bd839682a719c40a9451b8a362cba23dc58b08f515466f985271c5d071e33d81c68a9314cc4f4453d8a5a14bc6e245158b2646f2287c33f17f11426700852b13f1140e00e80b288bf117c72844f18a663832273cc0f06822b82271c16502d2013c94944e18a5a14cc55c44d99002295a26bcaef06823082269c14d066113466c984ff1b05133e293852d19f1132e29b852913e913261838377247e4bda21fc43f182905de3378235098a195c05e8176898f14d42938a0e898b0c2c8e144c3a0ae2fda25ad307133112ae6b58c20892f048413b40bd841e02f2243c9270a6a286a22ecd67067e306a22bcc3f0686299a217c4950176002c8868676854b2e2c18092bb0406083c32b867b035204b415243e3895a0a92177cbc70a4e2f2a0c5c18b05dd06ce18283e282ff05fc29a81b282ff05fc4eb43e598ae14b462e43e3834223f43e493cd01e60f7e4528574878b0da429e85411b210ece0998164875702b40ce43a984e61bfa1cfcf0d056f0adc2b9439d83360dd40b2436798b6315a186c30d13ad0d661ac8c3e86c350046c54359986231a219dc2e701b50b7616e80da80cf019c467842f086e41c219cc0b303410ca61338014864b06ec0cd430d93ba13fc4ec42ef896a35da00cc0190ac50aee00c854881d3006407442b780320c320d4c01903510aa600c8ca8854b00646a74177803205da011c01900450a8e00c8c52852f0064591429180324e1a12cc0191419087e00c8c3283df00643ff41e980324c8a0f0c019092d077600c929483b700643e041d380321f720e6c0190fed072e00c92c881b7006406d4035803200d20e3c8fd02f906d6172817a836714c46c041938d2a171a0c5c5350a6627520bfc5350a5a276a09ec4bb045904667eb8574820f14b46d541038a5a36a2071cb71178d035e5558bcc81ab04cc67f40cb8cae0bfc0ed40c58a4e14b46ce406f80de3472022c0451e6503062fd80ad05650116022878e810b362c19d8dae80df0cfc5e7406d825a01ae00c8f8680d3006409b8eee80cf0784836402787f6480a00cc01925aa040c43381e8804b3d546734019803201a401285270a6a1f9a012c7e30a56241200cc0d5004e412c27c806f0f7e1a843dc802500ce006416d82e91fa6048416188d300da217447189111072222430a822d00d611fc48686810bee23ca037cb670cea197c495406d8a66019c17488d30f721efc3c387670d4201bc25e862b094e165c47b892300da088a037c7bf0d421ee4299852700ce0b6c03783bf10ae08b441b406f858624c4307886a80db0b0c32a860f12a1006600c80d5004e3f4c090904b09f2009440a881310e6203c32f84a70cea1ee43b38107097a01a496283b9077e01b42d1881c804f032c01380d510c201bc44488ed018a0dac363891680df143428488e2804b0e6c03340198482234c00c802500de03044dc86810b3e02142f3406f80de0904469889d10e6035a065c513209501be1a0806f00d2038c1a0806f0482032c425406f80ce234c428806b0d020e6c09e85f90bea01ba042c8d30032009403680850439032e03388d3019600640128119167505761c283968297094c12691e082330e6c154811905e501b600c802500da086209ec24101961884179413b8be62cea06bc06b0d0101b64698019004a26e4442406b80da01ac505406f8996090406b806f00da18149e085de818303041268774816f074c05b81cc82333bec10e411187f64742081c517209503fe25384bc817702b405d40dd8bf21e2a062c06f00da01ac0c58b8680cf019c06e888900d214d43ec406980d601a4099816080cf019c06280dd20964bec08192df01fd040e34c8fd909f20d0c96f8103121e14d43f94103a5c61ee43c38103020f1f5429a8812820707b41088ce7121a14d43f740ff8ff614d448940e38fb214d444440dd81ba2174293886481bb019c062833f01ab244c2938934818b031444f904b0a2a145c4458819004d031606a806d00d60cc40c584cb15b60e02060c0690eea091405fc2492139021e2f382d70bc102162fa8b3a80cf21fc2f7806706b2190c66787de80cf01ac0348067163a2302033c8b700ce01b4035850510fe0cc446f836b25d9019e46d80670cd621fa033c8db1e82236c037806d00d61b6c0f4853910fe062c27b866880c710c40b0405f9622179a028ccc5160901163868296808339f49268e12802714b4a0b40079cfa1494735400389b2138c2da81dd00a2096411c868b09c619bc2d280fb01ba033c06680c908621ddc17780690082019c00184f90b76158c00380450026445405f9190802711541fe8013098e0f741f1937f0ec2017c2d4848680bf13e42ad85512252) (ReplayFast.packedGroup 6 0x4aec3248fdd02091d861cd87450e922b942f3859f0b42113c08247498bce084c3a4475984aa094c12691da8b1f163c1cd4747807a1d1a3a5c759215d026e122874b211a429c835809b21211d7683d908b213e428441390a2899b47741ff91de878b094c12691e286d30f141b484cd1b591d6685583f721591d5e36182fc8eab0c7c08b81608ea7290c0254077a0ea421c84790e521ba43ac07280768ea30934013c027080a0ffc9004027804e48123a7d06d20e60fdc837474ba0d642bc072874a8e9b42ec1fb90bc8e9741f484690ad00ee42ca3a2c73d26a102e61a587230daa4cac356897f00ea11dc05c911f202a44823a1c3fb2325074626d834b0e463c443a1874501c207423a3c03f22611d1683386c320d11d0e83c86c321111d0628e841707ee106239fc5350a4e285a39ec39b271e145c12884310da11cee23e8dea8e734ecc9f147359c3a2404713472d90964b6c17f820702b608ec19b471f944e14d4712471787360e5c2c98384808349340208d888d9f381c29589fe8b6316c480240438316010c38b86cf212e373c29589e08e2f14a429b8a05212e2842367c85f13d11afe3f088be8997132c36789de8b87280c2958e0a8a434cc44c240438cbe010c295852913c1147e28f89950a4e264a28fc5350a562f8a284c9750a4e25c227ac9c90a5634c2263c7870f363d9c9f78a3a8917131c28441638cba197c6a340f3891626c406ac48b01aa147c62740d58a42122c27a8cbb189e32bc0b180d5190203cc0bd8c91187613fc9cc452189164d14639451f974a0d0c3348a7689eb1d64245c48b0db1137e1c4860e8917126426f85130916058c099866927e1137e33981630b86148428f85350d7e13d44d1867502121efc37d84de8a3f058c29085c309161c7c58a87170a3e19d408493fd0f7231fc61a879b1e551c7e37f85ac8e3713d429a851e8e2f31dc2828c568b87058c24581330cd2066c0d08e971785122e2e1849902c6122c07986d88d1b321c29a89b481e7144c099868d01e605ec1ce468d81aa2d2a245c6d90b86058c29081331c92066c0f68e9709164a2a290c65f0ce61484084868c8e2b023406482f705611c4e048808d05651bfe7a886fe8dd714d437546ff84261bfa1bac6730091058e339945481e7144c09981a1033603cc0b18375171e015c0598c2726591c4629983bd1a291c163828d250a5e34ca382c52d0a6634a237fc5f72576193418283030b460f1c1e480348db71b6ca0c91ee8dfb1bf4285850517c11bf65e484ff178d1be666b850519d10c3633989f30a0a0c32379cdf90a0a3622376c533169917be3bb88ab056913462f784d08dd7149c4e646e581920bd2371c9d10a6a34d2370c5f711211b7e34c8b0303da508236ec677043e002a35dd355120607cc57d46b597ae4bb442989450c19192e9c98b608bdb2cc469b8f2b198d137e4d483a9135d01b6180806c88f7162423d41b3a5be06ca20dc6630835046e171811a86b71254a284327807a137a0e7c35b039d045e19381168bbf19f435a82b28adf039c5fa40ed81da220208dc265023513be35d8cb68753199484b410982120ea499286491ef10ea60848b2912e616b20dfc28b018104262e685d1021105de1df83bd19c5042608481bf02ee0422020c673008104260848c830a4e3282084c10902ee06fe980884a82ef0bfc337823506660cdc0df81770d320e020bbc66f046a0bfc199856725b6080c17f866f046a0ccc19b81bf262a4b7c0bb856f1bce0e020a2c3a91b3613fc6c6410986ce051408488e709dd042632584ef081a090408485050a1631da277c40d196a321c9e48cba875314142858dfc859b50dc73d42a59c3614b473a414586ce090424c82a509de0ea42ef865b021304244d88c81195e39240f6895c82132d9c3dc879b0cb64bb45eb809f028a17b4166928b059609cc08445df8dba321a1d4c4ef054a142c643865b0bbe30d458a8c8118860dbc1d444ef8a260a943ed8281072e00bc1c283e909dd1b762938ca4821719cc08546d98db214d429389aa8db331e429589a6854b202c15244cf8b761b6472a8273099d1b6636c827319d61494676449992fa126236dd4191c191b668f98e1083d3389c29a8a28805f07a40174233a4360e5a0f5c23303d513862708ac30a5e2ad2035ca79174d00be12c802f00d51b5e0e183848da70a9c685406d80da2e2a368c397203206fc0b44281841e3b820f5c28103d51b3e2958dbe8d7f269c27f89a88a931afc42f85488d9b264429a93108c6b18d44f589fc8c6b14d429b8dc689d718d4275410d82d604340b4445fa53e117a0dcc1b9032e0582364d3431b8614a4700468f8d1e1b22346c65d0d1913c66ea84f11bbd1b2698989f88d7f217c4fd46bd944a14d471146bb989a0cfc5d146b78a1e351a359c1c3072d1ac61ae81bb19960c7a09bd39f18e101a609b820f040601a2357d42b1ac9187630e92cc826f4aec191813703d113be0e181bf09dd01a60f48069063d1aae3558a030a6627c2355c5350a6e3732349d2e90a6a271a348c9a10a6a310a347c53513cd192e180864b0d3116b62d68c6b0a6e269a2d6c5350a6626922d4c5ad0a6a16a2243c927090e3832316c62d12162b0a346c65f191d19b687385748cd30844724464ba57e09d2298c53112d5190629a8527142918fe94683848c73))))) (q (q (q (ReplayFast.packedGroup 6 0x33920b3c02f05fe4b7c0b386991716080c0ba4167805e02f4300821109f20bfc0138657064219c45bf80c702a2059c2b38231003200d400088948643009c017821125be122c1b682fd03da47ac6cb814527da0dbc2b4416785fe04b40b38320860319cc71f416782921314001816685fb212c0174211805e4b7c017821105032e2c34c820305fe05d2108c0270ad20c0c9cc813b8b8614d409d420f88ea131a104c6410d9d07ae0f585350a562d5a0f5c9850a4e26220dfcf99093505d66f381bf02e904467e488bd080a04420dfc285123506ce2c881ea8277149c50c412f9ba214cc6fd40d581fa0bd2040c495089e2484246406da58e4062034c0b90ae500be0178081036601b40348081005e04cc28b839c80d301a409d802e80d301a4017813306523922034c02f0cae035433d880b06021a645c58069041e04bc1f140d58102035401741379c52149c73540d58266144c1ce4081805e4fd401780810689027e2be85a719be1662040c02f026e37040408033037e0474013837f099e4842040c027005e370406a808106b2176404f8033037e0bf41df8210837f08240df413b8cd2177209bc02706fe00bc09b832300960ce441a80690276009c06a837f0c020fa42e9808105010ce60178339068b20d40344339805e04dc19c85db004e0354040846f06fe0a041f48608867304dc19c846f0ba64b541f94339805e04cc0108973026e066c1a282e306710d161f485191d2e0eca191c093075a01a209bc02706fe0c8c025802f026e2cec1a2844522650d160178ccf0266193c3268f07076e01a2191d1f10bb600bc01380d500190b8e0678606853314d4515427589fa3862017c02f00db1a64405806d0066327c1808027050a09d2017c02f264a19247bc85ac8503146471f854f023e490212cc29905c63862017c3230bb60c8c9a8802706fe0a0432b82591e6e1f2424a85f3005e012c0798421148602049e5826284b3009c12c4323804e03cc19185d906090c8e9a88027068a0c8c28b825125a207b432c848b06960d7429a838327da1a321c1ca291202288a1aec7351e661e143c386f10f4a320c2f693ed0c950d2e208853505f90d162e98323804e0c6e07983058e7e38242958a0086071bac27a42fd990e310c1b78c3485c70eec1df8de885330ef41df8dca80ef49bc03b425981e604120ecc0cd05e9053e6af8e608297210448a894709f624a208fcd75023e0fbc29d8e4e804f052c0ec8ccf04b20c6c180830503b2009c0b0814f2419096672481d8849b133c14c85ba84231b6c267879d270507660ec9351004e144c57e41d987361f6c9a880270a2616ba0e5c67d0ea5046e058849e81c306940d3826f26160bf205cc463094102c606782f2813728842958e5e80b710141ff9222804f009c78b805a804f04cc01340779b6e35ec2408daa80b7009c099805a8087010c33a4063a7be2e4202ec05d07a1016e3aa8396804f026c0138f150646013c5968762804f026c596839b004e4aec32482110135009e1cd802725b60c7c1828063072d009e04d802702b618940ec85790c4238fc975402781360b8c013805b01722b940ec81690a320d6c0c540278136046c31080270d2a01f459d402781360b8c02d80b902362b94312861b0c420764188807b0a320e5c0ad80770162009a05cc5a1017101de0c28b3a804f009c2ad908105c64afc1c383830fb6093426d874f04b23f2407084510396070c03b40b180b6026c31281d90162178c2d0807b0e5a18f477d40e181c24be212cc2bd21710936013824d068a1df406f80e7224502c631282e30b9219bc05c80b100f5076604d81d925761924108839a84ab0954124824d21810956858825523f907661cd809b03b20c7c32482118c422cea0ecc09b0baa076439e805b01720e6c310862515ca113c4f241d99622026a0a5c39b086203e4191804f1105045e6cb8e4b21063892013c0270e9502e6a3083d081634b6c17f8a8702b60cda031c63100c5010e3df86fb0085026e04d80b1064604d475683e10d1502c678a809b8172076410892bb0c921a64425834b072e3f7404d834d070a4e8c0e18cfc8137084495d8303064604d442580b903b20e6c324864d1fba02243ed825901620e5c1ae81cf022e190c3278673070e195c7c885e505e6163c2d280cf084e16a41e287b10e72052c04d875c8297094c126814b22ea477426683dc878b0edc2d983c5216a0914852434b909619cc3b642118cda0d2c10880b90ce61ac41cd87490af11ac61a580b90ce619b471f85450d5b167c59d43458ea21ab41a2466d8696084c05c86730a320e6c10882f301fa19b2356c6d50d5a1ac483f93c70e851ac636a86ad0e321ba43918f1111ae1b0c45e93c7234d0d2e0ec80b883ff367c37941d98ce6177408485e683a3118424f40b98ec21d943a287470b2a17341cd824105024aec18182e704d2097c16d8285015e0e1c188834b0daa1ab438c86e90e4a1b2c95d869903b2156c1cb86b1022e074405c8477007a445c896912f0e06442a0ecce3f0a3218048fc90e903b200f40ff474787361d943a2876105b60a0417380af04be09a42ee8241070e0c441a586d50d5a1c64374884b2576193432186990eda156c1cb86b1022e18fc0e885c7017211dc3ad87468edb14643684765a6021d823b1cead0d151d863b087450bce) (q (ReplayFast.packedGroup 6 0x17740c9800b009b08d4289815120524acc942804d0701064e00f819282174b9c08584f28327064c100835d05be096c01780bb02f90806339800b06ba064c16f85fb0402073e0e782ae8403512c184863b0c9219c4262820b0402187c36e41cfa052073ca2542018ce200bc12d8267098a3f841e94193801605441ae85fb0ce616542ee823507664c82085c3eb01b5002e00f846b059a00bc339859506520df400582df085d002e2ca867308d60b342fd810b005e0ca41be8cff025602a405685dd0cde08d41548331040202ec00581930501080610081e10db90df61be80ad085a090414685190a8a4a1c77e83391d890df6134826701750cc61be814d1cb20cc2235c01f005e0ca41a587b90ece1e1c017832909ca11ac2cb8f670c560c6419f8317097a34e2272c59d08d713941df83bd259e11aa272c4e5067e1c4468944e5978a14cc5e3446b877e0ef469243b38c922cda1aec02f09610b3600f82cc86974c7c84a42cd805e0b32045c38101150b3628f833f060505f6235833f132d042e047802d243e4bc41e840a3804e0206040839b16220b6c03588e70315020636c810b01460e7c27c839701020d347b181bb02fa0572107c685094a083c3e540a38db2042c1cb839f06d613e416680a326321b1c0c542cd8db205ec08586d9073e144c27c839b05860e5c0ae8325038604842ba8475059a0d2c3dc84fb07050b3675f92aa85375044600410b82162cb41d9424d84e60a6a085c6d906ba068404a810b059a0e6c5b387b90e12060c161824c86bb04841ae839a859b32b416687b90cea14b427242cd8f0e0b342968f3316c207dc5f8435d8586042c1ae87b916ce4cfa1aec4fb267e2f5c1ae43b3873a14b41d944fb845a418a27bc3ed0d8211b42ba400ba51a008c8f8800a89eb18f42df40a9826202a2051d319092a17cc78682e926360e640e980a303cd139632d8c86837b06f408c44779ec611dc97a44db8a3e0d0402d424984923392265c23128950bf6265806905f9133e34984cd868616a2265c84b0b59126e68f8baf281e146a22dc06d0ae50dd62be87270e5649d46734191958e503c51b418b94fa0d045d5406993ca01a422d83410b5105de211839a80d302e434785ad165a116c00f9375072e0dac0bb84f907360b9c034417786ea1aac0c581f70cb62d9c4ae89590f720ef40bb872f045a06444ef445b8b5a212c36644278afa4de21d2c513078a2bf40a9807f0271020604083a487c336f45d04081868202021d2cb990a662e5a1bac5210a66260a0d9c2010365054e0188152855b096c15641798cbe05e20f7c09103de104a190c19d0342043c90d430d8df213fc66c40b981720c842e6830d08b50c861ba83e1074a02e45a5830d0ce60ca421384cb07ba0c821f0c0b9061a12c424d83751696132c18680b902c602e41f044cb82a2144c9738181094215e224dc37511d50e9624d80b916960c3432a8329074a109a24dcdc1093602e45a5830d0caa19cc02483a502c60f8633a87bf0d420f82263d1ff17d10e969e7851302a22bf40b28053260600b41d2437586ea126a22dd2970a66116a258c705067e468a1f0c3e10b62137c6934345a4ee0cfc1a2449b81720c3417e448189020d0c403448190aa0d04406447b9a920c620b1c65f0cba143c0b144278ce634ea17ec693067e1b3211dd29709fe434a05cc42709f20e6c11d8673009202e4339804111ce348205cc579017215ca12ec25d02d108ee4f28427073613e45a5847b028a08ec17481fe80d301a42bc423b884e2d2c27c839b08f6051411d85c903ff239c0ff423b85fa109c5a584f9073611ec524823b09a615e4947857288f7108c1348afc88ef140c7b9446f8d2e01f2213c39706d60f8205cc0fd0171108e0a883c50a262e040b443d382d60f4c0b044218cbe24b2208c5a906821b321f7c42900950f8e0af85bc86ef0ddc14543e1a5da1c1a1eec1510a2611ea1e2c51302a205921ddc4f915fa38fa1d9d3c317310ec65528505157d0e768498a708727108c1a08a710a1a299a1c7c573130e0e4a1c1d2d317d90d765f6852d18290d6629c92dc86972d9c65f4345a8ca14349d443399c7611da194d1eb067e1bf2191ce1f1bf20f6c6c4430d9c920c320a3c14715210c36425830c8643168c2f885e4861b009c339802f0e350bf62a485a911e213aa175ca3d0a5a28da088c11109c90b2619b815b25b504d6014802d096104462a98d730aa60442096c12d026a00d215dc52f0a5a2d1a108c0570da506fe560852d15ad04461648b38810329ac2998a6880b7142429585351581010e02d838f022100be01781bf01020844021405ba17e016c3a6428183c2112a021c28100860c12140d2df005d09661ed809e810b096404242118cd60bfc19b815b25ad06fe96d802e82cf4d3c70c404380862ca4017404380862424017410993c6132a021c1090ba200bc96f802f0502010a05ec01b02cd020612d884a8087042402185f3005e4b7c05e821104ae020417581be84af02bc07a81be842300bc101d2df26a1010e017804305fa080c32b8b7f018e054412b8003227a058428a8210808700bc96f804313c9084633882ff004e195c05e8b7f02a2159c96c82bb035200d41d884f68087010c6bf818b0a1614ac186404386da010c31a4167805a0f4490f41098212059a0bac901127a) (ReplayFast.packedGroup 6 0x360204fc0c5013e040c5aa8dfd020f07dc4a4410386e607dc673878524fe4f946c682951c4d027e6fc8323013e2d72062cdf51b0a387c7118077890614fc33192c2808f165400580470ba600bc29e85b917b609344a44047893a0f2c28c80768027004c012c5db0575004e15d92d5020e011c6e080250206004c1df80c48027004c6c08d331c1e37c470b82e3884e05fe37d872b02eb1f3c3d3825c80270ee400981751afa36340bf853f065a19da0bac0130a4a37bc1ed82e327c1040e0818046804b011c08382bb0cd600bc01283bf0a5a369c6c88bcd168236b4253866503ee05d417c8cd4804b011c083802f004a36045f2838f9c1e2d646f883db013f07dc332809e804b040c0178013071e35f46978be1004a2d521c7c2d5071e0a6a14ac295238d0e3e1b981f719ce1e143c3927f0f4a4f9493d84831b190dce59e937716c10b8e29f828882070b8c1df8102804b120c0fb802524f5041e2e9804700164cd41df810686c72ccc714404785764b540234315815a09ec23a83d4808f0aec02385d3005e0d8c296837310de1e143c3927f0f4a0c546d6825d1a350c5643787870f4a1e1493f83151a860974720431590de1e3438087850dde15f425384fd0cca109c34d84bd062a30621b9c5271ca50d8e15d80470ba600bc2968e3d1cee305461e84a70cca15f44378363096d03fe18b80fe86b3129c1ac43638f1a0c541aec70109790c3634a83630899011e18182e3008e34cc707886f0f0a1e1c93f87a504ba385a023c0470906507a023c04700250c0e2e982ba85c74ef470942bb8016003214ad3d70751097626f8ed480ef021471f8077249509368d181f705761bb45ac422d85c60bd210ec6890c1e36e203bc0771cfa1cec6db41fd9a02302c1268e6683d734046058e331cc60bec0fb81958cca335202dc5950bb9002e02d801b0056002c3398595032a08740f58f0d05fa3cdc2f341eb8b2a002c02d801b0056065410e884b03263c3402d419583d6002c02d801b005e0654786808f25ee00a433981fd02720f1408b8b3f0dfa0c341cd81f7058601120fec595003600ac01782211e1a0bf479b808f25ee00a409c8795078a1fb423a839b058618543d387bb16ce108433a41eb80b6002c0178595003600ac11080d30192024c046802d1e1a0bf41e884490fca128a0cac00b00b600bc0ca87f503d6142c0d441eb8fea20c42ca801b0056088404680911e1a0bf479b86e5052a144c10581a90cbe0efc1ae41a990b222e20cac05b005e05360a6852d0fe905364228868822b0d5c12e405b80b6009c0d484db00b60c0c08a84f90ae615e4231814d02a22bf40fe819e827713e415b411580b60c0c00581a902762d9c3dc81eb0a3e1e1c11681f708163ccc25d8109066e0b0c08a819513f90cde1cc894106d6078412ed29b0f8d04ee0d4813a82174a14085414d871e1564269814d04b90c0e9a881a980b6002c0d4833707360e7c1cb842309f20dac1bd83570aea14e43e3830286af03f406d849305e50c0e1818bf117fe29845ea83bf0cbe12e44ac430386820dcc5598acd15aa0efc1814337835206fc187c341053506fe0df85250a4e2b0a0d4c05b001606a41cd839f072e0d349ba82c309f20dac1bd8f7308ee02540f085750a721f1c180811516ee149c5b0411583ee0452180d33b17e1045614e81150e1618a481041a980b60c3c27c83010ce2054409e8afd02ca01fc0cf81a9105d0c3e99f865b00160a6c2dd81f725164e0a181c65f12b1016e02d800b0b2a0c0c0638243805e090a181c303252e0c3c2938a94861f0c0c94b833f0686149c52b430380b60bbc0c0c1510a260134973818085df0f4c16ad3bf26cd04f618484ca80b704f496f805b060508ee1a183b109fe2a9a02dc13d25be00bc02d413d827a434c11d800b252e197c33a87b90f0e0b5419b859d077e34b216ac00b0cbe0d0c33a87b90f0e4a5c69683bf0a4e13642ce413d80160ca409e81630cea1ee43c3876705de126c18782d517790c3e1d983bf061d0bbe194833f05de0cfc0b186750f6e1dbc3dc878706ae0efc293886f18090d5e2638be1091e45f45f1413d88d62edc005832906961ee43b38787061e0d5c1df813d0a350d5e1ab832900162cc40fb928b1a710c3e187859c88d70cfc2e882ef06520d2c3df86a10f721e1c19f800b07d63dac18c43eb867e2dbc9c98afe85ab0b545d943d3867e0a6a1d9c4c7281e2cc21aec6750f721e1c4b6840b06310d5e32d8d4c861f0c3c2cb43378b2a1aea198c33f18222c1c9d08c22861f18ac19f81f7062e12f4598405b8686016a15fc7770d16014c22742af84a60ce2140c0ad06410896112852284b7054433881530aaa12b401a4181830244ec2a680da8417218c46141ed8c9218ec943400b850207b40a885130016212c063800302d1002e14081ed001605dc0058673252e34b4187865b057d07b619880270416096c14083310bea212c0f692df05fe195c0058337092a4c641578627054e4a4219bc3370d56196c9458634866f13348f54331801619cc2ca805f001619cc869865f252e34b415fd3c9057d0b3635183368503080c14042af8b6a4d6c1ab42818016082c588856484b71654339800b0bc5082e0058673040316542f341938c5a0d044cb400b8016064c10085f50a260ecc57e82612895080600f85950ce6))) (q (ReplayFast.packedGroup 6 0x1efc35092ed06d640e430941dd80165062028c1dd00a2061e0fe81be8237002c36d40518016083c2e593750ba6173c10192d5047e0e6c1cb82c30162046c1b5855701b603d40fa8c0f00a234145bc81a1030e125a0fac21b044a14b40fa8be703e22d6a11fc00b041e172c24342258a4a2b62107c00b041e175436d420f8ca607749a885630736178417980f51b8208062fb8c2883bb002c2ec86da808b002c2434013878e0f240ee400b80164b7c107400b808a002c49b800b008a004c2fe41df8bea02b424a80a911760d6a009c1df0026011400590850a4e4d220efc1df008a004c588820083bf077c9ba80450026002c2ca821b1aaa083c1cd83970ac60d5c2ba85e705da074c7b984770eee17cc1e18fc70d01083e00580450609080e2c9894083bf0aec022d38f0406077c022820f0ca64d446e081fd0bf602b42b18c28841f004c0f5cac30a4e2b5a01bc27b006e17aa0efc013008a06440fe81ea83234dd49a88397050237020b6c66b0b9e051e968815b05fe0b3204fc66106ea1e9c307824f0491011602285950cd64b4417f866b04860b22022c04503be05b42e792d50ca6004c0fe84e109da051c52c8ac3159e2b8c04f8a88828f14b45668abf14a606440a391130f0907ae292852d158105b600992d503d607f42ca821b02d907ae0f581fd85aa0cf414d41eb85e2165410d82eb0a5a162c5528acd157e4fe4241853f23d20d1c8f6416d8a9e0bc451e8aeb159e2b5c57393850a8247b2090c36b0449011632980130b2a4b5c27c802704364d441cd839726ea07ac02286211b821a0405486a50785027e17d809e808b0dac1618595004e086c96a80b1093e0bcc00780f503ea01140d0819d024205b40fe83bf16822f3466e818704ed07f62ce87850f1a4e9c38084bd0c5e129c1aa8cf4808b33b45ac80451c2107d60fa85610abe46c20fad1b30ad647da0f5c02703bf004c2ca80510a5a077c2ca805103e607d4a2c41df94a607dc51b40bf83be1d6405f909a83bf093c12282532151061e390871d030e4e9c14e832f0de906ce18591e4832b0ac415a81df06ed016e0fb8258802f1e943e5825c8027004c00b800b00b5022e28981511f3a022c2a1405ba71e24da00bc017165a016a080c02f0a260e7c1d2405b8016004c00b810100b5042e11a84d30cde0544289810a824f0e6c054833b055207842ba93b304fd040e00f834d08ed040611a84d326ea4e3c0808527060a007c0178f7316ea02540fe4101805e4e3c5f7801f16be07dc9ba8cef07360b0c0228e24818b1e143c3927f0f4a097200bc00b00260314093801700260604005938f0202149c99e8e63026e368471982e31aad040669e8e2b1c4238a46c582e31bf5005e2e88017060e0314979836b0cde08d42628101002601349c7800b020606cc29a90370bf607840c78a2b0e3e28b45048663041d063e05486dc820738ac7148dfb0cc640dc2fd8102818b002c009938f002e40dc0bd8304802f005c06280130016049e16f938f0b2a40dc2178304818b0314009805ba71e016a062c5d10016004c00b80c5271e049c6918ce11b7636dc1b7804d271e36646dd86630a6635ec2fd820f1b65049e0058013002e03149c7804d005e049c5e08c2b185a2eb45fe836f0cc614cc5ef85fb041e0c62093c00b0026005c06283bf271e013429a81271c9a04bc7258a090bf60c52093c5330a6a0efc25384fd024e1e943e5818f0cc606546888cd309be1a120cac2fb080e35bc1b78684831f13f425383bf145a37b47478cff1ed604841ae878c824f1e1c3b3859d062e12f2062d38f009a16547158e2926ca031404285fb271e38ac0268dfb0cc64d94081c20f1c4903166fd86631c4a4d1c342401780264e3c017800b0bfa002c00980170ba2040c9c781810c160312091c5271cc503160628ce11b7636646d88b43119a0bec25381f719a903160178241018a33dc727823f1c8e0bec28381f70afa335425982c0818b0efc2538e8d018a2e14595857d05f612da081d38f1c5638845af8cef0cc207dc17d8cd5030236d2062c52703d5027e2538194802f004c9c7802f0016005c5e08c2b161630b45d6836f013e30943308024813f00bc9c78bc1009a2ff43318024802f002c009938f005e090404f80c5020606042ad933d002e34346708cd305c633da00bc507024e005c6a5812316d5049e6918b4302470dbc0124017894e0bec1df84fd096e14cc2c085830afa005c5c2410386c63a447458add1a2215f433082fb058212cc25b40c59a7a38ac7108b5f19de0dbc0c7409f8016004c9c7804d018a027c6a58cf716d607dc9388e4a813f002c00980c5271e027c5e8800b00264e3c99e866302462d0c0818db282470bec0058013271e129c99e86630ab600bc12083bf09fa12dc29985270b02160c00b8278820707dc17d9360802f198c25381f708161e143c6878f24fe4e9c380870f0e1a40f425e81270246005c1b782cb0d0e0e4414e85470f85005e1a488d9002d03169c78136813f34f47148b5f19de07dc9388e24808f11fc9ec40259e7e4e4a009c0250026002c96a800c8027004c00f800b0482004c1c383490e321ba4391932b0b2a011c181809f070e090429a852d016e1774329891907360d3c300841304be46d436291b6813f00bc04f8be917ca2f1c5f68be126ee3d8204fc09f071e) (q (ReplayFast.packedGroup 6 0x7c9c7800d0b9a0834028812f1c9637ec7238d4b1c9e14d400b8a090f36030413693a480a34e3c99e8601271e17e41b080c30a0e0f6c02885a3156e020c8fa811709fa16140db8bef09820c4c3d740518a0e15ec0a085a723ea1bec395817500a1020e28383b9156e0f6c8fa8051002e1d9c041817f212d020e18c80ff1c4901465e08d6f1a7a0c4c2c284a70f5d01060208007001a014410680b91bb501fea2983a90729014602085191c7e00342e6860120c22c9a020c5d9001b001c020801f271e0034005801301c614cc2334041801a002c2784013844a3862006c051000e004c67f812b00164e3c00f842b0032010421e81550bba198c006867525da1efc1b586a116da18341848475031d01460038013003e4e3c005805100df002c04d404189a209d2009c00b0026397473840138016001c022804100de10ac00980190a020df203bc45d1d0501be005806f1c6e14b46f9406f800e011402085d30ca60904005806f181e369473a8e0d1cde356c27e84a700ee0b94682407787b6198c341836f0f961f3439787290e5610941a984d50e06020a037c00b054a002c03b9426808302b42fd82db032a0e6200cc4c31c85004e8288e72800f002c00380190ce60104037851302a2042c0b980e907ba02e400981530bee17942d1804900fd042e003806f00820602037c041003201bc081d2970a4e036e54a833f268101be06d85d700820064005806f0216040c233410b8032010400580db000e174422e8495098614141a587b70ede15d41ac822481b7010400c80db0b9a042c08ac52706520d2c3db927f0f7e1a8408a833f0602302412e8c04822b35642548d531a8202a468c410b86520d2c3df86a107d6123c69b8d151a5e05e431580a8820714cc11240db8032010400580b1844a149c0ee40a98cbe141433a87b70ede1efc37d83db25da135409085aa80a312d429a8224808302a402880b1008200643398049082102c600380a900a2172400c86730092048c98c85f104ae00841e4898d07810146054865500820064101805107360bcc07a8c290402167c05c40a98082001c00c800b09ae136c1cf839b072e158c27c836b0229014602084db0031010600380410c72042c1d24041965a0104003937500a20e6c1a6856308ee0cec32a822303c215d4234825f04d201f2028c0070032010402880a903fe0512054c5cd06da19d43db927f0d56152405484ea80a3001c09d80070082173400c937500a102a60fa8bb1234901461b686750f721e6c02881e90d7a02a429a89c31e56263a054cb611e5633c2028c36d0cea1efc35083370586183c1044041965a002c9ba80410d1e158c08140418016001c020866f046a134c2628127091501060058019000e13441b686750f7e1edc350927f0ede0e6c1cb856305860dac0f085750aa214e4970821d1c361dac742401980a2001c9c78041210a149c9a640138b92054432a86e10792004ca2582370b6e006203fc28302c901060208051000e02a403f839b0ac64dd41ab857501b60124058855881b7152c7b980f501b504a607c89bc82474c6424a85f106b6112c1e3898c80ff02a418240518082173400380410bb2014428983dd02a640dc09e851315fa018e2fb807f006a0f1c13385a280a301042eb80410b9a010402885d9026e176403180c382463882031c5d900c6259c6fd40638bb240dc2ec836100c617642fb80c302523a341ed933d059600941c591d5045a46ea094ce051a79018e2ec8b4316be13f41ed8b9104f2018c20d87d12349030e0618ed7156e111a06bc00b01ae3862071c5331bd1035e005934e81534e3c003405180a2175c0204051808217642e69037072e19549f482228083001c006c00b271e059a003c0070082003406b800d000e010429680e28083014402080070016175c6d2405182520104006800700a236a45e6833f1a3617340548dad1c7e0da47fb41298082001c0058da4808301042eb8129001a001c29694528253001c094800d000e14b46c4865b0aba340a094c52d1b1901060059427000f01440058129000e06fc020820f09ce01240c9420f95ce0d0460a40418082001c00581bf20a204a42eb843e808301042eb811a808306fc0038129001639c42e68e7716fa083c1238d0900824b8c3dc879b1e5639e2107ce7f0b9a39dc71e850525c61edc3b7917d1cad07766a8833f180506fe00381bf0236014402481dd032505ce0b9834306822eea0eec1bf0bae001c00581dd0a4a083a0eecb2d037f04a49de4007800e01440948e7d001639cc024914e836f198c8d2891d212d001e00580510252001c86f804926d5067e1f9925c825304a4187800c825306fc00682ef001a04a408d85cd00a202a609e8151267e4d446e080a91a0613e41dd825b06f6067a094c00b03ba003411f9051068a0d2c09485cd0f7e1a841a2860b02c612c49b881b706623572094c1290d5d06de3db927f0f7e1a8437d825d1ba64bb48d288c71196350c666848508f206dc1b88226847f0774006811b0b9a014471f823e844f4e040bc80832776161c113423f847e19d43df86a1267e4bb459a860e847f197c32e8e3883bb07740df4225a89234d2107d27d1bb90036028800c83fb002c9b541dd83ba14b42e68051001a07f4711850d25c61efc35091c683fb14342418b670f7e1a8430641f596ce) (ReplayFast.packedGroup 6 0x1a2c06980d10ab2024c04785ff00e61fe2005c007001a00ac005856716fd002e003800d005e00ac021938f001600b417f805f001a001c96f8043271e013479b86be809b00bc2f24043801a0bfc026800b000e00bc0158043005a017e09a8ea880870134337802b000e003417f802f0cae034c064801b0016173c17b84a30d16032c2e5801b11a21ed402188e8809b001c06980d1001a00ac2b382ff005e03240058f71066619ac017802d1ea24eb406980d101923dc42b3801b01221a2c0a585190bca318c3058062805b207c468834312a900ae013800d80be0034030800725aa01dc02680d1005a00a400d802b1162022a030c007029a001c96a8f4e801b001c02f800d271e01dc00580690b9a001c005805f001a4e3c03489370126023419481630352082c3fa86750f7e1bdc299885b0bee1e542268475077249b4438833f11a9003602f800700160034030806f0baa01da030c0070bb6002c2eb8068801b017c003800b00c201bc03b85cb000e017c1b280070016017c030806f0192006c3458091001a17e438a407789022372037c86d103e0cf4468406180c21734003800b0ba601a2030c007023617640a6806080d321b4468833f12a901864ad89611252258c4a3829511dd017e02f80690b960184003808f01a6034402081db11e9010600c81770081018600380290036006402f80690b923c3409c85cb01a6181403084110b1219bc32a800701a60324016801b0f2a1a2c1f6813f02c2171c1798fcc80c3034c3028029003604e40304069800e017c00c808f25ee023400d8091005601a479185d5043201bc7868f37017223fc45a887712c220ac3fe8849013209cc0f8912e80df006402f85d500920102034c007003201bc9c78f0d00d23c3426d406f80321794003805f0032032404792f700361a2c06e800c80bf0064003800b10da207c1a089550cd63d044ce4019803217340038f0d00161fc2022c65f255d00660228101000e023c97b805f008a007c78680190052006c2eb81390fda01a40378199114d01be06980d10ab201bc27c857280df04243ca84751ba501a6014801b0272034c3048061811a023c43b8915024a1ff202fc045003e001c7868019003600ac0058955044201a479b85dc808b001c08d85d7111a370200cc00701a60324049808d005a00a400d802b001619ac7a085d925aa176c49f894f11d23e7449283d112a6128c24183db089210d447d400d8192034c251860301a23dc400d80910056086400682f31052206c408880509064862006c2f3043202fa003c00705fe003400c80770c8e19ec18f802716fe031c11b92d9025a0fa45c4400d803200342e4805e801b01140068007005e017c03082f1003201dc2e5806f0cde0bfc990833302b244f2037c84b005e0bc42da80030002105419a811102b601bc2a24077800e017c356884a80bf001c00592df091501464218f5e8033001c96f8007003200bc01384cf0032017c0824019803217dc022800700a2085c103805f00c200bc09683c70bca4d4412b835a80df08ec8f540638a9e0954162807f152d0186109884a80bf001c022802f0cd6051c42540519096001a022d2db000d00660038019001a00bc00585e900de0d0c3714019800e006401792db02da212a00cc007005e1782006c027000f01dc9c7800d000e004e02885270089001e003805f0bf201dc32a839706f60e6c9ba83870ab6003400981891ee61a040318777054e0c742148a1d016e01f413786e906564d4c3ab4013800e003403b805f072e17e49ba808300c21624337839b05c200645888387271e0a3404d80131122085421882a701520524195803507ce171c3e9856c8153162432a81610912137408982a30c460c7420b827d27d6063204dc5f90b424f3c5408a4a80c300641cb837b16220784044857508d20182041cb11271e179202fc00d000e01dc9c7805e80ff4e54550407780ee00340c340778322001a031c5fb015a30a2028d2972109011606d934c8083064c8a74019872e0e6c1bd8290802717e42c682050b45003600680070032011400980070032003402080458bf2144c03f40418032003428880d68027014400680190a22002c2898013095610ac28592ed04963fda00cc007001a0064022820d01720104056813d0135010600c8007001a011410680b902fa083416d88f9015601dc020826b027a0a5c031407785a619c411884c90515011600584f1001a0064339800700160114041807720a1020e05682db048e0c841cc4019800e003400c85d91bb604f41068083015a026e2ef8088810717648a7407f95fa09a41338261039d01de2968012808319c40d94019801a4b540fe400d801a175c00680410bb6002c028801902aa10ac2828b670f6e1dbc0ee917d0ba201da028c01f000d010600685d7008200342ed8007001601446f485331c3101462ed800b03be026a020c0410bae0032020c00d0bb607f2006c241000e0a3400685cd003e01040b183290cea1ee43df87b70f361bec350927f00fe020c028847b0d6e0a3c590825d00ca1ad2041c007001a1734020801f022a2dba03fc007001a010400f85cd022a123a028c007003e00342e6804102c6083405c83290cea1edc93f87bf0d421bec0288115098d014603f825d094e14d430780a9058602ec4e2404180824e3c09b80070082)))) (q (q (ReplayFast.packedGroup 6 0x32496b80cd26ee016c04d92d10c7a4b5c025839f164e16b204dcca7073e171202dc0c907b6182c968865925ae194c2ca809b00b60a24952836b0a822abc58c40cd8c16032460992d70ca603349528c8d01360dac5578107162d033660992d7019a032c64540cd8bb202a2065c55b0095013e2ed804e8193012c1cf82d701960e7c16b80c8819714d42938a10819327ec2958e02809f304c96b83970da20e6c07c804e818f0e7c0254035819200d406380c98a0a01a2063c00718ed030e003839f01e5010e06180070146010a060cb1b01462c7a037c06f1e81019e00380671929011e1de80468137026c76a406b80d6012a05fc0070db102ee003818a816f197c9e440b5800e2392056c0072501018603081028157001c1af406b81522bd40358a9d000e49ca035c06b01534b54052c517271e15e42b9806d2526138c00e81c102ad01ae013806b15e9027628b839e813715f43e587cd0f9e1e1c39586a110de3edc1fb860c8133001c7ad4093800e0e72045c1eb000e312419e8b9e81031da4307402d805a2c7a02bc099021217540249319092a17c432a80570b921a0427a86470c8a1924000808b012e020202bc5f10caa1a0400080568123001c22c4057892a17cc2d085c928a2015c12b40818be6112c912848c805b00b4659407d8ca6195c00940378bf600da031c19d035603dc031406b800e01aa03cc0070555019601980210441013e609868b003a013c318816480c7110c03c8c6c806f15fc05683d508ea00da030c00701020f82025c007093100d628580608013001c30e40038112000602885f90c8e19ec31e86450c92000c12085cd0bae0834300808b0002012c14380090872114415a8a4b055a22ac0ea83cf0c4609f428e826301ca225a001c67b000600d4102828a806b19ec001904d00a206140b886490c8a18f432385f901160f1c2f78623006a0ad403e944f083900d633d904d079e0194048842d0012029422082a10096107c28e841508a603c415c841d1316074c20c85ff074606b40d88ef28007191482a80510bf2000c15980b502de0024455846e800717e42d0921f006a000c15888c52902113a001c09300a22b942fc8035014a0a34031809b0b42111c95e840f00064dec3bb84150c460fd4131851d04e21a7c1e7835108aa5102001c2d90006107204dc5a1088e1dec00040938eee038418e40358bf2168406c803500622c9422380638cf24f9c20e40358bf2168490f8051006a024c572809b0736018a04dc6450c8e28c41db83d727ce4122031c5a115ca0364066921f030a05c433d8447081e0eb404d809d00c61ea43bb862307ea105413185ff0a3a0c741c6941a80c706140b885a115ca027433d80630389027606c80cd0a9e403c0e084bf0d3a4a8434f841704c6420428e831d08aa228c14f409b819a19ec216855b0aea4a840e092d90d3e105413190810e82147418e827108aa03b43bc40938b4217e4158844f0fa619e420e40518bf21954056809319fe0eac08782e5250e4a240f684f50402486c32283d90ebe03640e5808b0516083402840998baa0122049ccff0756043c3988232811f0e8425781fa811b001c2cd408b8caa168c33e86508107001c966406786822e6a00ac0070c2e3252008c007196100161738397011a3c34041800523aa0e5c03482e7011e0234002801107fe475a008c269072e0b9c0469099000b09a40028f0d010500161cb81c305b6001c786833b000a00542a58183070900161cb8f0d05ce074c034808f031209041c38161012600440f180050e650046173808f072e3c340e990e5070e01a4173808f072e3c340e981610126069c0c4824114821ba49a993bb00ce4374008825f011500460a181f907b60044115408b84ca426a033c2e7072e3c340e990dd070e0624045806905ce023c1cb80071e1a074c0e181610126069c52086e926a604c441f82db0132026c033819c813700140fc409985d238b41fb82db05ce02cc340844521a9019e0c4819720ea2904373939b01de02747f2842d0866019c14993cf1c6242da049d08703120904073919f07fe024c01e832703ca15bc35481a508fa4e6c8b7809d032e443a049c3ff04ca45e2047c3971e1a0732046c1d3011a079a041c46d010500563e280148117024c23480838d660cea03fd18b00fe45fc6aa8b0a80ff2bb48bf8b8280ef0084019807700d201fc11c808300fa4eba041c021006200cc95e821f0e82186420e407f804201dc20e867b0c7e4a34753877b009501ce518807280ef19ec3bb868b019e03ec51f81ca80d3001c1b34041800e0f940038c3f00d200bc53382cf08ae319c28b8f4118d2196433385e118c201dc5898025002e0dac0208c3080ef084c128406f8cce1782034c00718c9018e003837e80c3001c62c4035842a081401a405f814603ca00dc11f0146006c22f8e44809b001c0794043800e13ba020c7090dbd00b60fb81f3175200bc53d402b8a4e3212014c5b31d9d006e22f814e8033298c53e400d8876171a005c47104fd001e003809301a2002c33d804b0702009c00380d1001619ec049804b07020234047800d25aa0674020400d800e0344005867b0126012c1c080d301920234014801b011e156400c800d1e1a0e6c2ba81390fa64f147ba868b0e6e1fa2006c00701a2002c33d809300960e0400c80c90036) (q (ReplayFast.packedGroup 6 0xce4788932b0d963bc41d793170076406c78f82d10c6212240cb8f450d863da201ac24104be0994005806900061954329867f07fe10041fd801d1f7a40c47ed9053007a0f2c11780070a3210b419c855b00a600ec168804302ae3d2c03886571f26058401a81c88087156c32b800700e2068c7c985751132229401ac1890911002e32a8657051a002c132821a80170a340018035001609a400e803f00523b3201fc003003a3fcc01f80031dae1694360802108c203f433f825f0c4a00a445781d1266e0c3405781890ab603f4120809f009e03541cb833b0f5206ec021404f81fa15bc1c382f4807f00fc01e8fb080873dfc7bd804f1e621eb47a9401d8c4a11cc716400b806a09a4021800b006a014c146806900aa3b04820840120a6097c00e4043806a09a412f805d003b000c329851909f200d4146800b00a603d40038043261a02bc00e83de808700d4146800b00a6015407a80690006195431b86330ca6195c2ba8539000a22b4041805b002a171c25383bf0ee2010a02ec0030ca6195c00386d10af201b47cd809880ab03d4001867f0d2a24cc22380b3004201543cc80030ca615d428c816a80a701a400186550cfe3be402e8eed07960c342258ef1074e0ffc1e880531d250176034840504d23a4a01ac00b051a01a432a8653005a00d407c88ab0eee00247768ef9010a100c17e83e31df900d6146800b005a006c32a86530cae008e0468ea4803701a400186550cfe003477c83ff080a3bc4776830d0795003632a86530cae003403486550ca6195c1ff84050812006c0468fb4803703d400186530cfe1a544998447206a02cc28c80210f3215d2005c01b005a006c01a828d0006195432985e70bc6002c146801b013e000c32a86530cae01f403f8fc100260adc71f400b8a3218dc31986530cae001c0098d710aea0e5c176800b03dd006e01a828d012a006c134802300064cdc360401b812e025403480030caa194c33f865704be09a402e844f00363b0475a8403086e0214762809105fa00ce28c80050ae9006e03480030ca651344a6828500660fc43cc83ed0ba2033c17a8575000e146400d905c80bb025400186550cfe0f2c216830d08963ae47da8fd5074e037c35c805d0d523c7c9cd884d1f19025e04a80690caa19fc1eb80bd00e20fec1ff8023012e40c2011c09f0caa19fc07e8022817b0f5c04a80bd01fa027c32a867f04d2008e31282f51c5a008c2328fd7072e47c43d48379089a058408e805c817b01a432a867f04d23b041fb8eb5012f0f2c22583a7207e0f4201ac0030cfe025432a80bd07960c3405f8069006a04a404b83ff01960a4c0168fbc819700b47fa40979d560a4c7524035812a00d405e405f8106149c0554035806a194c32a8167006a195411783cb051a19fc04b83a70896189402f817b033a3dcc90d839703b1025e3298003000e195402e83d100a605ac28c85c100bf194c1824035800e000c206865507960b0c33f803501e6017c17480110cea1efc350861508ea112c02580970ae902f604a80030cfe02f4068830d019602fa068c6550ca60214003805f0d91032e05e809500d219fc1fd80cb089e035c14980d11d55035e75280d184d200b2065c06907f20fec14686550ca6021417e80cb05263f041f18ea481973fe41f18eaa817f3ed41498fee817b3ec41498fea813f195433f80bd11e901f632a865700c1006e32a8653003500b632a8653109d000e001809f000e1f6a006c06100fe3ef2004c67f057d000e016807d0ba2000c06a929d0ca6195c004400380fa00b432986570106099412f8003017e14b404c83b50a2600342b840bf8ca6195c041807d005a18dc319800b0a5a0b741da8098801b18dc3198023001900b632a802d0ca6177204fc04b0a260ada016c6550ca600b417485e2811b018403f402d80fa099430d8fc70ca6023404f80390caa00b204fc0f3011b08a412f80070479000e33f87130dc90006001808907320844000407b8a4e020a002c0050735013e15e91b48083001c647402b800e310a000c5f900020fba007d2a3001d005e120804b0152005c120802b011a0d0c02080bf0266333c0d0819b0eee06e47594041804e001c9fa869080570904054804a804b18e4027805700d215cc2a6854b004a05ac0b4810d09d200ac98e84a105063f84370402b850601ea012c39b01f220ec2484017804a0d0400b80070055009600b80070a4e2e6200bc007002e00946518341004e2e72012c0d3009d005e0038c470686023400b8c9b0196326404f8f40802f001c6238343011a005c33380d6802f001c623833d173a0d0c04680d10082084c58c80170baa328200bc007188e0b1c19e8b9d01621984012801706d60dbc38486df186d01060038c47067a2e740588343011a1a6461b836f0baa328402080b10cc2001c76a87cf004a1a8458c8f490dfe31ba06bcf410095027e058866701a2027c321863d000e194c6508c47067a2e7466789ab0a6e1f2463740d38a2e012a068c007193903360038ca08193001c1a08a6e8163001c6524067800e019c53640ad833a06f47b9409b8a2e013a02dc0b1015a307a027c027009e032460992d717362eac5ca805b036e0c6202dc04f18264b5c5cd8bab009e14e429f8cd11801013e02d804f25ae226c15b804a80b74b5c02d80cb195a0e7c346405b80d2) (ReplayFast.packedGroup 6 0x440068029000619642b9801f002a010a00fc539002200340148051258600fa00ad3090a7215ca008c055002a00d40088027003d005602c8035006203ec02a8041254e014401e8c63008a0052020c573009500f61348031806a015422d8a2f20310036022805100aa00c402580271926003401e8c6304d2116a01ec04b004e15cc0e1803c80630154023402988ea15e4025400f80ce003c0cf4025806200e2011d243071248c200ac00d002a32340048024802b00e40208c93191a21bc0628c96801b00ec014802280170054005800d00c2431200ad0c72472005491e400ba192002c91d401b803648ec91e8063246d006e00d923900be48d200dc01b00c248ca027c04f00a2015c043401180220192000c5d50001003e008800e80e70044045407181520002037c0a5000101b600894888033004400c406980224c12033c01125450166609800080af173c00040558bb60002029c01114c900e6008803880a3174c000404f8b960002026c0111899011e0088c50808b176400040438022315201fc0111ad900f600892a30ab100de00b800714d900d60008ffb009500ce00b800714d500c6008805b189100be0008011000a01bc045402d81a60002015c011000a02d2014c0110056320c63f8c7d00ba15f40bf8fb6804f144400040258002001c2888c768047001c64340218cc2198c02040118096026c00040058096000401780a880074b44000c023005200f40108001000a000c00880368007001401080030c16001c38b40058042000c305803300960e6c1cb80050aea18e4161836b08ea11cca3f8b27000618443d1927f00a600948138527008d000e00b8002803f50a400f4003804e000c5968020804f008c02180450007000c0254023804e0082001c0350042000c2fb8031005a00f2001c0230706000c02a4035806a14cc0274021800e0082019c003009500860198029005e008201bc017007e00da022c04b00ae019a01fc533008900a6014804c8043005c01f401f96e615ca008c01f004a14a429380110cf600743988059006a00840284067800600f2032cc272546128a031c3f700d101861fe806880bf0fe4034405d87b601a202dc50100d100f6012852b000e00f202ac055006901262fa86250cf21ddc15a4011800e0122001c01100050166008816680ab004414c4053802204ba028c0111b95013e0088dea809b00445f74049802232e2023c0111c5501160088abc8087004452f403f802229ea01ec011136500de0088aca806b004471440018002012a016c007006d007e008817b26e2059a008c0070021000600f8001005a00d400b81ae806b000401683cb004e007c04e80350bcd0006034801f0bf22c440448051006202b400080a1014e1ddc003807727460f3425085790e82144c27b4035803a023c3bb84168007005c0018033005a007c5dc40338622017a001c03d0622059c01f84f9006a017c0b38007002e01a41cd803300060b0c6aa8abd008e01aa019c003006500fe1888025073e01ea01ec311000e017c01bc15d072e0e7c06c81c3037600dc0318574807713f40344039800e3112001c003036900d600181c6803b000c47e401380064d6a008c0130022175c025801d01e600442fb80350db200de0018f6f0d020e5c190815d0dae4fdc01283250aea057c039403581861b6200ec04b002202e401a859f003900d6079867b072e057436b81188063000c7b7401d80061a02009c01d006219cc00980bb0cb6005c33a87b724fe00d40358c070d0900d60188673002e004402b80490a62024a00ec6730062004c00880690a0a0e4c00e80668063009c0264011809a028c2e2802700c2028c65a803116ce1efc35080a3165a012c1cd8005058615d423a8615002100ce0018b2d072e0d347b193f7280500c627c80c6805b000c67f928724b20eaa014c527004b00940588007002e29bc0258ffb19a2176c2e984750a7203349848c9c804b00940038029016200b459688e7194100b600b80c9004e295a014c017000e02ac0178a6e804b001c6514023805e005c0354021806e05ea00ec5130049006e2018068802b1004034400d881201a2005c3ff00d1000e00186530cae017a004c3bf00d1000e1cd8003003a1954329861b0bb9000e004800d00161954329826504d2174475280070036001c034800305861954329865700f2016c0418015094e0efc27e8ec3008a2ea418b808109790076006800904d23b3200dc2db0181002600686550ca6195c01685e70072086c01186550cae086c32980f902521ddc004801c801b006c001867f00520c34499869500664da432b800d05b6027c223846105ba1b040188021027201c43298577063500ce00d80030cfe1a54014830d1266111c360800d0caa195c032803e8053000c00d8655079600a481d8655079601a400d88af289a000c00682650ca61014042905305fa001c01980f2801b00b4001801b0caa194c33f86570bce00e410d800d061a0f2c00ec01d011a016200ec00b00d2000c32a8653168e2d4c5a78b51016e2d2200dc6550ca6007400d85e70c36411a00dc035003a002c03486550ca6195c1ff83fb2062179c1e58039085a086c00d82af1f7900d6016801d803a090413280351f6a097c7ea81d70cae001c01e800b00d2000c32a867f2082253407583cb045e01d421686a70d52))) (q (ReplayFast.packedGroup 3 0xfcc02e860124bd002e00b8a748013001402c800d006e016c0378072800301640068037009e019c000800900da1804005867b00b60224017400b802e003401180528013004c000c067019e01640068037002e013c00c801f00da000400a862500162adc019803b001248da005c00b137a006a00fc01f08ca00d200fc00d01b2016400f85f50c4e012480c401f802e003400c8067019e004402c804f004201ac00f857908ea129200fc00500b2003401b801100e6016c29f8035254e490200ac01714e50046015800d800e01640088051009a00d402a800d145e004401c80511dae017480c80fb09461194012925e801b) (q (ReplayFast.packedGroup 1 0x440068005000600340384003806e002c02e801700e6016c29f800f00a601a46314001800e0004001863d00390006006804f0016000402c80370012) (ReplayFast.packedGroup 0 0x2d006a013c02c80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40183 : (runProg 6 (evenMask 217) (s40183,get4 s40183 0) p40183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h55 h64 h76 h80 h87 h94 h100 h106 h109 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s40183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4122,Z6500,(R u1 Z3 1)⟩,⟨Z891,(R Z5019 u106 106),Z7605,Z891⟩,⟨Z1827,(R Z5390 u109 109),Z1827,Z1827⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5762 u106 106) u109 109),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4319 u27 27),Z6757,(R u76 Z184 76)⟩,⟨Z1054,(R Z5103 u100 100),Z1054,Z1054⟩,⟨Z2044,(R (R (R Z5469 u27 27) u106 106) u117 117),Z2044,Z2044⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z5852 u127 127),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z387,(R Z4554 u106 106),Z6895,Z387⟩,⟨(R u121 Z1268 121),Z5199,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,(R Z5564 u109 109),Z2247,Z2247⟩,⟨Z3521,Z6092,Z3521,Z3521⟩⟩,⟨⟨(R Z647 u109 109),Z4923,Z7231,(R Z647 u109 109)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5297 u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2515 57),(R (R Z5665 u100 100) u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3757,(R Z6304 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4170,Z6584,(R u65 Z23 65)⟩,⟨Z915,Z5045,(R Z7704 u55 55),Z915⟩,⟨Z1898,(R Z5407 u127 127),Z1898,Z1898⟩,⟨(R u116 Z2917 116),(R Z5781 u106 106),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z287,Z4369,Z6800,Z287⟩,⟨Z1105,(R Z5126 u127 127),Z1105,Z1105⟩,⟨(R Z2079 u100 100),(R (R Z5485 u27 27) u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3333,(R Z5970 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z440,Z4596,(R Z6933 u80 80),Z440⟩,⟨(R Z1339 u94 94),(R (R Z5221 u27 27) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2310,(R (R Z5594 u100 100) u117 117),Z2310,Z2310⟩,⟨Z3568,Z6146,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4953 u27 27),(R Z7289 u55 55),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5321 u27 27),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),(R (R Z5685 u100 100) u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3823,Z6350,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,Z6634,(R u1 Z40 1)⟩,⟨Z970,(R Z5069 u117 117),Z7791,Z970⟩,⟨Z1963,(R Z5432 u27 27),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z5801 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4434,Z6835,(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5149 u106 106) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2190,(R (R Z5508 u27 27) u127 127),Z2190,Z2190⟩,⟨Z3385,Z6010,Z3385,Z3385⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4654,(R Z7015 u55 55),(R (R Z517 u12 12) u27 27)⟩,⟨(R u28 Z1409 28),(R Z5251 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2413,(R Z5617 u109 109),Z2413,Z2413⟩,⟨Z3632,Z6200,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),(R Z4975 u117 117),(R Z7453 u80 80),(R u71 Z749 71)⟩,⟨Z1729,Z5350,Z1729,Z1729⟩,⟨Z2657,(R Z5710 u106 106),Z2657,Z2657⟩,⟨Z3866,Z6386,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4278,(R Z6700 u55 55),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z1006 116),(R Z5087 u127 127),(R Z7831 u55 55),(R u116 Z1006 116)⟩,⟨(R u71 Z2010 71),(R (R Z5449 u27 27) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),(R (R Z5827 u109 109) u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4469 u100 100),Z6874,(R u7 Z336 7)⟩,⟨Z1222,Z5172,Z1222,Z1222⟩,⟨Z2224,(R Z5530 u100 100),Z2224,Z2224⟩,⟨Z3446,Z6048,Z3446,Z3446⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z4716 u117 117),(R Z7151 u55 55),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1495 u94 94),(R (R Z5276 u106 106) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u46 Z2458 46),Z5635,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3691,Z6252,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),Z5003,Z7498,(R u65 Z849 65)⟩,⟨Z1789,(R Z5373 u106 106),Z1789,Z1789⟩,⟨(R u116 (R Z2715 u100 100) 116),Z5733,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨Z4080,Z6440,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4130 u27 27),Z6508,(R u1 Z7 1)⟩,⟨Z901,Z5027,(R Z7617 u55 55),Z901⟩,⟨Z1836,(R Z5394 u109 109),Z1836,Z1836⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5766 u106 106) u109 109),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4330 u27 27) u106 106),(R Z6764 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),Z5108,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2053,(R (R Z5473 u27 27) u109 109),Z2053,Z2053⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z5862 u127 127),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4562 u106 106),(R Z6900 u55 55),(R u1 Z404 1)⟩,⟨(R u121 Z1276 121),(R Z5204 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5569,Z2254,Z2254⟩,⟨Z3528,Z6108,Z3528,Z3528⟩⟩,⟨⟨Z652,(R Z4929 u109 109),(R Z7264 u55 55),Z652⟩,⟨(R u28 Z1611 28),(R Z5308 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2535 121),(R (R Z5669 u100 100) u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3778,(R Z6318 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4180,(R Z6600 u55 55),(R u65 Z28 65)⟩,⟨Z940,(R (R Z5053 u117 117) u127 127),Z7714,Z940⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5414 u117 117) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),(R Z5786 u106 106),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,(R Z4405 u117 117),Z6807,Z291⟩,⟨Z1115,(R (R Z5130 u100 100) u109 109),Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R (R Z5490 u27 27) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z5980,Z3352,Z3352⟩⟩,⟨⟨(R Z461 u12 12),Z4616,(R Z6943 u80 80),(R Z461 u12 12)⟩,⟨Z1381,(R Z5231 u117 117),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5601,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3585,Z6154,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z713 7),(R Z4957 u27 27),(R Z7303 u80 80),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5325 u27 27),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z5690 u100 100),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3829,Z6358,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R Z6652 u55 55),(R u1 Z44 1)⟩,⟨(R u28 Z975 28),(R Z5073 u27 27),(R Z7802 u55 55),(R u28 Z975 28)⟩,⟨(R Z1972 u110 110),(R Z5436 u27 27),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2960 121),(R Z5810 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4442,Z6852,(R u71 Z318 71)⟩,⟨Z1195,(R Z5154 u106 106),Z1195,Z1195⟩,⟨Z2200,Z5512,Z2200,Z2200⟩,⟨Z3412,Z6018,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z522 76),(R Z4670 u127 127),(R Z7030 u55 55),(R u76 Z522 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5259,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2423,(R Z5621 u117 117),Z2423,Z2423⟩,⟨Z3645,Z6212,Z3645,Z3645⟩⟩,⟨⟨(R Z779 u12 12),(R Z4981 u106 106),(R Z7463 u80 80),(R Z779 u12 12)⟩,⟨Z1757,(R Z5354 u100 100),Z1757,Z1757⟩,⟨(R u116 Z2693 116),(R Z5714 u106 106),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3881,(R Z6400 u55 55),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4288,Z6715,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 Z1015 116),(R Z5091 u27 27),(R Z7847 u55 55),(R u116 Z1015 116)⟩,⟨(R u71 Z2018 71),(R (R (R Z5453 u27 27) u100 100) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4492 u100 100),(R Z6880 u55 55),(R u7 Z340 7)⟩,⟨Z1226,Z5176,Z1226,Z1226⟩,⟨Z2233,(R Z5542 u106 106),Z2233,Z2233⟩,⟨Z3471,Z6060,Z3471,Z3471⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4905,Z7158,(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1499,Z5282,Z1499,Z1499⟩,⟨(R u46 Z2465 46),Z5640,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3710,Z6266,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z856 65),Z5007,Z7517,(R u65 Z856 65)⟩,⟨Z1805,(R Z5377 u106 106),Z1805,Z1805⟩,⟨Z2738,Z5741,Z2738,Z2738⟩,⟨(R Z4092 u109 109),Z6460,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4144 u100 100),Z6518,(R u1 Z15 1)⟩,⟨Z905,(R Z5031 u109 109),(R Z7659 u55 55),Z905⟩,⟨Z1873,Z5398,Z1873,Z1873⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R Z5770 u106 106) u117 117),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4346 u27 27),(R Z6780 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5117 u106 106),Z1079,Z1079⟩,⟨Z2059,(R (R Z5477 u27 27) u117 117),Z2059,Z2059⟩,⟨Z3320,(R Z5872 u127 127),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z421 65),(R Z4578 u106 106),Z6911,(R u65 Z421 65)⟩,⟨Z1288,(R Z5209 u27 27),Z1288,Z1288⟩,⟨Z2274,Z5584,Z2274,Z2274⟩,⟨Z3545,Z6116,Z3545,Z3545⟩⟩,⟨⟨(R u46 Z659 46),Z4941,(R Z7271 u55 55),(R u46 Z659 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5312 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5673 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,(R Z6328 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4192,Z6610,(R u65 Z32 65)⟩,⟨Z945,Z5059,(R Z7729 u55 55),Z945⟩,⟨(R u46 Z1926 46),(R (R Z5419 u27 27) u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5792 u109 109) u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z295,Z4412,Z6814,Z295⟩,⟨(R Z1126 u94 94),(R Z5136 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5496 u27 27),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3359,Z5988,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z477 76),(R Z4626 u109 109),Z6951,(R u76 Z477 76)⟩,⟨(R Z1388 u92 92),(R Z5237 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5609 u106 106) u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3593,(R Z6174 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4962 u27 27) u117 117),(R Z7406 u80 80),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5341,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),(R Z5700 u100 100),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3839,Z6370,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4254 u27 27),(R Z6672 u55 55),(R u65 Z64 65)⟩,⟨Z982,Z5077,Z7812,Z982⟩,⟨Z1977,(R Z5440 u27 27),Z1977,Z1977⟩,⟨(R u121 Z2964 121),(R Z5817 u109 109),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4448,Z6859,(R u71 Z324 71)⟩,⟨Z1203,(R Z5161 u117 117),Z1203,Z1203⟩,⟨Z2210,Z5518,Z2210,Z2210⟩,⟨Z3424,Z6030,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z529 76),Z4682,(R Z7067 u55 55),(R u76 Z529 76)⟩,⟨Z1461,(R Z5264 u117 117),Z1461,Z1461⟩,⟨(R Z2449 u109 109),(R Z5626 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3656,(R Z6232 u55 55),Z3656,Z3656⟩⟩,⟨⟨(R Z783 u12 12),Z4985,(R Z7469 u80 80),(R Z783 u12 12)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5359 u100 100) u117 117),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2699 116),Z5723,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3885,Z6418,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4296,Z6725,Z141⟩,⟨Z1027,(R Z5095 u27 27),Z1027,Z1027⟩,⟨(R u71 Z2023 71),(R Z5457 u27 27),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z5840,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4510 u100 100) u127 127),(R Z6886 u80 80),(R u7 Z344 7)⟩,⟨(R Z1230 u87 87),(R Z5188 u117 117),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2238,(R (R Z5550 u106 106) u127 127),Z2238,Z2238⟩,⟨Z3489,Z6074,Z3489,Z3489⟩⟩,⟨⟨Z615,(R Z4911 u106 106),(R Z7195 u80 80),Z615⟩,⟨Z1568,(R Z5286 u109 109),Z1568,Z1568⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5649 u117 117) u127 127),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3718,Z6280,Z3718,Z3718⟩⟩,⟨⟨Z875,(R Z5011 u127 127),Z7543,Z875⟩,⟨(R Z1815 u100 100),(R (R Z5381 u106 106) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2809 126),(R Z5754 u106 106),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4100,Z6468,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4162,Z6572,(R u65 Z19 65)⟩,⟨Z911,(R (R Z5035 u109 109) u127 127),(R Z7681 u55 55),Z911⟩,⟨Z1888,(R Z5402 u127 127),Z1888,Z1888⟩,⟨(R u116 Z2910 116),(R Z5777 u106 106),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z267,(R Z4358 u27 27),(R (R Z6792 u55 55) u80 80),Z267⟩,⟨(R (R Z1100 u30 30) u54 54),Z5121,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2072,(R (R Z5481 u27 27) u109 109),Z2072,Z2072⟩,⟨Z3324,Z5962,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z428 65),(R Z4590 u109 109),Z6920,(R u65 Z428 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5214 u27 27) u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z5590 u100 100) u109 109),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3550,Z6136,Z3550,Z3550⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4946,(R Z7277 u55 55),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5317 u27 27) u106 106),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5678 u100 100),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3801,(R Z6336 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4214 u106 106),Z6620,(R u1 Z36 1)⟩,⟨(R Z964 u87 87),Z5064,Z7777,(R Z964 u87 87)⟩,⟨Z1951,(R Z5425 u27 27),Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z5797,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4424 u100 100),(R Z6828 u55 55),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5141,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R (R Z5504 u27 27) u117 117),Z2151,Z2151⟩,⟨Z3376,Z6002,Z3376,Z3376⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4646 u109 109) u127 127),Z6984,(R Z491 u106 106)⟩,⟨(R Z1392 u92 92),Z5245,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R (R Z5613 u106 106) u117 117),Z2401,Z2401⟩,⟨Z3611,Z6184,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R Z4967 u100 100),(R Z7436 u80 80),(R u71 Z742 71)⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨Z2651,(R (R Z5706 u100 100) u127 127),Z2651,Z2651⟩,⟨Z3859,Z6378,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4268 u100 100),(R Z6686 u55 55),(R u65 Z68 65)⟩,⟨Z999,Z5081,Z7824,Z999⟩,⟨(R u7 Z1990 7),(R (R Z5445 u27 27) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z5821 u109 109),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),Z4461,Z6865,(R u71 Z331 71)⟩,⟨Z1208,(R Z5166 u109 109),Z1208,Z1208⟩,⟨Z2219,(R Z5523 u100 100),Z2219,Z2219⟩,⟨Z3430,Z6040,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z574 76),Z4702,(R Z7117 u55 55),(R u76 Z574 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5270 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5631 u109 109) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3668,Z6240,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z817 1),(R Z4993 u100 100),(R (R Z7485 u55 55) u80 80),(R u1 Z817 1)⟩,⟨Z1771,(R Z5365 u109 109),Z1771,Z1771⟩,⟨(R u116 Z2707 116),(R Z5729 u109 109),(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨(R Z4062 u27 27),Z6428,(R Z4062 u27 27),(R Z4062 u27 27)⟩⟩⟩,⟨⟨⟨Z164,(R Z4310 u127 127),(R Z6749 u80 80),Z164⟩,⟨Z1044,(R Z5099 u27 27),Z1044,Z1044⟩,⟨Z2036,(R (R (R Z5465 u27 27) u106 106) u109 109),Z2036,Z2036⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z5847 u117 117),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4524 u109 109),Z6890,(R u71 Z366 71)⟩,⟨Z1235,Z5194,Z1235,Z1235⟩,⟨Z2242,(R Z5559 u109 109),Z2242,Z2242⟩,⟨Z3503,Z6082,Z3503,Z3503⟩⟩,⟨⟨Z625,Z4915,Z7208,Z625⟩,⟨Z1582,Z5292,Z1582,Z1582⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z5655 u100 100) u109 109),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3732,(R Z6296 u80 80),Z3732,Z3732⟩⟩,⟨⟨Z884,(R Z5015 u106 106),(R Z7563 u55 55),Z884⟩,⟨Z1820,Z5385,Z1820,Z1820⟩,⟨(R u126 Z2816 126),(R Z5758 u106 106),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4112,Z6478,Z4112,Z4112⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4123,Z6502,(R u1 Z4 1)⟩,⟨Z892,(R (R Z5020 u106 106) u127 127),Z7607,Z892⟩,⟨Z1829,(R Z5391 u109 109),Z1829,Z1829⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z5763 u106 106) u109 109),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4320 u27 27),Z6759,(R Z190 u100 100)⟩,⟨(R (R Z1071 u87 87) u117 117),(R Z5105 u106 106),(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨Z2047,(R (R Z5470 u27 27) u106 106),Z2047,Z2047⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z5855,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4556 u106 106),Z6896,(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5200 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R (R Z5565 u109 109) u127 127),Z2248,Z2248⟩,⟨Z3522,(R Z6098 u55 55),Z3522,Z3522⟩⟩,⟨⟨(R Z649 u109 109),Z4926,(R Z7237 u55 55),(R Z649 u109 109)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5301,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2516 57),(R (R Z5666 u100 100) u106 106),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3763,(R Z6306 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4172,Z6586,(R u65 Z25 65)⟩,⟨Z916,(R Z5047 u117 117),Z7705,Z916⟩,⟨(R Z1919 u109 109),Z5409,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2920,(R (R Z5782 u106 106) u127 127),Z2920,Z2920⟩⟩,⟨⟨Z288,(R Z4390 u109 109),Z6803,Z288⟩,⟨Z1108,(R Z5127 u100 100),Z1108,Z1108⟩,⟨(R Z2081 u100 100),(R (R Z5486 u27 27) u109 109),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3335,(R Z5972 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z450,Z4598,(R Z6934 u80 80),Z450⟩,⟨(R (R Z1340 u92 92) u94 94),Z5222,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2321 u61 61),(R Z5596 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3581,Z6148,Z3581,Z3581⟩⟩,⟨⟨Z705,(R (R Z4954 u27 27) u100 100),(R Z7291 u55 55),Z705⟩,⟨(R u1 Z1672 1),(R Z5322 u27 27),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2611,Z2611⟩,⟨Z3826,Z6352,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4240 u117 117),Z6636,(R u1 Z41 1)⟩,⟨Z971,Z5070,(R Z7793 u55 55),Z971⟩,⟨Z1966,(R (R Z5433 u27 27) u106 106),Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z5805,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4436,(R Z6838 u55 55),(R u7 Z315 7)⟩,⟨Z1182,(R Z5150 u106 106),Z1182,Z1182⟩,⟨Z2194,(R Z5509 u100 100),Z2194,Z2194⟩,⟨Z3386,Z6012,Z3386,Z3386⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4662,Z7017,(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 Z1412 28),(R Z5256 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2415,Z5618,Z2415,Z2415⟩,⟨Z3633,Z6202,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),(R Z4978 u127 127),(R Z7457 u80 80),(R u71 Z751 71)⟩,⟨Z1734,(R Z5351 u127 127),Z1734,Z1734⟩,⟨Z2658,(R Z5711 u106 106),Z2658,Z2658⟩,⟨Z3868,Z6390,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4280,(R Z6708 u55 55),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1008,(R Z5088 u27 27),(R Z7836 u55 55),Z1008⟩,⟨(R u71 Z2012 71),(R (R (R Z5450 u27 27) u100 100) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),(R Z5830 u109 109),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4474 u100 100) u106 106),Z6875,(R u7 Z337 7)⟩,⟨Z1223,Z5173,Z1223,Z1223⟩,⟨Z2226,(R Z5532 u106 106),Z2226,Z2226⟩,⟨Z3449,Z6050,Z3449,Z3449⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4724,Z7153,(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1496 u94 94),(R Z5277 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2459,Z5636,Z2459,Z2459⟩,⟨Z3696,Z6260,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z851 65),(R Z5004 u109 109),(R Z7500 u55 55),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5374 u106 106) u109 109),Z1790,Z1790⟩,⟨(R u116 (R Z2716 u100 100) 116),Z5735,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨(R Z4082 u106 106),(R Z6446 u55 55),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4136,Z6512,(R u1 Z12 1)⟩,⟨Z902,(R Z5028 u127 127),Z7624,Z902⟩,⟨(R Z1839 u52 52),(R Z5395 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2878,(R (R (R Z5767 u106 106) u109 109) u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u27 27),Z6765,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5111 u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2055,(R Z5474 u27 27),Z2055,Z2055⟩,⟨Z3317,Z5866,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z405 1),(R Z4564 u106 106),Z6903,(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),Z5206,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z5571 u127 127),Z2256,Z2256⟩,⟨Z3530,(R Z6110 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z653,Z4931,Z7265,Z653⟩,⟨(R u28 Z1612 28),(R (R Z5309 u117 117) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2541 121),(R (R Z5670 u100 100) u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,(R Z6320 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4184,Z6602,(R u65 Z29 65)⟩,⟨(R Z941 u27 27),Z5054,(R Z7717 u55 55),(R Z941 u27 27)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5415,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R (R Z5788 u106 106) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R Z4406 u117 117),Z6810,Z292⟩,⟨Z1121,(R Z5131 u100 100),Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z5492 u27 27),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z5982,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z467 76),(R Z4618 u127 127),(R (R Z6945 u55 55) u80 80),(R u76 Z467 76)⟩,⟨Z1384,Z5233,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5602,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3586,(R Z6168 u55 55),Z3586,Z3586⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4958 u27 27) u109 109),(R Z7376 u55 55),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5326 u27 27) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2638 u52 52) u55 55),(R Z5691 u100 100),(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3830,Z6360,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4249 u127 127),Z6656,(R u1 Z45 1)⟩,⟨Z976,Z5074,Z7808,Z976⟩,⟨(R Z1974 u110 110),(R Z5437 u27 27),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2961 121),(R Z5812 u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4443,Z6856,(R u71 Z319 71)⟩,⟨Z1197,(R Z5155 u106 106),Z1197,Z1197⟩,⟨Z2202,(R Z5513 u109 109),Z2202,Z2202⟩,⟨Z3413,Z6020,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z523 76),(R Z4672 u127 127),(R Z7033 u55 55),(R u76 Z523 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5260 u109 109),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2432,Z5623,Z2432,Z2432⟩,⟨Z3647,Z6214,Z3647,Z3647⟩⟩,⟨⟨(R Z780 u12 12),Z4982,(R Z7464 u80 80),(R Z780 u12 12)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5355 u100 100) u109 109),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u116 Z2694 116),(R Z5715 u106 106),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3882,Z6404,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4290,Z6718,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1017 u92 92),(R (R Z5092 u27 27) u106 106),(R Z7850 u55 55),(R Z1017 u92 92)⟩,⟨(R u71 Z2019 71),(R (R Z5454 u27 27) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z5835 u109 109),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4494 u100 100),(R Z6882 u55 55),(R u7 Z341 7)⟩,⟨Z1227,(R Z5177 u127 127),Z1227,Z1227⟩,⟨Z2235,(R (R Z5543 u106 106) u109 109),Z2235,Z2235⟩,⟨Z3472,Z6068,Z3472,Z3472⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4906 u27 27),(R Z7166 u55 55),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨(R u46 Z2469 46),(R Z5642 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3712,Z6268,Z3712,Z3712⟩⟩,⟨⟨Z859,(R Z5008 u117 117),Z7518,Z859⟩,⟨Z1808,(R (R Z5378 u106 106) u117 117),Z1808,Z1808⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z5750,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z4094,Z6462,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4150 u106 106),Z6520,(R u1 Z16 1)⟩,⟨Z908,(R (R Z5032 u109 109) u117 117),Z7668,Z908⟩,⟨Z1876,(R Z5399 u117 117),Z1876,Z1876⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),(R Z5771 u106 106),(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4350 u27 27),(R Z6785 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z5118,Z1082,Z1082⟩,⟨Z2064,(R Z5478 u27 27),Z2064,Z2064⟩,⟨Z3321,Z5954,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),(R Z4582 u106 106),Z6912,(R u65 Z422 65)⟩,⟨(R u28 Z1290 28),(R (R Z5210 u27 27) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2275 76),(R Z5587 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3546,Z6120,Z3546,Z3546⟩⟩,⟨⟨Z663,(R Z4942 u106 106),Z7273,Z663⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5314 u27 27),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2556 u117 117),(R Z5674 u100 100),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3786,(R Z6330 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4200,Z6612,(R u65 Z33 65)⟩,⟨Z947,Z5060,Z7769,Z947⟩,⟨Z1928,(R Z5420 u27 27),Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R Z5794 u109 109),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,Z4414,Z6815,Z296⟩,⟨(R Z1127 u94 94),(R (R Z5137 u100 100) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u46 Z2143 46),(R Z5497 u27 27),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3372,Z5996,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z478 76),(R Z4628 u109 109),Z6955,(R u76 Z478 76)⟩,⟨(R Z1389 u92 92),Z5238,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5610 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3596,(R Z6176 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),(R Z4964 u27 27),(R Z7408 u80 80),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5342 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),(R (R Z5703 u100 100) u117 117),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3840,Z6372,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4262,Z6674,(R u65 Z65 65)⟩,⟨(R u28 Z984 28),(R Z5078 u106 106),(R Z7814 u55 55),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),(R Z5441 u27 27),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5818 u109 109),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4450,Z6860,(R u71 Z326 71)⟩,⟨Z1205,Z5163,Z1205,Z1205⟩,⟨Z2212,Z5519,Z2212,Z2212⟩,⟨Z3425,Z6032,Z3425,Z3425⟩⟩,⟨⟨Z535,Z4684,(R Z7070 u80 80),Z535⟩,⟨(R (R Z1469 u30 30) u61 61),Z5266,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5627 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3661,(R Z6234 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R Z784 u12 12),(R Z4987 u117 117),(R Z7470 u80 80),(R Z784 u12 12)⟩,⟨(R Z1763 u106 106),(R Z5361 u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2701 116),(R Z5725 u109 109),(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3886,Z6420,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z160,Z4302,Z6726,Z160⟩,⟨Z1032,(R Z5096 u27 27),Z1032,Z1032⟩,⟨Z2024,(R (R Z5460 u27 27) u117 117),Z2024,Z2024⟩,⟨Z3071,Z5841,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R Z4514 u106 106),Z6887,(R u71 Z361 71)⟩,⟨(R Z1231 u87 87),(R (R Z5189 u117 117) u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2239,(R Z5551 u109 109),Z2239,Z2239⟩,⟨Z3498,Z6076,Z3498,Z3498⟩⟩,⟨⟨Z620,Z4912,(R (R Z7201 u55 55) u80 80),Z620⟩,⟨(R Z1574 u27 27),(R (R Z5288 u109 109) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5650,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3719,Z6284,Z3719,Z3719⟩⟩,⟨⟨Z877,(R Z5012 u106 106),Z7547,Z877⟩,⟨(R Z1816 u100 100),(R Z5382 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2812 126),(R Z5755 u106 106),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4102,Z6472,Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4164,Z6574,(R u65 Z20 65)⟩,⟨Z912,Z5036,Z7682,Z912⟩,⟨Z1893,Z5403,Z1893,Z1893⟩,⟨(R u116 Z2911 116),(R (R Z5778 u106 106) u127 127),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z268,(R Z4360 u27 27),Z6793,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5123 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2076,(R (R Z5482 u27 27) u109 109),Z2076,Z2076⟩,⟨Z3325,Z5964,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4592 u109 109),Z6928,(R u65 Z430 65)⟩,⟨Z1322,(R Z5216 u27 27),Z1322,Z1322⟩,⟨(R u46 Z2297 46),(R Z5591 u100 100),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3551,Z6138,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4948 u117 117),Z7278,(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5318 u27 27),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5679 u100 100) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3803,(R Z6338 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4221 u109 109),(R Z6626 u55 55),(R u1 Z37 1)⟩,⟨(R Z966 u87 87),(R Z5065 u109 109),Z7778,(R Z966 u87 87)⟩,⟨Z1954,(R (R Z5427 u27 27) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2953 121),(R Z5798 u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4428,Z6831,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5142,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2154 46),(R (R (R Z5505 u27 27) u117 117) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3380,Z6004,Z3380,Z3380⟩⟩,⟨⟨Z493,(R (R Z4648 u109 109) u127 127),Z6987,Z493⟩,⟨Z1393,(R Z5246 u127 127),Z1393,Z1393⟩,⟨Z2402,(R Z5614 u106 106),Z2402,Z2402⟩,⟨Z3613,Z6186,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),Z4968,(R Z7437 u80 80),(R u71 Z745 71)⟩,⟨Z1723,Z5346,Z1723,Z1723⟩,⟨Z2652,(R (R Z5707 u100 100) u127 127),Z2652,Z2652⟩,⟨Z3860,Z6380,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4272,(R Z6688 u55 55),(R u65 Z69 65)⟩,⟨(R u116 Z1000 116),Z5082,(R Z7826 u55 55),(R u116 Z1000 116)⟩,⟨(R u7 Z1992 7),(R (R (R Z5446 u27 27) u100 100) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R (R Z5822 u109 109) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4462,Z6866,(R (R u71 Z333 71) u87 87)⟩,⟨Z1219,(R (R Z5168 u109 109) u117 117),Z1219,Z1219⟩,⟨Z2220,(R (R Z5524 u100 100) u109 109),Z2220,Z2220⟩,⟨Z3441,(R Z6042 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z576 76),Z4704,Z7120,(R u76 Z576 76)⟩,⟨Z1484,(R Z5271 u106 106),Z1484,Z1484⟩,⟨Z2454,Z5632,Z2454,Z2454⟩,⟨Z3670,Z6244,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z823 1),(R Z4995 u100 100),Z7490,(R u1 Z823 1)⟩,⟨Z1773,Z5366,Z1773,Z1773⟩,⟨(R u116 Z2710 116),(R Z5730 u109 109),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨(R Z4064 u27 27),Z6430,(R Z4064 u27 27),(R Z4064 u27 27)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4313 u27 27),Z6750,(R Z165 u12 12)⟩,⟨Z1046,(R Z5100 u27 27),Z1046,Z1046⟩,⟨Z2038,(R (R Z5466 u27 27) u106 106),Z2038,Z2038⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z5849 u117 117) u127 127),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4532,Z6892,(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z5195,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z5561 u109 109),Z2243,Z2243⟩,⟨Z3505,Z6084,Z3505,Z3505⟩⟩,⟨⟨Z628,Z4918,Z7210,Z628⟩,⟨Z1585,(R Z5294 u117 117),Z1585,Z1585⟩,⟨Z2507,(R Z5661 u100 100),Z2507,Z2507⟩,⟨Z3735,(R Z6298 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z885,(R Z5016 u106 106),Z7574,Z885⟩,⟨Z1822,(R Z5386 u117 117),Z1822,Z1822⟩,⟨(R u126 Z2818 126),(R Z5759 u106 106),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4114,Z6480,Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4124,Z6504,(R u1 Z5 1)⟩,⟨Z897,(R Z5021 u109 109),Z7613,Z897⟩,⟨Z1831,(R Z5392 u109 109),Z1831,Z1831⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z5764 u106 106) u109 109) u117 117),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4322 u27 27) u100 100),Z6761,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5106,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2049,(R (R Z5471 u27 27) u106 106),Z2049,Z2049⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z5856 u127 127),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4558 u106 106) u109 109),Z6897,(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5201,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,Z5566,Z2250,Z2250⟩,⟨Z3524,(R Z6100 u55 55),Z3524,Z3524⟩⟩,⟨⟨(R Z650 u109 109),(R Z4927 u106 106),Z7241,(R Z650 u109 109)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5305,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2518 57),(R (R Z5667 u100 100) u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,(R Z6308 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4173 u117 117),Z6588,(R u65 Z26 65)⟩,⟨Z917,(R Z5050 u127 127),Z7707,Z917⟩,⟨(R Z1920 u117 117),Z5410,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2923 116),(R (R Z5784 u106 106) u117 117),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z289,(R Z4392 u109 109),(R Z6805 u55 55),Z289⟩,⟨Z1109,(R (R Z5128 u100 100) u106 106),Z1109,Z1109⟩,⟨(R Z2082 u100 100),(R (R (R Z5487 u27 27) u109 109) u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3341,Z5974,Z3341,Z3341⟩⟩,⟨⟨Z459,Z4600,(R Z6935 u80 80),Z459⟩,⟨Z1378,(R Z5223 u100 100),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5598 u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3582,Z6150,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z707 7),(R Z4955 u27 27),(R Z7295 u80 80),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R (R Z5323 u27 27) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z5687 u100 100),Z2613,Z2613⟩,⟨Z3827,Z6354,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4244,Z6644,(R u1 Z42 1)⟩,⟨(R u28 Z972 28),Z5071,Z7798,(R u28 Z972 28)⟩,⟨Z1969,(R Z5434 u27 27),Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R Z5806 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4440 u109 109),Z6849,(R u7 Z316 7)⟩,⟨Z1187,(R Z5151 u106 106),Z1187,Z1187⟩,⟨Z2196,Z5510,Z2196,Z2196⟩,⟨Z3388,Z6014,Z3388,Z3388⟩⟩,⟨⟨(R Z519 u27 27),Z4666,Z7018,(R Z519 u27 27)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R Z5257 u100 100) u127 127),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2418,Z5619,Z2418,Z2418⟩,⟨Z3642,Z6206,Z3642,Z3642⟩⟩,⟨⟨(R Z754 u80 80),(R Z4979 u100 100),(R (R Z7460 u55 55) u80 80),(R Z754 u80 80)⟩,⟨Z1735,(R Z5352 u100 100),Z1735,Z1735⟩,⟨Z2659,(R Z5712 u106 106),Z2659,Z2659⟩,⟨Z3875,Z6392,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4282 u109 109),Z6713,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5089 u27 27),(R Z7839 u55 55),(R u116 Z1009 116)⟩,⟨(R u71 Z2013 71),(R (R Z5451 u27 27) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),(R (R Z5831 u109 109) u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4478 u100 100),(R Z6877 u55 55),(R u7 Z338 7)⟩,⟨Z1224,(R Z5174 u117 117),Z1224,Z1224⟩,⟨Z2230,(R Z5534 u109 109),Z2230,Z2230⟩,⟨Z3469,Z6052,Z3469,Z3469⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4730 u127 127),Z7154,(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1497 u94 94),Z5278,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2461,(R Z5637 u127 127),Z2461,Z2461⟩,⟨Z3707,Z6262,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z853 65),Z5005,Z7508,(R u65 Z853 65)⟩,⟨Z1791,(R Z5375 u106 106),Z1791,Z1791⟩,⟨(R u116 (R Z2717 u100 100) 116),Z5736,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨(R Z4084 u106 106),(R Z6448 u55 55),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4140,Z6514,(R u1 Z13 1)⟩,⟨Z903,(R Z5029 u109 109),Z7627,Z903⟩,⟨(R Z1844 u52 52),(R (R Z5396 u109 109) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z5768 u106 106),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4340 u27 27) u109 109),Z6766,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5115 u100 100),Z1076,Z1076⟩,⟨Z2056,(R Z5475 u27 27),Z2056,Z2056⟩,⟨Z3318,(R Z5868 u127 127),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R Z4566 u106 106),Z6909,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5207 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z5579,Z2259,Z2259⟩,⟨Z3531,(R Z6112 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z654,(R Z4933 u117 117),Z7266,Z654⟩,⟨Z1614,Z5310,Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R (R (R Z5671 u100 100) u106 106) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,(R Z6322 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4189,Z6604,(R u65 Z30 65)⟩,⟨(R Z942 u27 27),(R Z5056 u127 127),(R Z7726 u55 55),(R Z942 u27 27)⟩,⟨Z1924,(R Z5417 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z5789 u109 109),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4407 u117 117),Z6811,Z293⟩,⟨(R Z1123 u94 94),(R Z5132 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5493 u27 27) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,Z5984,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z469 76),(R Z4620 u127 127),Z6946,(R u76 Z469 76)⟩,⟨Z1385,(R Z5234 u127 127),Z1385,Z1385⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5606,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3589,Z6170,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R Z4960 u27 27),Z7379,(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5338,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),(R (R Z5692 u100 100) u127 127),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3833,Z6366,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4250 u127 127),Z6660,(R u65 Z62 65)⟩,⟨(R u28 Z978 28),Z5075,Z7809,(R u28 Z978 28)⟩,⟨(R Z1975 u110 110),(R Z5438 u27 27),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2962 121),Z5814,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4444,Z6857,(R u71 Z320 71)⟩,⟨Z1198,(R (R Z5156 u106 106) u127 127),Z1198,Z1198⟩,⟨Z2206,Z5514,Z2206,Z2206⟩,⟨Z3415,(R Z6026 u55 55),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z525 76),Z4674,(R Z7052 u55 55),(R u76 Z525 76)⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨Z2434,(R Z5624 u127 127),Z2434,Z2434⟩,⟨Z3649,Z6216,Z3649,Z3649⟩⟩,⟨⟨(R Z781 u12 12),(R Z4983 u109 109),(R Z7465 u80 80),(R Z781 u12 12)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5356 u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 Z2696 116),(R (R Z5716 u106 106) u127 127),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3883,Z6408,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4292,Z6723,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5093 u27 27),Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R Z5455 u27 27),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),(R (R Z5837 u109 109) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4506 u100 100),Z6884,(R u7 Z342 7)⟩,⟨Z1228,Z5181,Z1228,Z1228⟩,⟨Z2236,(R Z5544 u106 106),Z2236,Z2236⟩,⟨Z3473,Z6070,Z3473,Z3473⟩⟩,⟨⟨Z599,Z4908,(R Z7169 u55 55),Z599⟩,⟨Z1555,(R Z5284 u127 127),Z1555,Z1555⟩,⟨Z2472,(R Z5646 u127 127),Z2472,Z2472⟩,⟨Z3713,Z6272,Z3713,Z3713⟩⟩,⟨⟨Z864,Z5009,Z7519,Z864⟩,⟨(R Z1813 u100 100),(R Z5379 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z5752 u127 127),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z4096,Z6464,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4154,Z6524,(R u1 Z17 1)⟩,⟨Z909,(R Z5033 u109 109),Z7669,Z909⟩,⟨Z1879,Z5400,Z1879,Z1879⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5772 u106 106),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4354 u27 27) u117 117),(R Z6786 u80 80),Z247⟩,⟨Z1088,(R Z5119 u109 109),Z1088,Z1088⟩,⟨Z2070,(R Z5479 u27 27),Z2070,Z2070⟩,⟨Z3322,Z5956,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),(R Z4584 u106 106),(R Z6916 u55 55),(R u65 Z424 65)⟩,⟨(R u28 Z1291 28),(R (R Z5212 u27 27) u106 106),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u76 Z2278 76),(R (R Z5588 u100 100) u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3547,Z6124,Z3547,Z3547⟩⟩,⟨⟨(R u46 Z670 46),(R Z4944 u109 109),Z7274,(R u46 Z670 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5315 u27 27) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2560,(R Z5675 u100 100),Z2560,Z2560⟩,⟨Z3787,(R Z6332 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4204,Z6614,(R u65 Z34 65)⟩,⟨Z952,(R Z5061 u100 100),Z7771,Z952⟩,⟨Z1931,(R (R Z5421 u27 27) u106 106),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R (R Z5795 u109 109) u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z298,Z4416,(R Z6817 u55 55),Z298⟩,⟨(R Z1128 u94 94),(R Z5138 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u46 Z2147 46),(R (R Z5498 u27 27) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3373,Z5998,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z480 76),(R Z4642 u109 109),Z6978,(R u76 Z480 76)⟩,⟨(R Z1390 u92 92),(R Z5239 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5611 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3609,Z6178,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4965 u27 27) u127 127),(R (R Z7422 u55 55) u80 80),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5343,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3854,Z6374,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4264,Z6676,(R u65 Z66 65)⟩,⟨(R u28 Z987 28),Z5079,Z7818,(R u28 Z987 28)⟩,⟨(R u7 Z1984 7),(R (R Z5442 u27 27) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z5819 u109 109) u117 117),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4452,(R Z6862 u55 55),(R u71 Z327 71)⟩,⟨Z1206,(R Z5164 u127 127),Z1206,Z1206⟩,⟨Z2213,(R Z5520 u127 127),Z2213,Z2213⟩,⟨Z3427,Z6036,Z3427,Z3427⟩⟩,⟨⟨Z538,Z4688,(R Z7074 u80 80),Z538⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5268 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5628 u109 109) u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3663,(R Z6236 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z811,(R Z4991 u100 100),(R (R Z7473 u55 55) u80 80),Z811⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5362 u100 100) u127 127),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u116 Z2703 116),(R Z5726 u109 109),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4050,Z6422,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4306,(R Z6730 u55 55),(R Z162 u12 12)⟩,⟨Z1038,(R Z5097 u27 27),Z1038,Z1038⟩,⟨Z2030,(R Z5462 u27 27),Z2030,Z2030⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5842 u127 127),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4516 u106 106),Z6888,(R u71 Z363 71)⟩,⟨(R Z1232 u87 87),Z5190,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2240,Z5552,Z2240,Z2240⟩,⟨Z3500,Z6078,Z3500,Z3500⟩⟩,⟨⟨Z621,(R Z4913 u109 109),Z7202,Z621⟩,⟨(R Z1579 u27 27),(R Z5290 u109 109),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z5652 u127 127),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3721,(R Z6292 u55 55),Z3721,Z3721⟩⟩,⟨⟨Z879,(R (R Z5013 u106 106) u109 109),(R Z7551 u55 55),Z879⟩,⟨Z1817,Z5383,Z1817,Z1817⟩,⟨(R u126 Z2813 126),(R Z5756 u106 106),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4104,Z6474,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4166,Z6576,(R u65 Z21 65)⟩,⟨Z913,(R Z5038 u117 117),(R Z7684 u55 55),Z913⟩,⟨Z1894,Z5405,Z1894,Z1894⟩,⟨Z2914,(R (R Z5779 u106 106) u117 117),Z2914,Z2914⟩⟩,⟨⟨Z269,(R Z4362 u27 27),Z6795,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),Z5124,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),(R (R Z5483 u27 27) u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3326,Z5966,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),Z4594,(R Z6931 u55 55),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5218 u27 27) u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u46 Z2299 46),(R Z5592 u100 100),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3563,Z6140,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4951 u127 127),(R Z7282 u55 55),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1659,(R (R Z5319 u27 27) u109 109),Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5680 u100 100) u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3805,(R Z6340 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4222 u109 109),(R Z6628 u55 55),(R u1 Z38 1)⟩,⟨(R Z968 u87 87),Z5066,Z7787,(R Z968 u87 87)⟩,⟨Z1957,(R Z5429 u27 27),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z5799,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4430 u106 106),Z6832,(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5146,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),(R Z5506 u27 27),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,Z6006,Z3382,Z3382⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4650,Z6988,(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1405 28),(R (R Z5248 u100 100) u106 106),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2404,(R Z5615 u106 106),Z2404,Z2404⟩,⟨Z3619,Z6188,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),(R Z4969 u106 106),(R Z7440 u80 80),(R u71 Z746 71)⟩,⟨Z1724,Z5347,Z1724,Z1724⟩,⟨Z2655,(R Z5708 u106 106),Z2655,Z2655⟩,⟨Z3861,Z6382,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4274 u106 106),Z6690,(R u65 Z70 65)⟩,⟨Z1002,(R Z5084 u117 117),Z7827,Z1002⟩,⟨(R u7 Z1995 7),(R (R Z5447 u27 27) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z5825 u109 109),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4464,(R Z6868 u55 55),Z334⟩,⟨Z1220,(R Z5170 u109 109),Z1220,Z1220⟩,⟨Z2221,(R Z5525 u100 100),Z2221,Z2221⟩,⟨Z3443,(R Z6044 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z581 76),(R Z4706 u127 127),(R Z7127 u55 55),(R u76 Z581 76)⟩,⟨Z1485,(R Z5274 u106 106),Z1485,Z1485⟩,⟨(R u46 Z2455 46),Z5633,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3689,Z6246,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z840 65),(R Z5000 u100 100),Z7494,(R u65 Z840 65)⟩,⟨Z1787,Z5367,Z1787,Z1787⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z5731 u109 109) u127 127),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4068,Z6432,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4316 u27 27),Z6751,(R Z166 u12 12)⟩,⟨Z1047,(R (R Z5101 u27 27) u127 127),Z1047,Z1047⟩,⟨Z2041,(R (R Z5467 u27 27) u106 106),Z2041,Z2041⟩,⟨(R u126 Z3197 126),Z5850,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4542,Z6893,(R u71 Z370 71)⟩,⟨(R u57 Z1254 57),(R Z5196 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2244,(R (R Z5562 u109 109) u117 117),Z2244,Z2244⟩,⟨Z3506,Z6086,Z3506,Z3506⟩⟩,⟨⟨Z631,Z4919,Z7224,Z631⟩,⟨Z1591,Z5295,Z1591,Z1591⟩,⟨(R u57 Z2509 57),(R (R Z5663 u100 100) u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,(R Z6300 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z887,(R (R Z5017 u106 106) u117 117),Z7584,Z887⟩,⟨Z1823,Z5388,Z1823,Z1823⟩,⟨(R Z2821 u117 117),(R (R Z5760 u106 106) u127 127),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4116,Z6484,Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4128,Z6506,(R u1 Z6 1)⟩,⟨Z899,Z5023,Z7615,Z899⟩,⟨Z1833,(R (R Z5393 u109 109) u117 117),Z1833,Z1833⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z5765 u106 106) u109 109),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4328 u27 27),(R Z6763 u55 55),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5107 u109 109),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2052,(R (R (R Z5472 u27 27) u106 106) u127 127),Z2052,Z2052⟩,⟨(R (R Z3234 u61 61) u64 64),Z5860,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4560 u106 106) u109 109),Z6898,(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5203,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,(R Z5568 u117 117),Z2253,Z2253⟩,⟨Z3527,Z6104,Z3527,Z3527⟩⟩,⟨⟨(R Z651 u109 109),Z4928,(R Z7247 u55 55),(R Z651 u109 109)⟩,⟨Z1606,(R Z5306 u127 127),Z1606,Z1606⟩,⟨(R u57 Z2522 57),(R (R (R Z5668 u100 100) u106 106) u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3776,(R Z6316 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4176 u117 117),Z6592,(R u65 Z27 65)⟩,⟨(R Z938 u27 27),(R Z5052 u117 117),Z7713,(R Z938 u27 27)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5413 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2928 u128 128),(R (R (R Z5785 u106 106) u117 117) u127 127),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z290,Z4404,Z6806,Z290⟩,⟨Z1114,(R Z5129 u100 100),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5488 u27 27),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z5976,Z3351,Z3351⟩⟩,⟨⟨Z460,Z4614,(R Z6942 u80 80),Z460⟩,⟨Z1379,(R Z5227 u109 109),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5600 u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3583,Z6152,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4956 u27 27) u106 106),(R Z7302 u80 80),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5324 u27 27),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z5688 u100 100),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3828,Z6356,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4246,(R Z6650 u55 55),(R u1 Z43 1)⟩,⟨Z973,(R Z5072 u127 127),Z7799,Z973⟩,⟨(R Z1971 u110 110),(R (R Z5435 u27 27) u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2959 121),Z5809,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4441,Z6851,(R u7 Z317 7)⟩,⟨Z1193,(R Z5152 u106 106),Z1193,Z1193⟩,⟨Z2198,(R Z5511 u106 106),Z2198,Z2198⟩,⟨Z3390,Z6016,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z520 76),Z4668,(R Z7021 u55 55),(R u76 Z520 76)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5258 u106 106),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨Z2420,Z5620,Z2420,Z2420⟩,⟨Z3644,Z6208,Z3644,Z3644⟩⟩,⟨⟨Z774,Z4980,(R Z7461 u80 80),Z774⟩,⟨Z1744,(R (R Z5353 u100 100) u106 106),Z1744,Z1744⟩,⟨Z2665,(R (R Z5713 u106 106) u117 117),Z2665,Z2665⟩,⟨Z3880,(R Z6398 u55 55),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4286,Z6714,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z1012 116),(R (R Z5090 u27 27) u100 100),(R Z7845 u55 55),(R u116 Z1012 116)⟩,⟨(R u71 Z2016 71),(R (R Z5452 u27 27) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R (R Z5833 u109 109) u117 117),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4486 u100 100),Z6878,(R u7 Z339 7)⟩,⟨Z1225,Z5175,Z1225,Z1225⟩,⟨Z2232,(R Z5538 u117 117),Z2232,Z2232⟩,⟨Z3470,Z6056,Z3470,Z3470⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4904,(R Z7157 u55 55),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1498 u94 94),(R Z5281 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2463,Z5638,Z2463,Z2463⟩,⟨Z3708,Z6264,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z854 65),Z5006,Z7514,(R u65 Z854 65)⟩,⟨Z1803,(R Z5376 u106 106),Z1803,Z1803⟩,⟨(R u116 (R Z2718 u100 100) 116),(R Z5737 u127 127),(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,⟨(R Z4090 u109 109),Z6452,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u100 100),Z6516,(R u1 Z14 1)⟩,⟨Z904,(R Z5030 u109 109),Z7639,Z904⟩,⟨Z1871,Z5397,Z1871,Z1871⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z5769 u106 106),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4342 u27 27),(R Z6778 u55 55),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5116,Z1077,Z1077⟩,⟨Z2058,(R Z5476 u27 27),Z2058,Z2058⟩,⟨Z3319,(R (R Z5871 u117 117) u127 127),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4570 u106 106),Z6910,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5208 u27 27),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u12 12),(R (R Z5583 u117 117) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3534,Z6114,Z3534,Z3534⟩⟩,⟨⟨Z657,(R Z4936 u127 127),Z7267,Z657⟩,⟨(R u28 Z1623 28),(R Z5311 u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2547 121),(R (R Z5672 u100 100) u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z6324 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4190,Z6606,(R u65 Z31 65)⟩,⟨(R Z943 u27 27),Z5057,Z7727,(R Z943 u27 27)⟩,⟨Z1925,(R Z5418 u27 27),Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R Z5790 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4408 u117 117),Z6813,Z294⟩,⟨(R Z1124 u94 94),(R (R Z5134 u100 100) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),(R (R Z5495 u27 27) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,Z5986,Z3357,Z3357⟩⟩,⟨⟨Z472,(R Z4624 u109 109),Z6947,Z472⟩,⟨Z1387,(R Z5235 u100 100),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5608 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3591,Z6172,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R Z4961 u27 27),(R Z7382 u55 55),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5340 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),(R Z5696 u100 100),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3835,Z6368,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4252 u127 127),Z6664,(R u65 Z63 65)⟩,⟨(R u28 Z981 28),(R Z5076 u100 100),(R Z7811 u55 55),(R u28 Z981 28)⟩,⟨(R Z1976 u110 110),(R (R Z5439 u27 27) u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2963 121),(R Z5816 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4446,Z6858,(R u71 Z322 71)⟩,⟨Z1200,Z5158,Z1200,Z1200⟩,⟨Z2207,(R Z5517 u117 117),Z2207,Z2207⟩,⟨Z3422,(R Z6028 u55 55),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z526 76),Z4676,Z7056,(R u76 Z526 76)⟩,⟨Z1458,Z5262,Z1458,Z1458⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5625 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3651,Z6224,Z3651,Z3651⟩⟩,⟨⟨Z782,Z4984,(R (R Z7467 u55 55) u80 80),Z782⟩,⟨(R Z1761 u100 100),(R Z5357 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2697 116),(R Z5717 u109 109),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3884,Z6416,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4294,Z6724,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,(R (R Z5094 u27 27) u109 109),Z1025,Z1025⟩,⟨(R u71 Z2022 71),(R (R Z5456 u27 27) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z5838,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4508 u100 100),Z6885,(R u7 Z343 7)⟩,⟨(R Z1229 u87 87),(R Z5182 u127 127),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2237,(R Z5549 u106 106),Z2237,Z2237⟩,⟨Z3488,Z6072,Z3488,Z3488⟩⟩,⟨⟨Z609,Z4910,Z7181,Z609⟩,⟨Z1557,(R Z5285 u109 109),Z1557,Z1557⟩,⟨Z2485,(R Z5648 u117 117),Z2485,Z2485⟩,⟨Z3716,Z6276,Z3716,Z3716⟩⟩,⟨⟨Z873,Z5010,Z7539,Z873⟩,⟨(R Z1814 u100 100),(R Z5380 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z5753 u106 106) u109 109),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z4098,Z6466,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4160 u109 109),(R Z6532 u55 55),(R u1 Z18 1)⟩,⟨Z910,(R Z5034 u109 109),(R Z7672 u55 55),Z910⟩,⟨Z1885,Z5401,Z1885,Z1885⟩,⟨(R u116 Z2905 116),(R (R Z5773 u106 106) u127 127),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z259,(R (R Z4356 u27 27) u117 117),(R Z6788 u80 80),Z259⟩,⟨(R (R Z1098 u30 30) u54 54),Z5120,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2071,(R (R Z5480 u27 27) u127 127),Z2071,Z2071⟩,⟨Z3323,Z5960,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4586 u106 106) u127 127),Z6918,(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),(R Z5213 u27 27),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2287 76),(R Z5589 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3548,Z6128,Z3548,Z3548⟩⟩,⟨⟨Z683,Z4945,Z7275,Z683⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5316 u27 27),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5676 u100 100) u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z6334 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,(R Z4206 u100 100),Z6616,Z35⟩,⟨Z958,(R Z5063 u106 106),Z7772,Z958⟩,⟨Z1937,(R (R Z5423 u27 27) u109 109),Z1937,Z1937⟩,⟨(R u121 Z2951 121),Z5796,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4422 u100 100),Z6823,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5140 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2149 46),(R Z5501 u27 27),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3375,Z6000,Z3375,Z3375⟩⟩,⟨⟨Z483,(R Z4644 u109 109),(R Z6981 u55 55),Z483⟩,⟨(R Z1391 u92 92),(R Z5243 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5612 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3610,Z6180,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),Z4966,(R (R Z7433 u55 55) u80 80),(R u7 Z725 7)⟩,⟨Z1706,(R Z5344 u109 109),Z1706,Z1706⟩,⟨(R u116 Z2649 116),(R Z5705 u100 100),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3858,Z6376,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4266 u100 100),Z6680,(R u65 Z67 65)⟩,⟨Z997,(R Z5080 u109 109),Z7823,Z997⟩,⟨(R u7 Z1986 7),(R (R (R Z5444 u27 27) u100 100) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5820 u109 109),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4458,Z6864,(R u71 Z329 71)⟩,⟨Z1207,(R Z5165 u109 109),Z1207,Z1207⟩,⟨Z2216,(R (R Z5522 u100 100) u106 106),Z2216,Z2216⟩,⟨Z3428,Z6038,Z3428,Z3428⟩⟩,⟨⟨Z545,(R Z4696 u117 117),(R (R Z7081 u55 55) u80 80),Z545⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5269 u106 106) u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),(R Z5630 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3666,Z6238,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4992 u100 100) u106 106),(R (R Z7482 u55 55) u80 80),(R u1 Z814 1)⟩,⟨Z1765,(R Z5363 u106 106),Z1765,Z1765⟩,⟨(R u116 Z2705 116),(R (R Z5728 u109 109) u117 117),(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z4056,Z6424,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4308,Z6748,(R Z163 u12 12)⟩,⟨Z1041,(R (R Z5098 u27 27) u117 117),Z1041,Z1041⟩,⟨Z2035,(R (R Z5464 u27 27) u106 106),Z2035,Z2035⟩,⟨(R u116 Z3105 116),Z5844,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4518,Z6889,(R u71 Z364 71)⟩,⟨(R Z1233 u87 87),(R Z5192 u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2241,Z5557,Z2241,Z2241⟩,⟨Z3501,Z6080,Z3501,Z3501⟩⟩,⟨⟨Z623,Z4914,Z7207,Z623⟩,⟨Z1580,(R (R Z5291 u109 109) u127 127),Z1580,Z1580⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z5653 u100 100) u106 106),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3722,(R Z6294 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z882,(R Z5014 u106 106),Z7558,Z882⟩,⟨Z1819,Z5384,Z1819,Z1819⟩,⟨(R u126 Z2815 126),(R (R Z5757 u106 106) u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4108 u117 117),Z6476,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4168,Z6580,(R u65 Z22 65)⟩,⟨Z914,Z5040,Z7701,Z914⟩,⟨Z1897,Z5406,Z1897,Z1897⟩,⟨(R u116 Z2916 116),(R Z5780 u106 106),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z270,(R (R Z4366 u27 27) u127 127),Z6799,Z270⟩,⟨Z1103,Z5125,Z1103,Z1103⟩,⟨(R Z2078 u100 100),(R (R (R Z5484 u27 27) u109 109) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3328,Z5968,Z3328,Z3328⟩⟩,⟨⟨Z436,Z4595,(R Z6932 u80 80),Z436⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5220 u27 27),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u46 Z2304 46),(R Z5593 u100 100),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3564,Z6142,Z3564,Z3564⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4952 u27 27),(R Z7286 u55 55),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5320 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2599 116),(R (R Z5684 u100 100) u109 109),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3806,(R (R Z6348 u55 55) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u109 109),Z6632,(R u1 Z39 1)⟩,⟨(R Z969 u87 87),Z5068,(R Z7790 u55 55),(R Z969 u87 87)⟩,⟨Z1962,(R (R Z5431 u27 27) u100 100),Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z5800,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4432 u106 106),Z6834,(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R Z5148 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R (R Z5507 u27 27) u127 127),Z2189,Z2189⟩,⟨Z3384,Z6008,Z3384,Z3384⟩⟩,⟨⟨(R Z515 u12 12),Z4652,(R Z6991 u55 55),(R Z515 u12 12)⟩,⟨(R u28 Z1407 28),(R Z5249 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2407,(R (R Z5616 u106 106) u127 127),Z2407,Z2407⟩,⟨Z3620,Z6192,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),(R Z4971 u109 109),(R (R Z7443 u55 55) u80 80),(R u71 Z748 71)⟩,⟨Z1726,(R Z5348 u117 117),Z1726,Z1726⟩,⟨Z2656,(R (R Z5709 u106 106) u109 109),Z2656,Z2656⟩,⟨Z3862,Z6384,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4276 u106 106),(R Z6698 u55 55),(R u65 Z71 65)⟩,⟨(R u116 Z1003 116),Z5086,(R Z7829 u55 55),(R u116 Z1003 116)⟩,⟨(R u71 Z2007 71),(R (R Z5448 u27 27) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z5826 u109 109),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4466 u127 127),Z6869,(R u7 Z335 7)⟩,⟨Z1221,(R (R Z5171 u109 109) u127 127),Z1221,Z1221⟩,⟨Z2222,(R Z5529 u100 100),Z2222,Z2222⟩,⟨Z3445,Z6046,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z587 76),(R Z4712 u117 117),Z7149,(R u76 Z587 76)⟩,⟨Z1487,(R Z5275 u106 106),Z1487,Z1487⟩,⟨(R u46 Z2456 46),(R Z5634 u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3690,Z6248,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z843 65),(R Z5002 u106 106),Z7496,(R u65 Z843 65)⟩,⟨Z1788,Z5371,Z1788,Z1788⟩,⟨(R u116 Z2714 116),Z5732,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z4070,Z6436,Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4318 u27 27),Z6756,(R u76 Z181 76)⟩,⟨Z1049,Z5102,Z1049,Z1049⟩,⟨Z2042,(R (R Z5468 u27 27) u106 106),Z2042,Z2042⟩,⟨(R u126 Z3204 126),(R Z5851 u127 127),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4548,Z6894,(R Z386 u80 80)⟩,⟨(R u121 Z1265 121),(R Z5198 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,(R Z5563 u109 109),Z2245,Z2245⟩,⟨Z3519,Z6090,Z3519,Z3519⟩⟩,⟨⟨Z646,Z4921,(R Z7226 u55 55),Z646⟩,⟨(R (R Z1601 u87 87) u127 127),Z5296,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2512 57),(R (R (R Z5664 u100 100) u106 106) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,(R Z6302 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z888,(R Z5018 u106 106),Z7585,Z888⟩,⟨Z1825,(R Z5389 u127 127),Z1825,Z1825⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5761 u106 106) u109 109),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4121,(R Z6492 u55 55),Z4121,Z4121⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40183 ok40183)
