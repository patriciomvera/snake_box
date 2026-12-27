import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 123156108116112) (lf 102266124582956) (lf 123156108116112) (lf 123156108116112)) (node (lf 13624729795) (lf 891787499989942280) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 792723701350400036) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 756683911430455428) (lf 3359091) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128487) (lf 8412553067204515938358) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 882782500161093644) (lf 57729796874249) (lf 57729796874249)) (node (lf 135255434215622) (lf 7969903263730184568880) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 1812127763) (lf 8855139800492854706200) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (node (lf 62127843385361) (lf 7969903248337021779988) (lf 62127843385361) (lf 62127843385361)) (node (lf 16174940336) (lf 122053173510238) (lf 16174940336) (lf 16174940336))) (node (node (lf 119307280490633) (lf 8412535038512355262492) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322663) (lf 6124985639985762959368) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917878962176198) (lf 7453250302382673575962) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326223))) (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 6124985642184786214924) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179297) (lf 7453277330577507614758) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318121824393) (lf 9371972910223507357750) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206509461699) (lf 855765297221779476) (lf 129206509461699) (lf 129206509461699)) (node (lf 13282160193960349040712) (lf 8191246185913173721150) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980840614172431630340) (lf 8264952076524132401176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62125695672361) (lf 8855446079352376918102) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898653840) (lf 87967909806102) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523800663)) (node (node (lf 102265051635858) (lf 8855464061865049227292) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638576115739) (lf 999873890375352328) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622509781) (lf 7969930273233320935450) (lf 123709622509781) (lf 123709622509781)) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 8264961099116549947444) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151012419) (lf 972854491231731724) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789603) (lf 909818391173873702) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187975) (lf 12080701492) (lf 1187975) (lf 1187975)) (node (lf 129204361732267) (lf 131953878499386) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 7305631310497920057364) (lf 114912724082829) (lf 114912724082829)) (node (lf 876645) (lf 891820485338775620) (lf 876645) (lf 876645))) (node (node (lf 7822230220957885309074) (lf 8265105198911463276568) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1080961229026295952) (lf 9372026973210245202010) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1744981) (lf 972881979022753814) (lf 1744981) (lf 1744981)) (lf 1720444884563509310)) (node (node (lf 10537361557) (lf 8633895973994342301736) (lf 10537361557) (lf 10537361557)) (node (lf 102266662387868) (lf 7969732104954111623176) (lf 102266662387868) (lf 102266662387868)) (node (lf 122610245066907) (lf 792721502327144480) (lf 122610245066907) (lf 122610245066907)) (lf 3227943))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 9371900851529957670964) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 7453232280287582666764) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369781412) (lf 891806192090267690) (lf 15369781412) (lf 15369781412))) (node (node (lf 5436088337) (lf 1144034161180262490) (lf 5436088337) (lf 5436088337)) (node (lf 3020251149) (lf 15704342600) (lf 3020251149) (lf 3020251149)) (node (lf 6375989319) (lf 7453277320681902964756) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 972886378545872966) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214797335) (lf 126454038577176) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 999917870841004054) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 6375858207) (lf 8486466136592473571368) (lf 6375858207) (lf 6375858207)) (node (lf 139650796044462) (lf 7305766411889671651336) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364451359) (lf 909815092638990368) (lf 69825364451359) (lf 69825364451359)) (lf 3424565)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1035922479140896812) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 909801898902110216) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621446862) (lf 882795694300626980) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 8412634131997808754742) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 7674755338759085572108) (lf 1663051) (lf 1663051)) (node (lf 135255433986214) (lf 972874283515314224) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 12013756563) (lf 92369177608216) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 8486529211176512684116) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 936830093333495828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 811091)) (node (node (lf 118757524668552) (lf 102265050841116) (lf 118757524668552) (lf 118757524668552)) (node (lf 135252212596902) (lf 7305577260705321746440) (lf 135252212596902) (lf 135252212596902)) (node (lf 1108007568553951430) (lf 792718203792261146) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293461))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 8855446056262632734764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 7231790286609372577804) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709958062240) (lf 7305766428382346068006) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 918828891648401540) (lf 810731504870522904) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792726454291169416) (lf 139650191573046) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053955576194228418) (lf 972858889278242836) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13282160193960214593576) (lf 7969903271426765963326) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695639569) (lf 126458199326806) (lf 62125695639569) (lf 62125695639569)) (node (lf 6107619411) (lf 972867685371379734) (lf 6107619411) (lf 6107619411)) (lf 7986667575)) (node (node (lf 119859250946194) (lf 128653330300956) (lf 119859250946194) (lf 119859250946194)) (node (lf 1414162721943142426) (lf 7969687068957837836296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123159866687700) (lf 972862189290061850) (lf 123159866687700) (lf 123159866687700)) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3293535) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 8264979113515059462196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 7305604284502109274124) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 999890383721447462) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 100064618414134) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 1053954470104891464) (lf 129204361715875) (lf 129204361715875)) (node (lf 936861435992506508) (lf 7305649324896429572116) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 925773) (lf 936856481612562500) (lf 925773) (lf 925773))) (node (node (lf 30238650343447) (lf 8265123213309972791320) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 9371972933313251541088) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 909834881834975254) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17114579134)) (node (node (lf 10805813389) (lf 102265856147496) (lf 10805813389) (lf 10805813389)) (node (lf 4228341791) (lf 7010510420318724866056) (lf 4228341791) (lf 4228341791)) (node (lf 122060489244826) (lf 855771897110446112) (lf 122060489244826) (lf 122060489244826)) (lf 3162411))) (node (node (node (lf 40133852209157) (lf 3506535) (lf 40133852209157) (lf 40133852209157)) (node (lf 6715398561535624495238) (lf 123157382692916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 7453250294686092181516) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273482279) (lf 909820590599782442) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 11611234469) (lf 117661435084876) (lf 11611234469) (lf 11611234469)) (node (lf 14027448519) (lf 7453340371076686266388) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 7969930299621600002122) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 6715371533333206204444) (lf 5972893719) (lf 5972893719)) (node (lf 1387137825643986964) (lf 139654083887216) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 6125039693076896153626) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 2214830097) (lf 123156577386536) (lf 2214830097) (lf 2214830097)) (node (lf 516129) (lf 855758702970912776) (lf 516129) (lf 516129)) (node (lf 105785658228184424664186910) (lf 972865487422292000) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3359035)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 8412634126500250615852) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 8191327221019652587528) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690018337) (lf 7674755351953225105444) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766629) (lf 116560447045686) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385855918090) (lf 7969930265536739541004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 57731273498665) (lf 7453367415764194721854) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 29139004497941) (lf 7895981166252251250712) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 720660604922314774) (lf 132506252353741) (lf 132506252353741)) (lf 2023635)) (node (node (lf 50031738724379) (lf 8043735265026314502172) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421737) (lf 666607518621007880) (lf 3691421737) (lf 3691421737)) (node (lf 48934106603545) (lf 8191210137324945391642) (lf 48934106603545) (lf 48934106603545)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130211) (lf 125355869110316) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878448541828) (lf 7969660049559096819724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 7453367402570055188518) (lf 1859683) (lf 1859683))) (node (node (lf 253969) (lf 954848891969896476) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7231817312605183361044) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 936853183077679166) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525703317) (lf 9371783742546483036184) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849705) (lf 139652339056726) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916739) (lf 792726996127137814) (lf 14295916739) (lf 14295916739)) (lf 16577781975)) (node (node (lf 15944730714125) (lf 7527046293573482151976) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 7231844327605877866504) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159866671256) (lf 7453232291282698944544) (lf 123159866671256) (lf 123159866671256)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 963869282075738164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 7010483400919983849484) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778806341) (lf 7231979454286396899370) (lf 6778806341) (lf 6778806341))) (node (node (lf 1140957193) (lf 1105992) (lf 1140957193) (lf 1140957193)) (node (lf 1053937981860438178) (lf 14362001480) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1695823) (lf 6494001592850987663380) (lf 1695823) (lf 1695823)) (node (lf 630829) (lf 909835983359918150) (lf 630829) (lf 630829))) (node (node (lf 84023517546404981246148614) (lf 8412724187497681911832) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 9372026976508780085344) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 972886377069330454) (lf 119311307530437) (lf 119311307530437)) (lf 3195139)) (node (node (lf 2214846487) (lf 1035920280117641256) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705591) (lf 7453250292487068925960) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 7453376406470775062560) (lf 53332690034775) (lf 53332690034775)) (lf 3309867))) (node (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 125356405981236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 792710507210866700) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 7969849220534656024624) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940553) (lf 17046757502) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 8855464088253328293964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 7453367392674450538516) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 111058057232458) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945329673) (lf 8412490002516081475612) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517749035156) (lf 6124949611188743929864) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110882003) (lf 7231844337501482516506) (lf 122610110882003) (lf 122610110882003)) (lf 3260685)) (node (node (lf 87046200935750735069642768) (lf 131952670539816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 7674728314962298044424) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 7453232293481722200100) (lf 123710025195727) (lf 123710025195727)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8412670155297269645356) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 666609712141336588) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 8191327236412815376420) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57727649128457) (lf 8634085132875273601078) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206509478091) (lf 972854492708667404) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454227529) (lf 882809987951788094) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46731190509573) (lf 8855211858086892765208) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226791) (lf 8412697199984778100822) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670284) (lf 999883785980035094) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1728691)) (node (node (lf 85232590957989897410068490) (lf 8412724189696705167388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434201) (lf 891787497707847688) (lf 434201) (lf 434201)) (node (lf 53332287332425) (lf 7674755346455666966554) (lf 53332287332425) (lf 53332287332425)) (lf 3195163))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 128654404042796) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 738667307118805004) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 8191246172719034187814) (lf 6913024067) (lf 6913024067))) (node (node (lf 385055) (lf 11543830572) (lf 385055) (lf 385055)) (node (lf 90068884532267570048622602) (lf 8855464078357723643962) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 693635713455046676) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772237994) (lf 104460987465790) (lf 15772237994) (lf 15772237994))) (node (node (lf 117108525670533) (lf 8265096191712208519192) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030800529) (lf 8855464095949909688410) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134419) (lf 972874282441244694) (lf 14430134419) (lf 14430134419)) (lf 2089087)) (node (node (lf 1279038238836817932) (lf 94569274638376) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1532061) (lf 7969714090555602108424) (lf 1532061) (lf 1532061)) (node (lf 1558297154224275482) (lf 7969759139746015428640) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227941))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 112162266251316) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575865442438) (lf 7969714092754625363980) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 6778560549) (lf 855777395071238186) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731785) (lf 14362001419) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 1080989262411497544) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 7305676346494193844244) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 936857581124190278) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 18143619768341) (lf 8486529178191163850776) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 128658162139236) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708356) (lf 936859778536783894) (lf 118761551708356) (lf 118761551708356)) (lf 3318163)) (node (node (lf 4228112411) (lf 8855355982071061905448) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866543) (lf 7969786148149640167432) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701855) (lf 891800694532128800) (lf 69825498701855) (lf 69825498701855)) (lf 3244337))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (node (lf 22542605918217) (lf 128654940913716) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 7969849200743446724620) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 7453367408067613327408) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7674638256168252833928) (lf 6862891440528599253016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 128656551526476) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 7969885233938512265236) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974480) (lf 999913473465630800) (lf 1974480) (lf 1974480))) (node (node (lf 5972959257) (lf 8264952078723155656732) (lf 5972959257) (lf 5972959257)) (node (lf 3691307031) (lf 630578721601978376) (lf 3691307031) (lf 3691307031)) (node (lf 135804250415303) (lf 7453223280784909303834) (lf 135804250415303) (lf 135804250415303)) (lf 3211535)) (node (node (lf 123705863905425) (lf 100067101294636) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 7453376393276635529224) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 7453250307880231714852) (lf 140202833862863) (lf 140202833862863)) (lf 3309887))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 123156108083344) (lf 9371783753541599313964) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 7674755336560062316552) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973774) (lf 7231979450987862016036) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 756688309476966532) (lf 3391859) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2751782921) (lf 102266795671606) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745161) (lf 7969885229540465754124) (lf 57730333745161) (lf 57730333745161)) (node (lf 135255434215590) (lf 909823888732012592) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 10403094675) (lf 85772107743256) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 909808495569223700) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974947)) (node (node (lf 119307817394313) (lf 8633895967397272535068) (lf 119307817394313) (lf 119307817394313)) (node (lf 104465887019174) (lf 6493920521460625080328) (lf 104465887019174) (lf 104465887019174)) (node (lf 1108007568621101266) (lf 7969759136447480545306) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3178773))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 6272559594774731063308) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 7969786164642314584102) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318121808009) (lf 126456051843126) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314800843) (lf 882786895388655636) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 891817186803892286) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840616371454885892) (lf 98966247473176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7583703085) (lf 123159664394326) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 765702099425329174) (lf 1728595) (lf 1728595)) (lf 8523800631)) (node (node (lf 119857237680274) (lf 125354795368476) (lf 119857237680274) (lf 119857237680274)) (node (lf 34638576050203) (lf 74773770190856) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441764505) (lf 936833392271032346) (lf 119311441764505) (lf 119311441764505)) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3162463) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 8412535051706494795828) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 6125012663782550487052) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772475619) (lf 909818391576526886) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 12080021515) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 7453205263087864905748) (lf 112713566560397) (lf 112713566560397)) (node (lf 876621) (lf 891820485741428804) (lf 876621) (lf 876621))) (node (node (lf 7822230218758660702340) (lf 8412679151501408124952) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961228892078224) (lf 139652607492186) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 46734814781461) (lf 999903577189629974) (lf 46734814781461) (lf 46734814781461)) (lf 17114775774)) (node (node (lf 10537361549) (lf 100066832859176) (lf 10537361549) (lf 10537361549)) (node (lf 1564735) (lf 8191093033839028895752) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 7231979448788838760480) (lf 122610245001371) (lf 122610245001371)) (lf 3260711))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 117659824472116) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 7969741114352389636108) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909249589412) (lf 7674755355251759988778) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5436219409) (lf 15033491552) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 16107044936) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 7969786154746709934100) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 999907975907491910) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 48930482233367) (lf 128653061865496) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187621) (lf 139653412798566) (lf 3557187621) (lf 3557187621)) (node (lf 52232775721031) (lf 118754235842582) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 1318945) (lf 117659019165736) (lf 1318945) (lf 1318945)) (node (lf 139650796011694) (lf 7453340364479616499720) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825364418639) (lf 909815093041643552) (lf 69825364418639) (lf 69825364418639)) (lf 3506485)))) (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1053936877918814252) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 7969930263337716285448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088654) (lf 7969885242734605287460) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 352267) (lf 3539315) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 112162400469046) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 7969903243938975268876) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108012517094375590) (lf 972874283917967408) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 6715389545532692463640) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 8855464092651374805076) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 8191327227616722354196) (lf 123709085573325) (lf 123709085573325)) (lf 679987)) (node (node (lf 118757994471560) (lf 1008892084880998428) (lf 118757994471560) (lf 118757994471560)) (node (lf 135252682399910) (lf 7453151213295266594824) (lf 135252682399910) (lf 135252682399910)) (node (lf 1777753) (lf 7231979445490303877146) (lf 1777753) (lf 1777753)) (lf 3162391))) (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414891845003001860) (lf 123156845821996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 7305577262904345001996) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709957996704) (lf 7453340380972290916390) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 918828892453732493) (lf 954846692946640920) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 92919873962120) (lf 12482838586) (lf 92919873962120) (lf 92919873962120)) (node (lf 1053962173398221003) (lf 81370839957524) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925227) (lf 909831585313407038) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 7822257240352062128152) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 128657222615126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 891803990382395414) (lf 6107586627) (lf 6107586627)) (lf 17114783975)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 12819325099) (lf 6125039683181291503624) (lf 12819325099) (lf 12819325099)) (node (lf 1008925627905638552) (lf 84669778165786) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8412553066105004310580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 7453178237092054122508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 999890384124100646) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 1080976068271767624) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968260748) (lf 7453223277486374420500) (lf 114362968260748) (lf 114362968260748)) (node (lf 925741) (lf 8191327254005001420868) (lf 925741) (lf 925741))) (node (node (lf 47830836387863) (lf 8634058094784834912280) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 126458870415456) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 936856480001851414) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 140204243140798)) (node (node (lf 10537312397) (lf 9371783751342576058408) (lf 10537312397) (lf 10537312397)) (node (lf 8523341883) (lf 7453232278088559411208) (lf 8523341883) (lf 8523341883)) (node (lf 122060489179290) (lf 855771897513099296) (lf 122060489179290) (lf 122060489179290)) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 8486529193584326639668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 7305703363693911605260) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 8191327239711350259754) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940557) (lf 15435874315) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 119860458373196) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 7969849205141493235732) (lf 14966989007) (lf 14966989007)) (node (lf 7584210993) (lf 8191327257303536304202) (lf 7584210993) (lf 7584210993))) (node (node (lf 18143619751945) (lf 8264898035527627112476) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170917) (lf 5460866824533992112136) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151174) (lf 6272613645666841002010) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178765)) (node (node (lf 6509830173) (lf 125355600674856) (lf 6509830173) (lf 6509830173)) (node (lf 4228259873) (lf 855758703373565960) (lf 4228259873) (lf 4228259873)) (node (lf 105785658228184424664121374) (lf 972865487824945184) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391803)))) (node (node (node (node (lf 548899) (lf 3408201) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 8633995055385167888428) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 972852293282758664) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 7969903257133114802212) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 117659958689846) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 936825695689637900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243913) (lf 7674728344649111994430) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46731190542357) (lf 8043555118842196099096) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 855768595756695574) (lf 123709085556881) (lf 123709085556881)) (lf 2023603)) (node (node (lf 50031738740763) (lf 116558702215196) (lf 50031738740763) (lf 50031738740763)) (node (lf 450601) (lf 720650709317632008) (lf 450601) (lf 450601)) (node (lf 53332287348809) (lf 882790196339834906) (lf 53332287348809) (lf 53332287348809)) (lf 3293463))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 9371972904725949218860) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 8191020978444014092300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913040483) (lf 8191237165519779430438) (lf 6913040483) (lf 6913040483))) (node (node (lf 385041) (lf 10470088732) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 117660227125306) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 7305604288900155785236) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 8191327250706466537534) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 99516071190661) (lf 10201137176) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318390276241) (lf 8412724223781565628506) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916691) (lf 909820588183601174) (lf 14295916691) (lf 14295916691)) (lf 16577781943)) (node (node (lf 18143888187405) (lf 8264916056523206393896) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 7305631303900850290696) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 7969741125347505913888) (lf 1794139) (lf 1794139)) (lf 3326241))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 12080185396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 7231844329804901122060) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6778806309) (lf 7453340383171314171946) (lf 6778806309) (lf 6778806309))) (node (node (lf 2214731789) (lf 14228185172) (lf 2214731789) (lf 2214731789)) (node (lf 1053944579064430763) (lf 14630469704) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465227) (lf 7453232284685629177876) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 909835983762571334) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279848181766) (lf 8634085116382599184408) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 139653010145376) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 999907975236206614) (lf 119311307530389) (lf 119311307530389)) (lf 3227907)) (node (node (lf 4228128799) (lf 1080956277062434856) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 7010555456314998652936) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034767) (lf 7969885240535582031904) (lf 53332690034767) (lf 53332690034767)) (lf 3326251))) (node (node (node (lf 79791760605869319544422404) (lf 3162479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 9371972909123995729972) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 7231979437793722482700) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808365607) (lf 855780693203468336) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879587985) (lf 6198808653873847435288) (lf 11879587985) (lf 11879587985)) (node (lf 11879686285) (lf 125358016593996) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 7969876226739257507860) (lf 1712209) (lf 1712209)) (node (lf 7584161841) (lf 8191327260602071187536) (lf 7584161841) (lf 7584161841))) (node (node (lf 5972893717) (lf 8855211860285916020764) (lf 5972893717) (lf 5972893717)) (node (lf 1499191) (lf 6493884492663606050824) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 7305631313796454940698) (lf 119311441748167) (lf 119311441748167)) (lf 3293453)) (node (node (lf 88521223381137) (lf 139649252048936) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 7969876220142187741192) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 747687705076613156) (lf 140202833862875) (lf 140202833862875)) (lf 3211583)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 8855392013067104190508) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 5682263784414951669772) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 972867686445547556) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 7046766601) (lf 123157516910646) (lf 7046766601) (lf 7046766601)) (node (lf 120410282221763) (lf 76973196771340) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227497) (lf 7453376422963449479230) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46732801187861) (lf 94568200896536) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8855419057754612645974) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 855771894291628054) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 135255098540210)) (node (node (lf 120407060603027) (lf 8634085118581622439964) (lf 120407060603027) (lf 120407060603027)) (node (lf 335897) (lf 909801896485765128) (lf 335897) (lf 335897)) (node (lf 53332287332377) (lf 7969903251635556663322) (lf 53332287332377) (lf 53332287332377)) (lf 3244315))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 131952938975276) (lf 99517145063557) (lf 99517145063557)) (node (lf 56629748359235) (lf 765688905285681164) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023779) (lf 7674755353052736733222) (lf 15504023779) (lf 15504023779))) (node (node (lf 647199) (lf 819754097288069172) (lf 647199) (lf 647199)) (node (lf 90068884532266470469812234) (lf 125356808634426) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5167996941) (lf 6125039689778361270292) (lf 5167996941) (lf 5167996941)) (node (lf 129207784521898) (lf 7674737355146901635140) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (node (lf 797232803100295312) (lf 125358956118106) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569923) (lf 882809985133166614) (lf 14698569923) (lf 14698569923)) (lf 69826438225983)) (node (node (lf 88521223397525) (lf 98967321215016) (lf 88521223397525) (lf 88521223397525)) (node (lf 1482925) (lf 720650714149552136) (lf 1482925) (lf 1482925)) (node (lf 1558297154224209946) (lf 7231916398394055458848) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309861))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 8043735278220454035508) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489704943750) (lf 7453223273088327909388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134550210374361710628) (lf 7453367404769078444074) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288473609) (lf 1144031962157006934) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 15301640264) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 7453250299084138692628) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 936857581526843462) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 13745439023113) (lf 8855464059666025971736) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708308) (lf 972888576092618774) (lf 118761551708308) (lf 118761551708308)) (lf 3350935)) (node (node (lf 6375596059) (lf 112161460944936) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833775) (lf 792708308187611144) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909938767) (lf 7674755349754201849888) (lf 52232909938767) (lf 52232909938767)) (lf 3309873))) (node (node (node (lf 92919001391241) (lf 3309935) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241189) (lf 131953475846196) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 855760901994168332) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118569510) (lf 7969885249331675054128) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1204243) (lf 702645109585575960) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 131955086458956) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 8191246162823429537812) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974448) (lf 999917871512141912) (lf 1974448) (lf 1974448))) (node (node (lf 5972893705) (lf 98966515908636) (lf 5972893705) (lf 5972893705)) (node (lf 7986405415) (lf 666607513118081032) (lf 7986405415) (lf 7986405415)) (node (lf 122609976631495) (lf 7969732114849716273178) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 88521156264080) (lf 9371765739143089799212) (lf 88521156264080) (lf 88521156264080)) (node (lf 13624713411) (lf 7674737322161552801800) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 7305703376888051138596) (lf 122610245099727) (lf 122610245099727)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 918828887084433452) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 7969903241739952013320) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621479638) (lf 7453340379872779288612) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 756688309946753158) (lf 3424627) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7046766631) (lf 963870381587365942) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877828) (lf 8191246158425383026700) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 127008761233574) (lf 7969930285327948841008) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 12013707411) (lf 9371648634557661675544) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 9371927890719907987540) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 909808495971876884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 974931)) (node (node (lf 87971199090824) (lf 100066027552796) (lf 87971199090824) (lf 87971199090824)) (node (lf 1107989974220161190) (lf 7010429355525432049672) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108004270019068102) (lf 7453277323980437848090) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 119858310889516) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 6493920523659648335884) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 792724800862027814) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 774704907479523460) (lf 702645113813434392) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 792726454291169416) (lf 128655075131446) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314768067) (lf 891794094777614356) (lf 129207314768067) (lf 129207314768067)) (node (lf 13282128667113555558440) (lf 891817187206545470) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321931657363) (lf 9371756720948718764056) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672337) (lf 125358687682646) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 792723697592205334) (lf 5839167571) (lf 5839167571)) (lf 7986798679)) (node (node (lf 119859250954395) (lf 9371972895929856196636) (lf 119859250954395) (lf 119859250954395)) (node (lf 1414164371814629418) (lf 5903651732698609958920) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622509721) (lf 8191327230915257237530) (lf 123709622509721) (lf 123709622509721)) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 100067638165556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 7010456379322219577356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 8191327237512327004198) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 1144013270459334708) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 1008918473160097864) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 7969714097152671875092) (lf 114912724033677) (lf 114912724033677)) (node (lf 876589) (lf 7674755369545411149892) (lf 876589) (lf 876589))) (node (node (lf 7822230220957683957892) (lf 117657945423896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 8855464099248444571744) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 104460584468502) (lf 48933972254741) (lf 48933972254741)) (lf 17114775742)) (node (node (lf 88521223348365) (lf 9371765736944066543656) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 738665112659066888) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 7453340377673756033056) (lf 120410684874907) (lf 120410684874907)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 119858847760436) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 747674510937079820) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369535652) (lf 7969903260431649685546) (lf 15369535652) (lf 15369535652))) (node (node (lf 9731940489) (lf 1144037459715145824) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 17046683720) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 792714905257377812) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 999907976310145094) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1677910025) (lf 131951596797976) (lf 1677910025) (lf 1677910025)) (node (lf 3557187605) (lf 131957099724906) (lf 3557187605) (lf 3557187605)) (node (lf 52232775720983) (lf 7382827030) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 2214830105) (lf 119858042454056) (lf 2214830105) (lf 2214830105)) (node (lf 1144019321196298414) (lf 7674701293364533772296) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364418591) (lf 7969930276531855818784) (lf 69825364418591) (lf 69825364418591)) (lf 3522869)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 1080958476085690412) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 8191291192222633558024) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 8191246171619522560036) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 57727649128485) (lf 8265096208204882935862) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979639883) (lf 909804097522712588) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 96764406071344) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 945853788618653843) (lf 6862963498122637312024) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595533) (lf 972858890352525332) (lf 132505178595533) (lf 132505178595533)) (lf 1666396739890462770)) (node (node (lf 972865490711117960) (lf 10469572636) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220161190) (lf 7674512142180183867400) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 7453340374375221149722) (lf 53332287348821) (lf 53332287348821)) (lf 3211543))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 8634103141776224976940) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026937276964839618) (lf 7453151215494289850380) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1013431976446263456) (lf 855775195645329446) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 918828892453707908) (lf 10201653272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 96768366002312) (lf 112162668904506) (lf 96768366002312) (lf 96768366002312)) (node (lf 1053962173263995074) (lf 6125012668180596998164) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7449960523) (lf 7969930293024530235454) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136283283) (lf 8633913979596758794264) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 131955757547606) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 909818389160312854) (lf 14430150867) (lf 14430150867)) (lf 17114783959)) (node (node (lf 18143888236565) (lf 139648446742556) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325083) (lf 6493974564656153624584) (lf 12819325083) (lf 12819325083)) (node (lf 119311374647448) (lf 7453223284083444187168) (lf 119311374647448) (lf 119311374647448)) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 7969687071156861091852) (lf 127007486173379) (lf 127007486173379)) (node (lf 8634112179769926238370) (lf 7305703380186586021930) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 113261375783046) (lf 12483354682) (lf 113261375783046) (lf 113261375783046)) (node (lf 129205167022243) (lf 13690830920) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713499443340) (lf 7969732111551181389844) (lf 112713499443340) (lf 112713499443340)) (node (lf 827469) (lf 972885278631592004) (lf 827469) (lf 827469))) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 128657893703776) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 909835981346619414) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162371)) (node (node (lf 720662262378037388) (lf 963862685005971496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8523341879) (lf 7969741112153366380552) (lf 8523341879) (lf 8523341879)) (node (lf 120410617757850) (lf 7453367399271520305184) (lf 120410617757850) (lf 120410617757850)) (lf 3244331))) (node (node (node (lf 79790579942186610048679940) (lf 3228009) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 8634103146174271488052) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 7453277316283856453644) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 972870984980430890) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715081) (lf 15704580202) (lf 10805715081) (lf 10805715081)) (node (lf 11611234445) (lf 123158993305676) (lf 11611234445) (lf 11611234445)) (node (lf 13893198023) (lf 855765300040679444) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 972888577166475338) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797333) (lf 92369446043676) (lf 2214797333) (lf 2214797333)) (node (lf 12148170901) (lf 5682227753418909384712) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151126) (lf 6493974574551758274586) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195149)) (node (node (lf 2214797329) (lf 126455112319016) (lf 2214797329) (lf 2214797329)) (node (lf 401441) (lf 7305793433487435923464) (lf 401441) (lf 401441)) (node (lf 105785658228184424395685918) (lf 87968313049120) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 8855355984270085161004) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 972852293685411848) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 7969930278730879074340) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 119858981978166) (lf 3288670217) (lf 3288670217)) (node (lf 113813212455107) (lf 8191327223218675843084) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454243881) (lf 7969876249829001691198) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801155093) (lf 8264916047727113371672) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 909811792090447894) (lf 132505178579089) (lf 132505178579089)) (lf 1859795)) (node (node (lf 85231410240267290920763402) (lf 117658213859356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450585) (lf 855758700152012808) (lf 450585) (lf 450585)) (node (lf 53332287348761) (lf 7453376403172240179226) (lf 53332287348761) (lf 53332287348761)) (lf 3326231))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 126455380754476) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 666609717644263436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 7453376409769309945894) (lf 7181475939) (lf 7181475939))) (node (node (lf 647185) (lf 1080956277062172679) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 119859250413626) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 7453178241490100633620) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772434634) (lf 972881980096708670) (lf 15772434634) (lf 15772434634))) (node (node (lf 117108257235077) (lf 7822338305145354944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833321) (lf 8855446081551400173658) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 972870983906312214) (lf 14698602707) (lf 14698602707)) (lf 16577650871)) (node (node (lf 1279039888305635348) (lf 8412490009113151242280) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1532085) (lf 7453205256490795139080) (lf 1532085) (lf 1532085)) (node (lf 52232909840411) (lf 747685506053357600) (lf 52232909840411) (lf 52232909840411)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 8265060178308352278580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035941177349128326) (lf 7305631306099873546252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258181) (lf 7969849217236121141290) (lf 7047258181) (lf 7047258181))) (node (node (lf 3288473613) (lf 981902375571374166) (lf 3288473613) (lf 3288473613)) (node (lf 1053944578930204834) (lf 1080987063388209224) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465223) (lf 7969741118750436147220) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 7969930297422576746566) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84023517546408279781031942) (lf 123155503644696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 126459138850916) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 108858631045142) (lf 117112149942421) (lf 117112149942421)) (lf 3252619)) (node (node (lf 6375612447) (lf 11274879016) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 7305703361494888349704) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701915) (lf 8191246169420499304480) (lf 69825498701915) (lf 69825498701915)) (lf 3178801))) (node (node (node (lf 79791760605869320014209030) (lf 3244399) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 126455917625396) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 7305766414088694906892) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 855780693606121520) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14027071633) (lf 6346382606463792283672) (lf 14027071633) (lf 14027071633)) (node (lf 11611185293) (lf 126457528238156) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412365) (lf 882786897804951572) (lf 53331750412365) (lf 53331750412365)) (node (lf 7583965233) (lf 972891875701358672) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214797321) (lf 94568469331996) (lf 2214797321) (lf 2214797321)) (node (lf 4228309031) (lf 7453115184498247565320) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 7453205266386399789082) (lf 122610110881991) (lf 122610110881991)) (lf 3326221)) (node (node (lf 123705863938201) (lf 98967589650476) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033730115) (lf 8191237149027105013768) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 7231889378995314442276) (lf 123710025162959) (lf 123710025162959)) (lf 3244351)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 5903624713299868942348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401054597152) (lf 7453250308979743342630) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824421) (lf 8634103147273783115830) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206375243971) (lf 693635708220522516) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731139051561) (lf 7674737351848366751806) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83417800140907063963435012) (lf 9371720692151699734552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703017) (lf 119861129461846) (lf 3288703017) (lf 3288703017)) (node (lf 1080978823360118928) (lf 909815090625380374) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023543)) (node (node (lf 120409073885339) (lf 123155772080156) (lf 120409073885339) (lf 120409073885339)) (node (lf 1405152774043533336) (lf 936823494652641288) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 48933972287513) (lf 909811794104107034) (lf 48933972287513) (lf 48933972287513)) (lf 3277083))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 9372026947921477763116) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 792710503452557324) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772459235) (lf 7969903258232626429990) (lf 15772459235) (lf 15772459235))) (node (node (lf 647215) (lf 954862086109429812) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 9371972912422530613306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 7010483405318030360596) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207784521898) (lf 7969885260326791331908) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 6641530511650192507012) (lf 9371900836136794882072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080961229026328744) (lf 128657491050586) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569875) (lf 891817184522125334) (lf 14698569875) (lf 14698569875)) (lf 1720444884563640414)) (node (node (lf 88521223397517) (lf 6863008542915004121128) (lf 88521223397517) (lf 88521223397517)) (node (lf 1482909) (lf 6125057697579801018376) (lf 1482909) (lf 1482909)) (node (lf 1558295504352788506) (lf 7453277327278972731424) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 8265096207105371308084) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 6494001588452941152268) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 7453376411968333201450) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957257) (lf 1144031961552699403) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 15435874376) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 7969759133148945661972) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 8191327255104513048646) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1677910037) (lf 125354526933016) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 117112082825364) (lf 111057654333462) (lf 117112082825364) (lf 117112082825364)) (lf 3383707)) (node (node (lf 4228112407) (lf 8265096200508301541416) (lf 4228112407) (lf 4228112407)) (node (lf 105015844192430) (lf 792708308590264328) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451415) (lf 7969903254934091546656) (lf 69825364451415) (lf 69825364451415)) (lf 3326257))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670247) (lf 139650057355316) (lf 3288670247) (lf 3288670247)) (node (lf 57730333810761) (lf 7305793435686459179020) (lf 57730333810761) (lf 57730333810761)) (node (lf 127008828350631) (lf 891809490625151024) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 8412417942723020161048) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 139651667968076) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 891794097059708948) (lf 62128917192777) (lf 62128917192777)) (node (lf 16174940336) (lf 999917871914795096) (lf 16174940336) (lf 16174940336))) (node (node (lf 88520954912905) (lf 9371756723147742019612) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638307581975) (lf 5682263782215928414216) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 7453232287984164061210) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 1008894837687255184) (lf 8412553061706957799468) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161584323) (lf 7969885227341442498568) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612375) (lf 7453277329477995986980) (lf 140202699612375) (lf 140202699612375)) (lf 3375425))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1026915279751938092) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 909801898499457032) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621479630) (lf 855774096536354852) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 57727112241161) (lf 12214403126) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527523827993837576) (lf 891789699013197836) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1108012517094375590) (lf 8191327243009885143088) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161191059) (lf 8264898033328603856920) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 7969930269934786052116) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 974899)) (node (node (lf 118757994471572) (lf 7822257242551085383708) (lf 118757994471572) (lf 118757994471572)) (node (lf 135252682399922) (lf 7231790284410349322248) (lf 135252682399922) (lf 135252682399922)) (node (lf 1108007568621101254) (lf 7969786158045244817434) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3227925))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 8412724198492798189612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 7010429357724455305228) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062288) (lf 7231979452087373643814) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 918820095555379332) (lf 756688302966505483) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 96768366002340) (lf 131953610063926) (lf 96768366002340) (lf 96768366002340)) (node (lf 981897982156300482) (lf 909808493555531796) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13282160193960348811304) (lf 7674755366246876266558) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 99516071190675) (lf 7822239225953552613400) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703081) (lf 9371972927815693402198) (lf 7583703081) (lf 7583703081)) (node (lf 6107603027) (lf 909817289648668694) (lf 6107603027) (lf 6107603027)) (lf 7986798647)) (node (node (lf 981886983818403986) (lf 126454307012636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814629402) (lf 7453178234893030866952) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622493337) (lf 972862188887408666) (lf 123709622493337) (lf 123709622493337)) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 7822257255745224917044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 7231817308207136849932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 972868785957175334) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 1144013269854748683) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 1026932871938015304) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260804) (lf 720657311219318804) (lf 114362968260804) (lf 114362968260804)) (node (lf 925797) (lf 7969930296323065118788) (lf 925797) (lf 925797))) (node (node (lf 7822230220957885309060) (lf 9371909843336049639448) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 125359358771296) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 891820483057057814) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140204243140798)) (node (node (lf 10805813397) (lf 8264979106917989695528) (lf 10805813397) (lf 10805813397)) (node (lf 4228341807) (lf 6494001586253917896712) (lf 4228341807) (lf 4228341807)) (node (lf 122060489244874) (lf 7969849211738563002400) (lf 122060489244874) (lf 122060489244874)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 9371927873127721943092) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 7305676342096147333132) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 909820590197129258) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 15301927012) (lf 10805715085) (lf 10805715085)) (node (lf 11879686315) (lf 116561923440716) (lf 11879686315) (lf 11879686315)) (node (lf 14027448523) (lf 7231979442191768993812) (lf 14027448523) (lf 14027448523)) (node (lf 110621361574202983892762670) (lf 108859033976902) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 48929945346057) (lf 139648178307096) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557072917) (lf 139653681234026) (lf 3557072917) (lf 3557072917)) (node (lf 48934106488855) (lf 6051252716781923729434) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 53328528777241) (lf 8486511172588747358248) (lf 53328528777241) (lf 53328528777241)) (node (lf 516145) (lf 7969849198544423469064) (lf 516145) (lf 516145)) (node (lf 105784551419033653416149022) (lf 8191327234213792120864) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 11543314476) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 936823496263729160) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690018385) (lf 891802893555384356) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 8412670160794827784246) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 909804097925365772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498697) (lf 7305793463174249873470) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 7822194189957278826520) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 9371972926716181774420) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 972858890755178516) (lf 132506252353743) (lf 132506252353743)) (lf 2023651)) (node (node (lf 1269787) (lf 112160655638556) (lf 1269787) (lf 1269787)) (node (lf 450613) (lf 7969660047360073564168) (lf 450613) (lf 450613)) (node (lf 48934106603593) (lf 7969849208440028119066) (lf 48934106603593) (lf 48934106603593)) (lf 3227927))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 99517145063587) (lf 8855464070661142249516) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 7674512144379207122956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709555343520) (lf 7305793449980110340134) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 139275) (lf 810733703893778460) (lf 139275) (lf 139275)) (node (lf 96768365985928) (lf 8412670162993851039802) (lf 96768365985928) (lf 96768365985928)) (node (lf 1053962173398212802) (lf 7010456383720266088468) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 8191291221909447508030) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321931657349) (lf 102264782405656) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030849709) (lf 9372026971011221946454) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 999890383049900054) (lf 14698586323) (lf 14698586323)) (lf 17114783927)) (node (node (lf 18143888236557) (lf 774711499716657192) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 7010483398720960593928) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159866687640) (lf 6494001599448057430048) (lf 123159866687640) (lf 123159866687640)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 9371783757939645825076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 6125039685380314759180) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 7453277332776530870314) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 126452897726536) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 14227767368) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114362968211596) (lf 8191093040436098662420) (lf 114362968211596) (lf 114362968211596)) (node (lf 827437) (lf 999906876798517316) (lf 827437) (lf 827437))) (node (node (lf 84023517438318590189256710) (lf 9371927857734559154200) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 131956428636256) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 936857579513495574) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3187075)) (node (node (lf 2214846491) (lf 1026913080728682536) (lf 2214846491) (lf 2214846491)) (node (lf 8523341871) (lf 747672311913824264) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 882793494874718240) (lf 1826911) (lf 1826911)) (lf 3260715))) (node (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 8855464075059188760628) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 57729259986953) (lf 7969786150348663422988) (lf 57729259986953) (lf 57729259986953)) (node (lf 65427989127207) (lf 7453340386469849055280) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456905) (lf 16107233392) (lf 11879456905) (lf 11879456905)) (node (lf 11879686309) (lf 8634103159368411021388) (lf 11879686309) (lf 11879686309)) (node (lf 14966972619) (lf 855765300443332628) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 972888577569128522) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893641) (lf 8264916049926136627228) (lf 1677893641) (lf 1677893641)) (node (lf 12148056213) (lf 5903588682303826657288) (lf 12148056213) (lf 12148056213)) (node (lf 103367511405016791359471638) (lf 7010483408616565243930) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244301)) (node (node (lf 6509830169) (lf 128654135607336) (lf 6509830169) (lf 6509830169)) (node (lf 175926021586976) (lf 7453367386077380771848) (lf 175926021586976) (lf 175926021586976)) (node (lf 123710025195735) (lf 6494001601647080685604) (lf 123710025195735) (lf 123710025195735)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 112161729380396) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 999873891047030792) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 8191291207615796346916) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046832169) (lf 8412724203990356328502) (lf 7046832169) (lf 7046832169)) (node (lf 120410416455883) (lf 972854492306014220) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273269289) (lf 882809987549134910) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 29139004465157) (lf 8412490000317058220056) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 972862187813158934) (lf 132506252353681) (lf 132506252353681)) (lf 1859763)) (node (node (lf 85232590831888008332066826) (lf 119857237147676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434217) (lf 882780298318888968) (lf 434217) (lf 434217)) (node (lf 48934106505241) (lf 7969885237237047148570) (lf 48934106505241) (lf 48934106505241)) (lf 3162395))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552453) (lf 8855491092258906521644) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964839556) (lf 666609718046916620) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181492323) (lf 7969885243834116915238) (lf 7181492323) (lf 7181492323))) (node (node (lf 253963) (lf 11275395112) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 123157785346106) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 7969687075554907602964) (lf 5167996997) (lf 5167996997)) (node (lf 15772434602) (lf 999903577860980798) (lf 15772434602) (lf 15772434602))) (node (node (lf 117110136316053) (lf 112160387203096) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833297) (lf 123159932829786) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 909823886718533654) (lf 14430134467) (lf 14430134467)) (lf 1144050110474928310)) (node (node (lf 1279039888305635340) (lf 8855211866882985787432) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1532077) (lf 7674566185375712411656) (lf 1532077) (lf 1532077)) (node (lf 1558297154224275530) (lf 7453250305681208459296) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 8412634130898297126964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 7453205258689818394636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731139018789) (lf 855777394668585002) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 14362402902) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064422562) (lf 15033172040) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6376005711) (lf 747678908983590932) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 8191291226307494019142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 8855491123045232099428) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 108859033698326) (lf 119311307415701) (lf 119311307415701)) (lf 3293443)) (node (node (lf 2080595991) (lf 8412634124301227360296) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866551) (lf 7453277314084833198088) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701911) (lf 891800694129475616) (lf 69825498701911) (lf 69825498701911)) (lf 3211569))) (node (node (node (lf 92918464454789) (lf 3260783) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782949) (lf 8855491096656953032756) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745221) (lf 7453340366678639755276) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 7305793455477668479024) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027202705) (lf 6641530511643681980440) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 8855491109851092566092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 7453376399873705295892) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 972891876104011856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233353) (lf 8043591149838238384156) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309015) (lf 7969624018563054534664) (lf 4228309015) (lf 4228309015)) (node (lf 135804653084887) (lf 7969714100451206758426) (lf 135804653084887) (lf 135804653084887)) (lf 3162383)) (node (node (lf 123705863938193) (lf 6863008545114027376684) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 882780300735184904) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862871) (lf 7305676355290286866468) (lf 140202833862871) (lf 140202833862871)) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 117659287601196) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 6051198665889813790732) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 7305703377987562766374) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 92919941079177) (lf 125356540198966) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314784459) (lf 720657306387398676) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 7969885257028256448574) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980732527781374738436) (lf 6862999526919656341528) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941055115281) (lf 8412724221582542372950) (lf 26941055115281) (lf 26941055115281)) (node (lf 1080987069898670224) (lf 972865486348091414) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523800679)) (node (node (lf 120409073868947) (lf 8486529180390187106332) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 972852292208476168) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 909811794506760218) (lf 53332287234073) (lf 53332287234073)) (lf 3293467))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130181) (lf 139649520484396) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 909804095509020684) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 8191264187117543702566) (lf 15369789635) (lf 15369789635))) (node (node (lf 81605370723245044590002182) (lf 12080021511) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96218878664867) (lf 128655343566906) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 7231844334202947633172) (lf 114912724082885) (lf 114912724082885)) (node (lf 925803) (lf 8191246189211708604484) (lf 925803) (lf 925803))) (node (node (lf 7822122132367603810436) (lf 8043744270026546003992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080961229026328720) (lf 131956025983066) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8043744303020015894674) (lf 909831583300042774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1720444884563640382)) (node (node (lf 10805813403) (lf 819747495990444072) (lf 10805813403) (lf 10805813403)) (node (lf 1417373) (lf 7453223270889304653832) (lf 1417373) (lf 1417373)) (node (lf 122610245066955) (lf 7969786161343779700768) (lf 122610245066955) (lf 122610245066955)) (lf 3211559))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 7231871351402665394188) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369781444) (lf 7969885246033140170794) (lf 15369781444) (lf 15369781444))) (node (node (lf 3288604689) (lf 14630838362) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 1080992560946430024) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 765693307493105684) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 972886378143219782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143619768329) (lf 9371972893730832941080) (lf 18143619768329) (lf 18143619768329)) (node (lf 6863008549520194945170) (lf 128658296356966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118761551593620) (lf 972891874627551254) (lf 118761551593620) (lf 118761551593620)) (lf 3178761)) (node (node (lf 6375596055) (lf 116559507521576) (lf 6375596055) (lf 6375596055)) (node (lf 139650796044470) (lf 7231979435594699227144) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364451407) (lf 8191264183819008819232) (lf 69825364451407) (lf 69825364451407)) (lf 3391797))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 8264979114614571089974) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 882782499758440460) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805189808295) (lf 7674755358550294872112) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 8633778871607937433624) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 8855401042256591503444) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 7674755343157132083220) (lf 53331750363153) (lf 53331750363153)) (node (lf 16174940336) (lf 118754638626904) (lf 16174940336) (lf 16174940336))) (node (node (lf 119307817394325) (lf 6863008536317934354460) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642841255) (lf 5903624711100845686792) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 7969741122048971030554) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455)) (node (node (lf 123156108116120) (lf 8855274919476792344620) (lf 123156108116120) (lf 123156108116120)) (node (lf 15235326147) (lf 8191246156226359771144) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 8191147092427720228900) (lf 140202699612367) (lf 140202699612367)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p37055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce284ac20f048d3f267e482bc9e430124790509381da3f3a3bec77d017d40162699004a0930174824509181ee423e27480cca11b03dc845c4eb01993f6e7ed8096a11309cc040508580b202fc02c87770ef62244446875f0f1e01b4842814ca10f1bc4282508584e60dcc1345083900e1d7a3adc059011a1d6c8345081835607ea83fc3f720b941f6002806c9fbf3f7c05f507b86063ed2404c809102f224c40b5079861e033283bc059017e1ddc448875f00e2001482a4337866e03327f0c0bf1fc2053a405c0bf0eee1dec448888d0ebe202c0378007088941d60318311019941ce1be87c4a0e30af40078194a0df00bc04b506d8ec61f3282cc0db09b64162834c4d300b20fdc834506b80b241a62348446a0c7418c05f5067903a1412832c5150199418e3bd876300e140a602c8033041240a415e47818f0202fa830c73b07a5417e02c815f029d41763588492a0b71d8c40f5059853211bc3aac0590ea9415e3bb80bea0ab3ee4128505382ca1f12826d04d017d220e44a88830e1941461e589bca09f016413c803300d93f160af80d904fe0bf43e2c0591fd2212c3e2824f001e00147e24fe980b21d9c3c98fe89fbf3f7c12a504d8efa1fde43c87f6a0970b6419d50498202075c04583a306fa065481e8fe30f35411e42587d0900b223440248118ff620427edcfdb017d41161088244a0871de405f4f35817e142479a8776a083083c122503f8ec61dba81ec10102990ad61d182b4a07714a42e885b89f57018c7d5503986260f8281bc08b056940d644d87eb912a1faa819c8790f9d40c618c83e0a05f1f444258772a05b03a4178833aa05703a417890008eb31d6441150298fa200544258756a04f0c441344fab86223eaa812c89b1077225441d50239fc61f323bfc77f017d408641b88571141209e44a8826a03f09741c2501d84c20e1280dc5110dfd406639085d70e8101fe02180e500c201fa80bc34b07a20e9a7ecc0e71fb1405651285dd143d404e0228082a02303943de500f81da07ea806c2b71f9302fc7e487ca8f9322443e4500b841619d412b5009911a1f023b1c88d0ec5401e02d80bf1fc20552802c0e3017d1fa644c87e8a00703d47f3c62504053ece3e58fe706551db6449876c912f3ecc195475d8eba225c3a05001809a02927fac08b00ba082c7fa82b70f7e3ffe44987ca9fbf3f7c3e04ffd80ba3fd27fdc1cf035e02fc04a8fdb8eee22443b547bd808602923adc8110eb302fc3ad87808e9f1ef43e2874f0eb21d7c4078fda9ff31dec05f4755817e1ddc3bd874f0eaa1d7c4058fdb9fb601c27fbc88d10153fd610582509fe707140fd407f82ae01fa7f8c3f70ad2112a7f7c05b005e03447f6c1651f613d660228f589e4f011c7934feb80b6036c14a8165017e1ddc3bd874f0eaa1d7c3c78fe980da000c0a64fe791261f5a7f2c4e701993f767ee80be9fc722343c74fe18f1e3f7e446877a9fbb1df47aa814c8fb71d643ed4fdb800e111a7ecc1c51f5d3f5e448878a9fab016c01980d902be3ec603680bf1f621d7a7e9c8790f393f067e087bc9fa3075c0a64fcf80c201fa7e6c8910f7901f6030807c9f97224c3cc48079122201a7e4c8930ef11eae3a787ab03e13f1e3c888790f853f160a6806d1f871e2c7e0c8910ebd1e1644987849f7f08241b3803d044d3ef63ac87c49f770c641c44fb98f8a02fc3ac877e9f6f0c5c1694fb58416093a7d9c0bf0faa3ec644887769f5f012c0524fad80c60c647d5c20f04d1020e03080829f53018c18c820f04d53e9e00e802904893e960248f269f4713cc2634fa189e2189a7cfc21904361c6a7cec09d099d3e6e0c881b48fbf22543ef4f9981ea08027cbc725087e15aa7cac3e1019618227c9c21300553e4630c852510a63e3e41485489f1b1c8c3a04f8b8c2e3e26413889510a13e1e29685a31f0b04c42ad4edb8dae10fc76d4f838b2610fc7704885910a1c327c0c5150dfd3dfe3d28829911e20a27bec1090e353dee41f88570fdd3de64128839913220e27bbc0f306753dd62b588251063226441847e1911e1f827b9c317059d3dc621284c68a43127c26345198a3203142904f6f8b1e3db629285469ed70064013842e9ed3084417482ce9ecf15ec0864f6580c203bc151807c9e6710047994f6389da10042574f619ec2302c2338bfc9ec33d74607846b17f53d7e19587bd11221f527aec47d08ca30027adc06508aa1cc42294f5980c203b40be807e9eaf20347aac8790f213d4e301872d0c0d3d46064802a8427084c10a871a8b031cc42c0806509da11527a7c06509da114a7a6c4ef095d3d2e51d83b715813d0603080f51e813d26083853e9e8f1c3c38a85829e8b13ac3014f4381da01847a0c18300fd210e44888429e7f03041004f3d8c463cee275851e9e73018407782a301013cde079833e9e6b224440e4f3389da129a2c3c5870e221602798c23d0cc93cbe2c185810e623cb278fc3fb1e3d3cb62748f2b80ca0fe422a4f2989d2147a793c06101e20202792c62309d6181a791c06109d21152790c06101e201fa78fc4bf1e3b139c2534f1b89d2114a78cc243046a00aa78bc217059d216e44a885a9e2b1c643888f1384c20e22788c899112d3c3e08581a29e1b14c4299802a9e170d2c1e283a49e13085c18a82709e0f1744782c5290b6d3c0e27c84fd15d9) (ReplayFast.packedGroup 6 0x3ed40a785610aca159c71f8e351e8a3c6c29d85cc9f6b1e343c98fcb109606541cf83df0e721b8c721478f85f60b6c05fc03d20f500fe3bc8cd30086039c17d90111f6a029c16c8d2d017e038c71d84c51c6200fc3c7907b84120d9c15b822720e31ee43e647cf85c21f3a837c0ed02fa011403e506b83620e2a82fc8550c2d417607a851aa0b3011c7e75057a012409a82ac15f1fa140f66fc8e6f809a07247375029838a3ed21c5c0ff0f310e0e1c187130715402e03190848f9f0c143e74fdb810e3f6a7fdc05d20a93f7e02e8fde9feb034c7fd4ff1808a3f3a7f7c08b20513f5604690588eb7136c3ad474f80be1d3a7e2c1d11fa93d760438fee8b0316042c14799860a1e6244cc05d213d0ad604582b4912b023482e4893811a41fa448c05f2015223e26e8ff0911b074484c488b80ca4242444c1d120bd22160e88fc490ff1354835487d810e41ba43dc3031fe921e623f8f5c80e30164038406d80b201b2039c05900e501be02c806e80eb016403a419581120652127c05d049d025e04380968133021c04c42bb81160aea15bc08b056d065e0448196833302240cc444780be111a049c0870125123e046848e888b017c222444b80be112a224c05f0891094e02e825284af017412b425180ba094212ac05d04a9055602d8154829f016c0a7415180b605420a9c05b02a5053602d814c892302342484095810e025215ec08b0579124e046849290e7223c4424865911e219241ac88f10692176447885c8f4722543d14753911a1d4a436c88d10d91ee644687b88f0f22343c348579122415a3a6c8910e99200e44888729003200c40047f190061fc23f2c8030fc91ea640187a890ab215c42a483f90ae20fa41bc857106d20b642b882c8f4f215c3d3486790fe219a40ac87f1029217e43f885e8eaf22643ab4861913221823fdc7fb10f921c63fd8870909b1fec42648238ff6208a425c84b10f521be425886e8f77212c3dd484790f2211a3f3c8790fcd1ec643c87b08ea3224c3a847b791261eda386c88b0e19221e444870c9103221c386475791021c3200ac75700291d4e3a980148ea31d4400a474d8e9a0052813c05d20f53f46080805b1fa13d3e0e790709e870394021807c9e7b018c8134f1b80ca3c6a794c0f11e513c2607a8f3c84d3018c134427180c609c2136c06304d909ae031826a84df018c137445580ca1152042c0610109115e032845688b3019422c445380ca114a3e5c4011e9d1ef60248f428ef7018c7844779838a05f47da42b98086039403090890bb635f485280e51c3a02fc16c81c90f7902fe072810103ae016c71082fb01161de40d581f50f960adc15c8005073e40f41ee888d01961dec3ec8e43017e0cac26c86e90a3e38ea3e5c7cb11261f5c19590811c811de602180e505f6022c3de80a70ef20adc104878f85ea37c23bcc1831c7a055c030805b0f9a1f2c44688930f1e1de43eb814f017e0cac2b085650ace13443748e3f1c6a3cf422983f9098d429602180e51f9d42063778e42a07b057408081d700b61e1c3c7811d071e40f283ecb8b03622dd2838c08901fe06b40ca50018c9200aa7dac0e703f539be07382f501491f463e881af035a30b23e8cc570362330a3e7c08b07460af43e8884b0ee61e6400180928f830adc3e8884b0ee6420404947ad85ba0b6c62d4799811607641d190a903291e4604587b10f5a21e444987cf0f3241c22edc5db20fa38ac7378d8d1ca634fc3c883ed1b891e46105810103ae022417e805d0f2231dc16e82b70f9a22343e0837920011e4610582fd00ba0de413e8fb50f8621e43e08791111a05343e6815d056e33a484ec2d91fb141f61f38d851c42393c69b808903b20e8c080830904160af43e687d1111a212c3c7879f1eca06540ab81e50356403c6de504d9eb2334a800c27d1f693d960ec805d06fa40f27a2c6231e89176e2ed90a51b191e7600f802708a9176e7b2909d1c4238745e58d7d1a5a40142ed478b81160af415c820905b240046f845db8202076406d80590746022c17f879d033206540d585db1c7e1e2c0af8db101ce41323c5c1d901b601641d1808b05fe40f43c58791112221e43af907d0f9e0c7415c507d80b2022c7f4884b0fa241f415e504d82ae059c0fe8e3c8bb7176c80381550bbe1e4c3fc83d28bb717742ed904d07a51e7602c808b0f361e7444688790f1e1f3c81e82b902be056c16c8db11fb2334a84ecf65200a0c2402e909d174e36146c08d1501b609fc045820b03ba3f147da87c51aea1f040ad888d196a1f347ec82d9056d4276184805d011242ac1d1820b057a1f3444687c1213a3ed2855d0ab1c9d07f631081fca15b18840ff445b80ca116a855c30903b234cc5e8905384fe414a854d0330579429e3038609213714d42e65033a0661e727b2cf65214a401484d83e71c411fe642587f8a1370764184909b07ce2f5c69b8c6d02ca03443e2505381b6414a84dc27d213542967158e6f17c634fc17e80db04fe0594851c1d721430de43e2509f861207641d18fb507a61f0444687f4a13b0f9c84dc28317ad40161ba83771a593d966be8d8d174e361468a830904fe0df406d816503ba1f1240dc7fb10351eae0238f648f2f22443cb477781be023480286150f561dda84cc0fd02b2053221ac027086902060308080a12f040c0154f39808e)) (q (ReplayFast.packedGroup 6 0x3d647e78ce1008e37f4888c2df20f5443e022804719c237f43e0c1b1210900fe01e83670239005600a803f0f8244365e881651a65442e84084328f831f046db81611a651f06699815d0ef33d6466d403f802a00fc1f68db6841b13143e0403f807e005413e8d8105fa083406a80db18d21de45e8420d807e005413e8d8105fa08345e890a31a6544261fc8452a20f02543688092a20b0bf433686ef0dc1440e31e86baa053022402e802d00960134027806d19b637e472d876101fe081c1b387850f6e1d44090878f882608aa106c0151b021e3c634910320520832881c02d008a011c66d8df901fe06c417183670bb7024c08e87870edd083600a878f18d200fc6c085db0786424c0be8d33041a336a836c3791fa219be7e38254841b00dc0d880ff04fa0bf41bc8fd10f1a1e4c3c28fcb1f7a047408f8197032a093c12a8e6706ca149c1d2820d0cde43ba3c7c03f002a09f46c082fd0ef31e3c3bc902983ae34ca3bcc77919b603fc81482551cd219b473350298f863d540a68d328f1f0de46994015807e082c17e801505ba0adc3e6900920da09f4813844386f2345200ac03f20da312c13e844302ae1e3c00a8175214a2e9a3c7c15701ce40a465a816f216e2e9a221c3ed20da312c6ba803f04fa1e3c5d3844322051e3e3bc8cb504fa1e3c881ce6f1af1437e02590dea20313c422950ff9dde139477550fd86f23f42842c2df210943ee1a483a4807f35f401f8e1ca1f313a428d50f787f215d422950f5805210c200ac0151ae943ce10982469ebf0bf433686ef1ebe0942878c56902a9419e42b9066a1df1fc4386506d87da41b2876c37307b943ae35d863d0c96092a836c03f04fa00527f4c3f908b51f0616c80a8802b00fc10582fb002a036c83687c118ae0b7401782b70f9a1d8c874806c8f8341b400a803f0f8203d47f450dba1ca1d7c8754fe981b6082c17d8fe921b643b416e802f056e3ecc3e690470ec61dcc03884f910f93fa606d820b05f63fa2875c06d005e4342872c20b21c91f06836801501b600fc10582fb0f82055c7f4d0d105ba00bc7f447c184161f0487590ed82ca30fa875c20b21a21f0606d82fb01160b7401787c0a1cf05bc616506d802a41b487390e982ca3472873d06d218e00fa872cfcd0f92438e12790af0579438616c90df8396029286cc5610cce116a819c19520660af2836c015007e039c83681571fe605bc86c8e6f199543763b18070a0db39bc83650c5898a33fa836c4430f5b42e4693444381b60bec16d906c802b00fc10582fb002a43143d6844318ad1eb610582fb0f5a110c5ba47ad82ae03b482c87aca1b7082c17d8c8908870b7422147ad84160bec3d68442a18b00540ab90c5214a2ed286cc20b05f60b6c2215057a0ae1f3286bc6f307bd431600a815721ae40a486250d781ce434e0ab90b688870adc3e69009072a093a00ac03f002a110c86950d587e6111a869c0d521a1110e00a80b5007e0bec22190d310f63ff419287c70ff61b846f150d39bc219b46f14443807e110c86450cf8dc63022221cf59007e39bc2214befa1723562379c72d0e85110e85c8d270f1e329a00ac03f0de6431c105805d05f6022c8678b7505ba21ec15b86670f9a411c7f18b9b03ae04040a7877f0ac2110c2688bf908b60fc41fc801500762fba867cf5921a20b7486750d1a17230fa867c20b05f60adc82387732172329c61f90cd806e06c404950cb806e024a379c03f0de6431c07381c503f605f4864d0b917351bce01f86f3218d3ece17d8fb3056d431e85c8d1c8de71bcc862cb8b0f1e39bc5df50c383920292379c6f321830b6485fc1c9202142f67918d4ca177329c85cc3790faf409c7e38fd08de700fc10582fb056e1f347ff90090fae093c19583790de542de0218fce8de71bcc6ae50b5906e221a072c0e5010142ce08081cf0ede1dac7f18797029a42c60ca90af86e642ae1cf83dca1530fe421850a781d6427e26280a8a1331204720506d841200cc7f4c2b720da01b201fc03f1fd1421601c8209012640bc15b4fe987da36c27aec2d90356404201fc2fb007e318416e80d51eba3fa413980ed20de334c0d880ff006e024c3b7876b0f0e3f8c3e482b7041237c4023807d1a5a055c7e8839102393d7663080d505ba42146f88f5d19a606c401b80930ede1d8c84c8bcb02de01b284ccc6119a600dc06a81b101261dbc7f1878701fe42440ab82b90239424602390929ebb318406a82dd05f63d645e5802f1eba055c03687610ece1db43ed80970d920caa7aec0d505ba0bec84880f51c7634b40eb8f5d09b2390a848c02f03f606ac049876f0ec601b40b28d2ca1133f0c036508585ba0bec01c8209056e1f347f187b9044e0e6415cc38f1fa234b201fc2b9007d3fa614a8bca807f3fa401f508187fe0ff438d507f82ae0dcc0308d2d00b6075c7e88f550efa134406683db1c86139426c8e3f1c76188c8534fe986e63fa4669878f20fd3fa617d8fd90ef240a416c8bcb02ae036c69681d71fd23f448238f55056e1d94002806c9f6b01b47e18fd0807f00fc5e58295007e2f2c7da907f9cde37c27dac0db05f600cc16d82090f1e0adc66987cd20521d8c0ab806c9e8b1cb42fb8742807f00fc15cc2971c8100fe2ed877919a603fc02182fb007e06ac69681d702ba0ae405a80e31c763d0471e8e412102) (q (ReplayFast.packedGroup 6 0x3f8c7b28b9a908701fc181820b002a1ec4181820b2056404416c82b70f9a3f8c80487f31eca40146938277204d1fce87e8d3e8f6331dc1d182bd0f9a3f8c7b28c3e8f1707640e78dc4857306ac80880a5176a012c0d68b8a80ff387467080151afa387403f8bcb057231843f98db1039e210c068802f00b202243c580f71c764264037875f0ec21d9442b876d0f62025427a81f08f17387400a8d7d00fe2f2c15c8c610f16210c06887f31b62073c0178059011234b43af87610eca215c3b687b109a202540f884b10c1a13d428d8e3a9a5b210c18980d1005e01b4139833b05b2024c8598d2c8fe7005470e807f057231843c58ce11afa2f2c42180d1005e1fcc3b0876d05c2024a3f9c84301a242146f88313005e03cc03682730fe5210e068802f00b202240d581af036236c466980f3040207ec0bf8e3d1a5a075c08088430ebe1d8c7eb814f0aca38fc3118e431c7613641838ff8908701b414d8e408f1701fc5e582b918c203440178e1d1afa005471583050746076442184130f121e443b5875f04e6024c04a806f05b212c484c8e3b0f1603dc6d881f10c1a0cec636c0cb0a351e2e03f8bcb1c3a38ac18282b918c2034442190851be200bc6be84130ebe01bc3c482730ed6025404982d918da334c0e380151afa387415c8c6100fe2f2c0178e2b10860c1406890851be21e2413984130ed602543af806f01260b64636878b19a531b6209878301fe41ac08e811f040a0d8420a824500aa38c2421cd7d1c3a01fc5e582b918c203440178015035606bc0d88db119a6210c3c5806e8fe70bbc19d478b81e638ac0ec83a3060a0164721878b03f608040bf8e3d200a11fc1e98e3b0e76188c71f478b9c5607641d1830501121fcc3fb8fcb1ffe1e2c3be4843835e36c471581d907460c14068805901121d7c3cb87c910ae1e2e15e800f033216cc3c5479b8c4608023c5c4d11c8613642728e3b1c7e188c207cf251ea61d1215cc07f1796005415c8273081e0c4c147902d1be1103e2078db107d238aa207c1c900fe2f2c15c801520560a3c6f842b9802a01fc5e58d7d1c3a0ae46d880d9081e1e2471583130f1600cc0188df119a6072c815478b81b2073c036875f1fae1e5c6968101216241523c4c4130ebe01b400180050f31104e1d183050f2e1f24308800f0579103e07481ab035a334c02582bb85e6029215cc01501d201fc5e58e1d1afa104c15d8e2b062639bc6f88033081e02cc06e8e3b111638d415c81c519a641ec16c82ab06750ae6019820900b208043128e3d08da01cc3af82b90f92334c84e82b6857703a45e582bb038a334c07f80310f321844104879b1be21d8c02682f100da01cc05480dd1c761314718847b1c8118461d181d90329104e00a80e900fe2f2c70e8d7d035640ac6f88033057638ac18982010c1a103c05980b1016a037471d888b0c46189471a8e3f1c7a11b42b180730ebe1f24421904d0f15103e0198209081e34b215cc7610f6e1e143af808901fe0d9c3a682270456048416c84130571103e0368fb50ebe0dcc3e483dd073e338415e42bb979640ac6f8803301d20c141d1878b0f9a1d8c0398c6d0f161f343dc8033041203fc1b3907b1fde08ac16c840f057302940278e3080ff005403f8e4f0522390203fcd7d1c3a01fc6d882bb18c2005472780d3035e082401c82df01261dbc7f187b90572089a15dc0151afa387403f8db107d238ac0e7806112d236f46f882090c2202cc05a80e11c7637f471f82bb0f1206046968e3d020215940a7878d1ffe0adc16c8e21839640423c4cdbd1be2082402180ef1afa334c07f803d06ce00fc83d878905b21eec054822b098a388471842bb835606b48088cd305b2060469682bb1c7937f6189908c8c2336f46f88ce10c2136f61898dbc8c23184418980ef00c208246968e791bf9184618981cf01de018404481ab202240ac16c8df1041234b46708f5c857704040e785650c22053c3c687951ffe213415d904d8322179a7aec05b056e3ffc8218e7989a20332114c209056e41c41144dfd839e022402d81010efa40cc7aa839f21da3f424dec0ef1f9d01fe00a8e1d1afa01fc4de8c611bfa05f46698e790166393c741c037222139e60d88ce1210a393e79c8df09bfb03bc3d581fb1be206ac104803905be37f405980d7056e38ec3e68f210f7238c41148e218cae39026fecce1210926f618980ef12d205f466989bd016636146f88dbd854640b26c2c03d1a6f430483d49bd937a33861838e42937b35f4696810103ae016c03080cd09a202243be907f0efe3f4c1ee9047073e34dc3c5496981de42da03fce1d1afa005471583a300fe31846708df1054641bc6698383200a06c44de83b912d13386104906b209901fe6be8e2b03b238741d1801519c205f4696900519a604040a6807f0f1a37c47e5902b1a6f06ac0ca4ce19c3a35f471580150f5637c403f8c6d99a62f5e1798fd880ff082418280ff007a1e647ae907a802b00546c28e7900fe2f5c0b28d3680ff388474181571c4231b4067807f1b7a05b47f88ce080ff033c0ab8e4f060601fc6fe4c6d9c9e01fc636910f1b7a058469b510f9c420c0c88781572125444e33a887b1ffa1f1c3fd86cb0dc139e600a8e211cf23a0e1428e829cff011c0404e79802a393c7108d85217234da6fecc6d01ae39fc7908e790076) (ReplayFast.packedGroup 6 0xfcc74d4fef84161e6407f904c9d572dd407f87991cf331dc0698dc496eb330c0698c2c89eb01fc1058015017e02cc15d838b16ea13d2727cbe319d231dc7418e0497c7082c82b44f589ea34fc85c82851d552dd61058e4f1cf21f3486082b687172f8c1c58b8a89eb082c82484f4857706ac15d8b750fa240ac71581ad1fdd38ae13b8cca96eb0aec0d5909d0f63082c67087b1041640ac80882d9056e1f347f187f31eca2dd2670c20b19c11d8681182bc857706ac3b0909d057640ac86847618416415c71542bb835642743b082baa0d7082c5f1905787460dd4814d05705791d863d6876121a200f480882d920f539a668e81ad194d38ae67481ad1b891d865f18b9b05e30df43eb42bba0fe2e2a05fc07f002a02fc17882831c560aec634802f00da1d843b69106857739a466d81cb057538ae1418d8103560aec634802f1c550aee1418d8101d240a415d504b8a4e16da734cd81050600c4715c06d0ebe3f5c8514d9f840e413c7e0824e85e302fc03f801517a20bc46cf831317a203bc6c08e6918d238ac19d904b20d5428e87e8d32a0d70efc4b6504b836206bc66d906f1b6d38ae69982a31bf2081c7154e699cd236027aec2f3202139a65e88dbd1bf2081c6998e2b86f243f43c98fbd049e0c2c73442f1802a02fc5e8807f05e2367e13b841285e302fc5e880bf1ca601fc00a83751b020bc46fc89c185460e0c35c89c088273ce46fc42f18612081c12787c31eaa3d9469942e181fe00fa05fc07f002a02fc20982f11b3e312c141802f0606082c036875f0f920b8415b4d9f85060bc46cf875f209e01b46bc80312056072c65a4d9f86260c0c8724d039cde3842178c28305e1323e26c8c8e85e30bc4189830321b50bc6141830305e21d7c10587c9057a0e7c7e6902706e6316e18983dc85e30a0c827806d00ea00b401a803101d21eb481582f10152072c6818cf109024312603ce6f0f59104e05f841300fe301c6c68283189600bc036875f1f9a38aa603cd8d111a3634181820b05060dd481387bf1f7a3ffc3b382b700da0b640188fd919691f3e39685f70e8d104e05f807f0506104a3c4cc5b20d6332a27acc3f20d6329a209c0bf00fe0054181820b09ea34fc1d18789057a06ac3e68763209e01b4693802f082513d618190a2882740ac61f40bf80fe005420980bf174e301c27a80bb01de0c0c1058d9d0f9e3ff43368d9e980f09dc79c8d788f9f0c4c3df87c71ffe1fec15e82b7073e0b641f0833f0e721ba43718d9e89eb03bc3e740bf862602fc07780f301ee2ed4601876b039e13d426c8c08817f02fc3c8c7911735071e0e381fa8f2342e43b5c285180d02fe05f876b06063d7484290bb04e601843c883130606082c045805d019a134482550cb8c7a197a85dcf390f593d7604781af0fa234740228f5ca1670efc19d476b86260c0c105876b04e641bc19d82d9056e1f348238fe30ee64334806d0fd194d1dae189830321ca1dac6ef90850882349c151906f0676329c16c90ca9bbf06ac0d881fb02fa42ea05fc0bf1bbe42cc05f8ddf18ae073c3e74ddf80c20c4c181820b0116017406684d11bbe09cc80681cf20971dfc823904b056d377e0308313019a134418187cf039e076c6ef8dfd09e2378c6ed8dd10cea3ff43e387fb0dc21bb46f050b384ee3ce462d500d9b7a3fbe13b8dac96eb09dc69347cf80c20c4c06684d109e91e460e781d71a391e2e1dc83e089eb0c0c105808b00ba3fe43bf9009208e438a05fc313060602fc0d58441187e07147378ca71a4e03fc13b803f21ca1e0a220c3130606082c0eb810120660e7c1ee83730fae13d47e840bf86260c0c0fd817d088230fc653902b2022349c16c8277017d1106181820b00ba075c22090d121fa13d6139878d06763ffc16c82b6888301840459011019a0b64268900c882701fc181820b0116017400a844101de03a407980f7174e2f8c5da8b750f16300c1d181af0f2240cc15e841303e2000c7ff876b208613d404a444180fe00543e78d8d174e1104446c3e91ae90896181820b00ba223401e80fd0f1a1e4c3c28fff1f7a047415b8225204d11067f784410fcf42cc68a439d8f861f9c1ce50b386ea071465a81dd01fa05343c98fbd204e42c61428d9c9fdf210c220cc4b1a2a0c0c105837d03ba110465a906f04e60a8c8138d790f7e0b7c7ff82b688830c0c105808b00ba00dc07e814d0f1a1e4c7aa87511f7a1df41f8825709a2110433384551b29210e181820b205640446bc82d904ee0adc1ba90568f9f01fc105801510863fbc83890b10f9e2f8a858c303210a40b479c8e04a0e30c0c10581af1b8a0e8c15e87cd1fc63d9468e4fefa13a3fbc181908520e238140239054a0e30c0c10583a320d6412415e87cd201241c284ec303041606c4670907fa0fe33a48378273213342e469f507f8606082c1d182bd0f9a3f8c8048f6520e3329c83782731a5b4014813484380fe34b44218fef20e231dc1f48c56a0e301fc816804320ab3d7469f502da09240b2826c3e9198540b61f48d1c908734b403f88431fdf2f8c8248b9a908734b403f884318ee412461f48438392210a7aed0b91ea709cc0404e799fc61fca727c20b0f32412407f8ca69c7f2f8c1f48bb49c63082c18182b70f9a40241398e2b86ea409a696c1ab00fe0c0c105884319c32f8c1d182bd0f9a)))) (q (q (ReplayFast.packedGroup 6 0x57468a422582ae1eac079822703560894189878b0406188c1dc82e187ba1cbc3a142258606082c0ab822500863d0c7a08273082203fc3cc81731d51048600a80f3007e055c0e3812085770c0c1cd906a857317dc3134121807e04845c5815d1735048600a803f00fe0c0c0ab87ab024232d4115cd79007a09dc83d8e8305b242fc6254121802a00fc0ab87ab00fe08ac090822506260efc37c8f3682430054090803e8457055c113c0f303f508961818e4f1c56089463b87c11c09089610582770f11048607990d2813303cc1818157180633fc3d58e11007a09dc0b9907b1d063ba416c8c890f7a010c115407f807e01fc5e5809902ea36c2057c40508061c6a04cc03f02ae01fc5e5801502de334c07981c680ff00fc0ab801501de026403f8db101a642dc630407f802a00fc0ab807f015e334a03fc099002a00fc0ab80ef00fe318406b8e3b040618940b98e3c8133005401f815701de3fc404c40bf81160c141d18fc8815f03bc7f84099802a00fc0ab87ab1be2334c01e8d7d041201fc63082df0362024c3b787b906ce0e6c113407f82ae25a201fc01500fe02fc059803f01322f4406c80dd01a236dc7318c6917ae40f466d8031040e09e4057831311163974733846f0ce201cc08ecfc104a102be13c820719b6394c1b38375073a093a04cc03f017e02bc05880b300fe005404c8db7023a034c15d8c68823b36dc6c0805d19b63ce407f81ad1bf2081c01e82e10f061e5c7e6874d1e9e065c2958277040e093c128863906960dd41bd90ef074902667ac807f017e00fc04c8c690242360405880b3002a336c0d8811d0626104c07f820705c21e0c3cb8fcd032a42bc1274121850a399a08ec03f1b0202646348cdb036200dc05f80b300fe00546998e5301fe0df47b2878d0f261e147de811d049e0d8410282071bf20a8c02382ef048902667ac801500fe02fc01f80991b0202cc66d82251b7a37e401e83670392081c8088d3305b2048487e409984ee02646fc422b898e02a2112ce5306ea336c11281ab138237e410382e1049e3f343c14225a05640446998df905b23d94103803d06ce048611387bb0f2502660e4902a807f02fc05880b300fe005404c80d901ba034401f8d751b32312c0908bd719690486141803102420c4c44590e51b2a1d7c039846f1b3904866c68d1506fa03f48138fc7029900fe05f809901a201fc01f8120841b0a0c8134121a1a20a1c646403f817e026406e80d9019e01fc00a803f00960a0c090831317ae376c4458de30f5a3742090c03f017e026406c807f041602cc09090571b8904861058fd905b20adc3e68fe32012409c80287f2807f02fc04c807f002a0894141831301ba036410580af0166033c02e803f1986376c07f80311116378c6e886751ffa21ec3df82d90ea20fcc6e6804f213d00fe18980dd041602cc06790e50ebe1e0c3da820d006201cc0908c07062602cc87280ff0f06019c11581ab007d08ae06781fb040218940c4412181fe340c170836720f606ac090822b05b21064052804f1d8908361898cff1cde222c6658cf7006601cc68284630cea33c443d804f0419089604c807f050602fc04c80dd015e02cc03f82b904491046105905719d10ae615c80ff00624264105805d07460af43e687631fc640243a980731eca3ff41f8843b0cce3534178c4e908a90ae667482f1194d089610590571d4d026605f80b100fe005404c8ba7044a312c0698d7521620ae47ac8cb48573110c208422585760ae46c68043016632d422087731aea0ae46c68dbd1af232d401e80b320f60b6480881ab1a2a0de411244419b7a35e401e82771a6d0ae622082b91896034c6ba817d20de1eac6bc82df1c6111060588cb506ea42c4208d0270f863d5468a80fd02990ae644687e71085026605f807f002a0ae404c879108221dac04c879121921046208827320de1102208c411019e05f40e347b18a5a15623c8c09905761e423d6c67521c221ea3b9c0cf1ea50aee1798e2081330c4c10580b101660aec04c8b8b20fa03fc819839f07ba0f841b987390f5a40243b5902681330264220841089eb315c7418dac888311040698285191911061428de08823434406990c681330c4c10580af0166033c02e84f504e60cec16c82b70f9a411c3c38fe30ee6403407f87b101ae06c401b8441023e1d4c04c8d5908223e946a447b1a1fa30fa27ac0b3019e43446ef8441194e3a0c79c8d2685770c4c05a80b3057613d45da80e118061dac4458c0922262fe23d6c0b50166033c3e68875056e0b6419f86e9219d13d67378bbf04ee43221c5c873107a16da15dc0cf00863d4c15d820b015e02cc02e90c701c22fbc79c87ad071642e46538d5d05c203fc01e87831f9a1d347fe83f10cce19c485e438ba17239a215dc1c91eb90ae605f807f05720e2c15d902d1cf10aee1c582b9057601fc05f8e3f0096033c816905487170aec03f80bf0166043c1c542b98576043c03f80bf01660e2c83882b903d2315a15cc01500fe02fc15d820b0166033c087838b05720b6415b87cd1fc61fcc10582b70f9a4024087838b20e206ac3d88d2c871741fc67042bb80fe082c05f80af0166033c00a82bb071613d47558fef19d2371407f80e11d4e3ce470282770086082c02e803d20f600fc16c878301523f343a684c51ffa0fc474886671e46) (ReplayFast.packedGroup 6 0x197c02a8c3e9e1f0b0435b457f8e6a15fa762c02b1e1a156c095812903f53aae2ea85b6886b006421a4ea78b4e300a74dc04f01593a46068802f1fb5047608e80709d071cac3a2485d90ba1fb273cc887105a151a734c549105a221a733c5a117a1398e425877e9cbb122c2db4e5b8a4e152271dc3d11c75394e3f2882e9c9f14b42d1855a9c7f00bc0364e3b8b9e3e3227ac4db09e9384631d871a995f169470e4c5198a232ba6b7cceb036231e2628ce11197a06c46284caf995e35ba718c5d50b7138ae6c78dc7035e31e2710c02f00de40fc43e4e1d8bee18a2657ccaf03663112708c1ad035e309a702c1b118b137e639687469be30c5410b826a9bc73f0c0a64de18622083c14e826a8e071c0c384856a9bbf14b42ac85830b0a13c4795421d843a087c38d4ddb9076214430c480981160bec3bf40a981520efc053449389b60fdc22588090925374631086089b9b137c1fb86750895371633a84489b7b040469b4db7861207847fc4db182ce054a6d6c60f0bd936761d981a09b331c7c39f4d9581e603326c8c30f05ca361610882ce9afb009c6968f0d027d2f6e6be8bdb050638926bec29704fa0a545e74d798a6e15f4202871a9aeb12d42598c28873b0e742224d579862059c60c4d55a04a16e2695c0650b0d324e07a80e7185d323e6aa8d570cda34aa644cc8f1926137c644403d8d6200f26aec2dd1ab9323e2698c8e9abb024c81790369ab3416c2824d4d8d621b8a6a4c3170199350e35b8f629a7f03f40808c1a9a6f016c7f04d3380aa00aa696c6451a4f1ccc38d4d1d89c619ac2234d19819603141358d1580360202689c5751a0b13c422c443789da10da681c3b319ef0c5c1ee434387663dca19ec34301860cf2678c51d0c5533a6788873c99c314942c68548998714946614cdb8bae4064669c619199721544504cc38b1a40642a48ca790522272646c5350b91051e08181a08283051c00c814098ef1e8c4284c69881a151a630c7150cbd315e2978558886f100422a442d885a007421b40a981d602a2625c04f098630fe1fd842e98131c3c3304c078baa1862601c52f0ab52fe6297855c97df18f45f5c49f0d692f8e29784250ab92f7639a858897af0d345cd4bd38e2a198432f805507fa10ba5e8c52d0ab52f2e1a68370977f127c2e64bb5884a198a5d3c5110c5d2e6e39a8386971720a43f64b758c7a1ad24e0c49f0b8d25a60288664911b214430b48438e6a168c2c147f3833a17223f3c64100551f4629387c19f1e20f23ddc31707c11ee609c855c8f6b190431f802a8f5b14bc2e3479b8e22171a3ccc5110df10cde19783368f2f1c443a141b9823606e23c8c7e90f411e3e16386b68f1718f4330478986920ea23c3c1eb036d1e16275851701991de629385bc8ee70c5c1d983e48edf01744078ff71f7a3fe400582508ed7039c066475390ce22023a8c04f014d1d3625584af07f6133a295c74d03ae14aa3a6c74d1a26077c6c8474d83ba07640f08d188c7303d43cd452b83b607646a144f587ee11bc115c447210601c20fbc4f10af608ac2e081f70c050e961d28bd3061a2f72221c0f52115110602d8569111e3d5c0aa44138366024a208c03501b60a6423d80708807190c35a43a586020bfc5f5439da10601ba1bdc5fb057714d42e3422b8b823c3a112c6ed0cd61b82091c72d0e8904861bb814c813314d42f785c6812b040c0dd81a080ff11f4353403f8342069408585c6807b0b6c1048fb2802b005401f807f1c3a44340ab80ef007a36dc0b68ff119b500f60ab80951cc600f406b896918d102567ac815701de336c0b98fe71cc900f60ab87ab1bf2081c02e8d811cc609dc3bc81570f5637e404480ff02e600f41b38e650f7a396c4b48c69036212f404a876f0f0e1ee43a9878f024501fe01f80150242033c03f80d901ba034404c90e8838f0c0c10583a306fa40a204cc09902ae071c5eb817b1fce322a0e3c1570576439a04cc15719123fcc201407f8132048403f803f002a071c1d28121019e00fc0ab8ff0838f0c0c0ab839d0f56033c0ab80851f9e09cc0218b75044a034c27a4099838e01fc181803f02ae005404c8ba7196a1eac11540998242033c01f80990826055c7f342bb839207ea04cc121007e026407081611ab1026609080cf007e055c04c82bb1fe22ed215dc099038f048406781c7007d0266220803f013234740ae8cc28133048405880cf00fe0c0c105803f02ae005404c80d705760c4c20881fb06f61e2a208cb9b194e30fc3d58f431a4e09cc6c2437b82ae080c31081fb03560404819839f05c10aee0ab82bb0f56104469f8d2704ee0dea208c41102ba30b2208c30302ae3d0c139815d08211106090803f0826110468e81691bb91106067815703f6071422081691dd2035c64544419ab2035c61f4413882634040ae8d5a882705cc0b48ca6844f15842f64121844e0484209803e8877192c800441382ea43a2113c015007e048411380f3038f055c0e3440382de33fa113c16502de329a090c03f0242089c1d2cbb502c22e6a1cecbb502da2e2a113c01501de01fc01f81571fe2089a1bdc30317c5089e1138d7502da32d2113c1570f5603bc18190d30fa208948428ccb02da36b2112cc2d02da315a090c07f007e055c00a80f30242071c0798157044a2e2c101862502e63012112c225196a)) (q (ReplayFast.packedGroup 6 0x1c94439517187962aea670c11b19c145be20c8f6ea2db103427984cea2d7114c34551078b1a046c0f5910719c145a64128f1122b5459e2c78ae0a2cb0e3c54f5163871e2a928b0c42922bf0904331515d9356046c58a515b8dae3662838c429099d22a60309071030a22a28acc59915b5455e0f581b491ef07bc47b4c7783d6187463b81b4a2ab085c18a82d6a2a7046c0f58cc4a2a3030c16b8025034144c62cc858d15a13b6e27e8edaa08f2d943638b5894ef29c4537c6c114f129b653b8a6d0d7e29ba53bc6c70d8229da049c2ff012502fe0ec80bea06703748235001850640ca457c8af200136de02e8db69b5b135c6d64ddf8b46377a220c1df0881089627182249ebf0a047af505385fa414a7f8c0f11fe11d6e06e875aa17713cc898509f88de427a85bd0b721753fbe0ed8fee9b8b138c6e2514f86263652209c037082504860ee8120856b0c1415a514d89be2252449c4db112522461838890911f017c4475041853e410288ec1832239452e1e68f8c815303ac054487d81a221f27b4c3171ed1039602180e49e2f0c5478b44ab895612a4297914987f615728a3c675045543de27890f6a28b0674892480b90160004006839ca187039c8615143841e09b28a0c383119544fe1c4913d8e2e1a1a464c379119144ee38c8388a083011c8204fab853a3eaa3a7c0eb015508ae115874e86f7082c1bd51398bfa3232870c05102892bde8708af70d921b1c5774af7a1c22d5c3668af6a1c31afc36186c115e135be6b78d8e9c0b43847028d76a26f3b945cf815d171d44d6392872116c52dee0b98b7aa2571a6489551338d321a4c5aa513188d2434a850c7330c761a0234ac9d50d2a2b727b0d0a11ec142d6077834090f3428460788791825428685a90a0a25f046c661512d95b644ae34f89ea8d1b1a3434c8adc8b83042c2e051299f8e054a129c46b0ce2094c3e187c71eaa20440a980bb0891449e1088246a24b14bc2e440d781ae13647ed51238e364204890c6470055447e1fc8f1aa23b03b404242e185c20f8288dc649093a1ad2859c0f3216607ea88cc03101b601b288bc20f04e13cd617f80e30dee3cd288ac04f0149444e5c78165195144462c88595160d443e0248fcea05319d4814510d8a4e151a883c82710a21872877c5230b1109d61038274a1db187c2d98602a1d3138469b4f6987563da2873c1d101be34da872c3731a05438e29f871aa1c306cc0d68c4ca1bb169c0fd50db83be15a40a750d3a1a611d423d8ed8a1a73aec2408ec0a1a31cd41c650cf8cbe433638a855c976f16c42d78bb38a5a15725d8cbb1176e11745d94b9d88ba2e7284fc467213d22161be8884a193179c4268794a18f1db404b47598eb2141a785c2b31e15431638a90c18e1e162285fc0db04fe0bf442b8d370ebe000c03650bd88d611dc5f650bba1763af42418ec0a17711e423d8edea16f118c237846d1d9942d6236846908de3bd2858c01f002e0eec1df813ca15f082c7fd4ffd86063ff26cfc2791b3d377e39a8ddea147300422f8bf684eb09d481e506b8e5e41aa381c7030ced4286850847f09023b7a850ced509063b6284fc46117e1427631d86609feb138c185808900723fd284cc7150e1e1612839c1eb116536f631d86629ae7205c3df4689861241ca342c6890e1e1a1262acc1d1893074460c4bad975a35cc0d88c54975b06cc0d68c48974b1c2c383856a96ff1cac5d64b6f83ae36f25b6cb6d16fe2dac0d78b7c96db2db45b781b117492db60d981ad16d941c60608157040641c2842c3670cb508ae009800504552e262928f96970f2e2422e8b86a0e301848384c1788d2119c60b4dd383d6374a83ec0c900ca182483e8606a0ff01942968584974301940308c111742159c5ff507d8a6a16125c9c169172541c6772907102da41ee0b08b7aa0e33b940308f01972605745bf4ee582ea05bc0b28c9e9c97095c7e381549c933b947248e390cd6392a772cf011dc619b47724f018ce219d4780506f87060e241aa83e099d333a4427505f80ca018c6a983791c7136be3a0905f1141339640088a2975b0194031868897572eac1408bac915f0a1c14c8dae914b22bc4524b8399ca2e0c1438cd0a0d7018c830c3d720b70d541c65057849241561dd8246a09b1c9485a8f96a09314947cb86171062213a823c765101a11a4222800700dd40f617e8ffaa0670594850474f8e9e0942817c7150e320882816c20720530c2c1285023a1ba207a806c049010520164028818a00b3d4422a50019b8209fc6da4d5d8c861a023cfc3fb094d065e07f81b1032d1dc639787448b8317040d441959f3e09a2049c3a305ba024c0ca8003001e3572049c79f1fa6411c3b882b5000a024a7f9c3b901493fbe2da81989fcf078418690609abb0bec6ae4fe183ae04040aa4fc98a6e398e204871a8fa7170c799437b8606095a194c05308610c960ee8154863f125c1bd42b7811a1ac410582b71ff6094443d87c7064a1fec37042b7863e0adc3e98fff0ff6410c19486e0863f0c8418f8e630dc13f061cd839913753ece21580510cc522f60e0814691632bdc3688a3691571fbc41f85b8914b2294455811b115122be45e88af022a22c245ec113022222f27c7c06301993d9639587429ebb14b47abc7350e353d4e39a8f4f8a6a171c21b85889e87127c2664c3f8cc2) (q (ReplayFast.packedGroup 6 0x253a94ec5ff092e172a94dc4ef0c054a66014853ea52f4a0493d5295815e116a949c5830b0a13c4303456d8e5215b2948c0c50c114a3e2cf8acea51b10fc76f528b8a6e3c62944c537236d3e8e2448fa2911b22342db52878a6e1c6a942c8390b714a0e20a84f70b323e2e7c5910ca50320f4414910ca4ff13bc254527d882a3dba93dc5270b7149e600d8029085d349e31d8d269c63149c7185277847e1992939d27324d149d632082310cc541c60509070a4e7166c2ce8ad6a4e32a6c2cc8a86a4df2cdc2938b06a4db294c534859914bd49ae52983991265494e1c79252a4d3255449985991275499e1cb8908a4c713ac24b84c6a4c313bc3045131a4c644c49305111a4c644c449d91111601498e9318b06a4cb114c342526395ae163c59152619602164c567525fa0761744446525d92460e5452252438ab2490c2ae525b818a180a92cc5d116590d761ad835d0055495e3208220a4ab0e3c1cc8928a4a70e5c4e151afa35e1332928c0cb0c05493e1fd84a8a49b17444468f06916322c436186c50d7e2852509ca130d8a1afc51d5223a4461b0c3628a16a44728e43688af8a3ff1ccc8f5c26123d318ec341501d8e6640728f3c2650d05474610982449f2316347c844098812197a509cb650d9628e2458ca13116145161fd84ac94271b243658a1296af15ac51bc835107928b651b86cb0d8e28b251bcb570d9e28da577c3b715de47ac8ff50dd83d61862577d1e70afe2bbc29785c923a2451486e85110c56189c2d38c77a41e07ea577c3b723d631dc8f48aee98ef31dc8f5857f228a488c2978425076e157426791b98096029407486fc98ef15fc29785c923d6451425f855d021e46e42c584f3031e2d3463b89a8a497098c1ea83829633175458c524986221bea923c7130e8549161cc894ca48704c42d752418e6648fe323871aa3d71b048f5523d809603a405251eb876e47aa8fbc5dd0baa2c8a8f5d1eb23ce47da91dc7310b5d48de27b8616a41b04c486751f986aa3d7275dc47d08ee11ac75d4b1f8bba2c7a194c52f065147ae8fc91e923d60edc90651eb8afe47e41db914523d61094297855d246e043c2ac858b093617240c791d1228a48ec8ab81eb0f5221641c7861d0c321b144fc84f311720d54267804b027a00ac2d18641143e1c6c2eb872f147d48ee3628a2aa47319041188660a46f14443158fd9099d48d631d865ea4671cc438d43298ab2300c1fd8328a1bb43742548029004600748a485a7212d437606284e70c564374313523192ba168c592522f8a5e0154028855ca45b149c915c525163948a6400862b03c60fba913c6c11345489636d871f0e79416e130905aa4430e5c4f2457f8afe479c9109223876e47fa910c57f23ce47e290fc0e7014948760898924a3cf464c8f384aea43721bc40752178e221d1a2bfc57f076e486c90b8a78a43748348cb86c524330e3c4fc5217a32e458a393c3470e4e1d5a90ac3390e01484e31b86db22e915fe2bf83b724211f9e332866108521f9a908cb130d8a28728c1c855106e20b439091828aff0edc1dc857f135247ae3628974a30714942eb91828aff47ac3cc857ea41f03cc380520d8d8a27d2904c35524071ccc1c45201a0ea1bfa2bfd209076e4804905857f145638463628b4c8aff046c1db838f240638442c5859922622a1c1aa857e9c2307ac3628f91154a2cac1aa8e10a40707ac08d8a0f13f216641aa92030afe3e4450f520b947e1b145b35209876e481e4fa92058d8a29e2708d2030aff14d42bf87351c2210da901c5a90a6a3d4c39a8e10a1cf03f48735201876e47e48ffcb590d9e28e28c6d18d06d147f639a8582a3f30edc8fc51fb8a2218aa8fcc6c123ef1b1451851f58a22189a8f9c33906620332490c1eb03ca24828f8ca7d0db629d254ec38f1539478e8f18aeea3df013405651ed8d86263a8f5d1e9076e47ac5774e63880e398a8f5d1e9076e478e36091e2a3d3464c25491e789ce1be28f2c0f70675416e399905a95df2bbc36786cd14252bbe51686d115dd478e36286c3142147862178662a38f471c52f51dfa38625ea8eec38f1535476e8dd897aa3b31b0c3608af2a3af0e3c54551d5872e276a8e9c4e70dfd474629e819f0b91473e27384a89f23175c7c851cd86aa34b28e5c40109da12a28e4cead1d3e117474a51c7871e2a428e2c39713d1470e1c78984a3830e3c54a51bf93760e4c52251bd8e3e2d528ddc39712d946e625f84e70ab214c429784aea36f1cb438d5191818603148c851b5818a12ba8d9c1eb03ca25428d8c12b005546be25784e7099d4526015813d229146b61cc895ca35704a408647058e0a1d028d4c1eb11fd425e2ac855b07f6425a58cc5d716311ee621387b8a34f02543144f7ba2ee23021d4cf7b0751223641d888ca34b0e5c4f851a38732259a8d0c39912c5467e29b802aa33b1c8c1e6873ea32f0f5c8cb519b91421cf28ccc3370dfd465e397874aa32b1cac345519388120fec32f519185ae00a4257518f881a197a8c6c70b0a91462e07a851e9f933f2425751898e3e1b5c39e5187855a0b94155518586124002482c11b022a2412755c5271d55460e2a3856b08ba185a8c0cf490e3545fe015835d1ec314e438d48799ec221e28bec53917b9419e0719066a2f70e5c4f751799072213a8bbc38f119545d621f8676a2e7) (ReplayFast.packedGroup 6 0x2a8a9dec4cb0a1a145406693bb86621bea9dcc4bf0df14ede388871302194d2e738863d26964ed6212865ea73310a493b534b839239c41dc863d0cbe2dd462584bf09324d2c9d780cd03e60ce49cc534b86621bf2738c3bf039248e49c793a9275a39c41dc93af269600ac98092e50c3e1be29a5c3b9244618f49a58660a7671ccc9d8c2610d054ebe9878f7aa75b18fc211865e9ce3488c0e4938f275248e431e865f084639c49d683b916ea4c3c9a884a326ea182497253ada71e0724738863d0cbe108c9d492391ef649540158f8716ea4b9425186089ce318f433083b9269525064a08e7107da371a049cc951cd63a1c6d28eb301aa024a9d5c6650cc218fc21753a9885649da9d3c383053a19849d2c7170e1e0e1a9d1c25904414e867e782aaa73f09741f0539d8b9e18a2011c017004610ba9cdc7330d0d4e6603d80f883930efc0e453978c8208cc33050658a1a419258ed1f7163a2cda9a2cb110db62c4a8f0c64123c14a1e1aa92b6a3ab1cd494341c9877a07248ea8425268a31862128c60a72b04c40fa85a70c5207342e0855aa727091439991e683930ef40e452fd8d8a2caa0e4c1c90b164bf47e081f50c5e14448ea41c983921e648ead33d22db1b44822d1d514b1072698381c911c24bcc9c79341208a122424f93910a4e1754940916d11194e469108a64a5034a04755538fa6aa488a9c6c6d113b54e2e1229389841e4ada696c34d1a594e1e9b386fea70b17bc64651d3a6b6474a9c1c43f16614e0621185310ab94dfe3838740a6974d0c6c8934a9ec31cc47b0537d8c7a2dd435b936f9e2e4dba9bdc39313f14de63628aa4a61728745128527261527de1e683cb13ed4dde1e583a6a6eb4a3c7ab537389d618229b8c7110d054dbe34292e10f954b960cd92e4a6db0c3c1694f578a6a3d5a932d2e124c94dae8c984aea6d3464c254535b81964d6a9b3c30f0d6d4d9618782cea6c707bc6f350458c7a198482280550cbd4d8698d935f86260cea9aec6d115f94d6e062833aa6b3084416a534b96ea4d2c8e98b74a227444c0b7815d173d4d5e28d86fea6ab18f49a9cc3f16e94d461fd802aa69f0fec8e984a6a3c3006c01491e0a69b053c0048856a697464c2535349882a2b5a9a3c407094d4d162ae81311f814d0e31e86b6a65b06142d7528ba65a2f6e98a928a83971d047c68bda83930ef407281c91f82072c0c25341a2f61b1499e533f93da0e5c53a533d93720e5c4fa52dda26a4b7299dd07d1a554ce695b8b9b266f0c6413552618b9249842e65335887e397a999c4f108a94c5e98b8a3ea6632b0c1e28aa8a65f0c1c114532d869a3d5a995c46117f94c9e29e819b264e4ca693f85cca64f171c2e484a903363d42915d2c924562c0a873c08d09be439a992cae10d862b32991c733251e1c6a802c39713a9272e1fc9004938b27141e289caa0a30f34828532194c64c7e1cb89e2a63b0f2c558531b81860f8298cca4d056629e298bcb6705662b0a77ccee3182e3be298ac7351ec1411631e86bb208a1982989c35106a600aa988c3e117354a3e1ab928ea61f018c06392e6a14f013c853530d941e28ac2cc8a1ca61728e451a8a0113ea287431b871f26130d2473c528f86b200aa939c4eb0a350ade18582b6a17f017485f52698f760e128e2c4f70c392c762eb8b1c91cb49cc934928f160d23868e28a6891b7239447085d111b54c1e53e839713e54c1639a853906b21c6a981c5290bba3e5a980cf0d005604ac2ad52ff8b322aaa97ed26d25f74bcc8e283970b32275297cd1fd0b0e14dc22a52f7871e2a0a96dc719070949c6936838f24cf49c45484dbf95ca2c5c2cc8b5297b71c7c551473fa33a2f6c39f49499f9e0a924a0c3e707d236fa49fc93f129217744a04947929e17444a34d9f85fa367a405c05f10153f0696d8fc124cd4bd697a8393072a242297ac9290736270a979c9df072e297a978c3cd17b70f2c5414bc797b60a6c14b8285178d4bbe08281070e3507ce0f980cca5db1a5457152eb86920d1c53f52e98796456a971c4f725c54b9e1f08382a5cb14f42e452e3882a166476351bfa4a646fa6a5ca7b064e26ea6a3c41915c516466a58d470b3a1644568449589961d3424a8f4ca5c31cc43414d4b960224ec2cb8ace9a8f24cc2c78944972f352c5cb84691a8d4b7e12c902ea5bb1c7c59452db9f82248a8bdd17b14f1468e8d18a7ca5b30fe422b52d7855a416415352cd8d1e2d8220dc41b25994b562fb8f64a2eb1b4c8ba52d38732297a968c7210e462a4a6aac7210bba14a46aa873ca59f031430552cd88322b32965c3d90e894b2629385291601142e289850b01994b1e1cc8954a58b1cc438d91218c8a4482961d24100554b0620f855ca57f14b42ae92bd80aa10c401482468e171c2c2dc525d8b3e294a92ad25524b949169228a64a57708bc11d802aa57329f41c78aa8a56f1cd41c452b58d9e1b0451c50258baa38c48128f8ca567477453452b19eca1bec6fe86f8a2c7458c53c51d7a3ae2962957d1c114c94ab63008742912f038c3788301112d4aae3948347110d4aa621c8680a54f1df442385e6a54b1c8429485dd1aaa1d02439c3470e5221ca669ccd30e814a8e6ed8f06a5430e3c5504a2d945a1afc36286c1145d33a6674861899cb33941f74b1b8baa175c58d493f8baa175c49f529f8732))))) (q (q (q (ReplayFast.packedGroup 6 0x14c093802aa2ef13bc25351418e321c4c2c147538ea619da87ec6430d0543c6267851f0932133244fc867113d1e1e1a58787078a1e84845c7e9074d421e02a9350857717f415d507396b241be3668af8a0c72a8c1c78a74a0bf03d47f24e4581c6421a71cc05920c5375612283b51ee508361bc820c9aa703c4030908a9a5f10047b18d430c86116a26dc3150199111626d83f70889087e16982cf043e1ad25fac1df21e12356078861f24e5047e07584e70982029c00e84a68193047c4608031071e0e5c46588b7019223b446a86bf11dd235603180610d8a22e419a82ac81934f1c83580c9018e030401088d511de1adc35a8743059e180c19a849f26ad23569e388d4974343ec15886b691ab018c03086cb1172461c35b41c5904e204a0ddc0db00e1050e321878e823f235c08f814302ae16ba0a1c11f0192182401888e3018e018c0a181bb038a41bc46541c591e21c84087858b00c2417c0e288d30aae23446978daf08d211745fa41c591e234bc66141bba7a2238a0a1c8ad023e162c064860911c6018c030818503c623c49e88619109e3c4480c83c31a5e450208fc8e300c2047c0c488d7115a1654889411f91e2032430488e3003e005c08f81450286235c2eb8ba1277a35840318e4502ae01840c5828306f206ec0e28da5192a1e0e068802f1f69047e46b811f11aa032430488e3018201845d08783115a04c43f947838b2a05946b0411f819218243c188d7174214bc2e48d531166047c7c281bb1ac222b40af8de69aa7007c00b81ab027a030403087f38402062a3c1d3cf11c51cf63d391568063230447180310b16018439e8f3f22ee235c2ca818b11591cf6018871127ca047e2c588e3277a16547c288ac806323049f093e50ac24f8c39e85a926c64f8c9f280c90ac21824471806500c200c46ea81ef20e64f7445640318a82018c9f1806501924f942b0860926c638e46a9806117fe1cf447887110182080c100817f02ae06ac67d8f7b275e00c407e811f07061fcc3c183c311be3f5c87e92a4a6c74f947bd88d10e6610fc474473d8192158430488f111c61c44060806500c64f4c76e8e451ac2234c39e88a110aa43744598f85115a080c9b153e3a7c64f9646088d722ef1cd48bb53e391c6158446093d127c31cbc8bb53df89121ad29eec13103094f6e0d085c8a077064481d53d986920e9a9ebc5250ad54f561bb8e28a7a701940318e451ac23b7439e88a12306234239ec71d0e821cf41be867511961ccc47448db88c63b2246ac8e311b6175c2ea88d4a7a323c49e7c5d711ad34be031837706ea34ba9e6c14503114f2e08d854ea793056c0ac8bbaa78f018c38b93c58e1e0e229e1c3490ead4efe0638063069a0ed41c183890e5e0f829dec8d30b1a238a829c37920a5104e06984129afb00a46be42538ace094a7eec05b1fb94e9e174935916ea092a9d0c475006a01ba819c7c30eca01b40028250873b057c81984691eaa2224008800307392dbe0448b6ea73f011c7c9537d80a63dac09f534b83ca43129a2c23921394cae1dd9254a63304dc96b530b80f6033296bc5a70ab5498e18d86faa3e3125c2e350c58a4e044c2a48f7f1f3541962f9862a9ce339c45b286c915f139c635f86c315f507262ea8f8c837b1adc78b868a81270ef41df8e710f320724738939924720ee40498425275a197c38a855d02564ebc015409387724ebc0de81c91ce24e6491c8093246a197c31f906523e2431401592e524c618228f8ce71012648d432f863f20ca18f40de85b1235e42948f8913124d6483685b8bf32656304a8f8c65f0c7e4194862c5b12131419621b82f1098d024e0de85b1039239c49cc9239084200ac04987150c764194972819b2666173424b90990c11419638787150b623964898860508ae49ac8d18b1d1df63b7481284671e423bca820c3e1070d33be67780c306623f3c1574e598b0a4ccc2c14cef84e24e8419c82a68127072491c8e71273206f4210802b012614f4972819b0b9a125c92a93750c11024e0e492391ce24e640de84210056495494793b3262a44c41dc81c9247239c40de85b10cc233bc9358e592732108401581ab084216c492a9399251e4c5422b860524720b548d1926b0cc2024c98d9059163a409677d8edd08de3042049c60524aa468c1c193a70a56410443c84c5163a024a72cd37d16ea12fc21b93bf10f1381e947931499df0ee40e492391ce24e640de8421005619842d88cef24d649549d984571c0e0e0c98d83e106624b5a703d04104ba419443c4cef821616c494986078e6a49520dece71037a109490641bd87724ebc0e48e71273248e4677865f0e2a1c5c31f8e07039233bc32f863f0e2e1c5491c934b1ce24e640158125021a049432f863f235e06f430385a9030d181e31f870f0e2a48d49e284c70a1a0bc430390c499df07247389399247210849de87150e2e33bc703c02b024a066c0864cefa77a197438b87151ce2108420683b9039248e49a582d50fce04949e1810d0e1e1c5c9cf818f0c760f7c95c930b25e233bc9a291f1169a2a948128b3c99df39646778e0706ce4c629e2cf631e9a16229e1c70f0e2a162c9499130a73f0e249cf8386a78347f438c8b9aa77b07243308e71084248e49cc802b27724ef29dfc2a30e014ef609293bd098a39bc38082a3030947c636d91f1071e) (ReplayFast.packedGroup 6 0x2dac6a98c3309ca076c4104d5380ca0c5c2788d531a9230bc07684d9112e073c60e4f5fa20a138c26c84e5185630bc61980651ebe082c6118317088648727afc6ef0cda0a0417e82510f8e21c43534e458dde19b414082fd1042022c044800b1846306c7af825107660c5c16c87c705a61fec35586e090430bf47fd82750416307c7b48c2288230a0405d882109e610446498c1d039e0754a324411880213b403286ef0cda0a0417e8d491846082c7fe8f5f0f861f1c7e682db1eaa1fec3af8c1f0dc21aac8e584bf185210445b58f1b20b23d6c2b0853502ae30649cf837901f60542410c6ef0cda02ec17e8c2f044a30ac03284ed08022084a338c2728c635246118ffd0f8e208c3fd8e450dc212c435584a8a8cf07840ec94659866170c60d4821880213b43778f33095e12c43558505220a212c410546386361bf4377824d28c6306c0e78c1d01da0ab44f854638b86518661993e583be306208ec00100160472784c08d09a641da43ad05318311f760718f09185d1f5661a8225852e1bc418080e3044a0cac33584d50faa21d49f247d58de20c040718225065619ac233886d0d9e1a8a112c66b08ce0c0437880e309aa1f643ea87dd1fee200c4118d1d089208943728e450a120fc41fb85d70d5612c4616927f1865517661286f104e6038c2348c3528ba517e40787671a3a001c038545d8cd6516e43786a6a8270fb461253db88de30d29e7cf39266309dc60f521d87da307283dc6e51b5a211c43b50238dda1bbc6178c250626222a710c67507e6138c2254e1b87560efc7b94df3819a1d0c27586fe9a4b0ce438080f1055d327e49b839914b12af614c828b1c352a8655083c5157930f61e683cb1501280e2bc85730e3527ee4fb89fb078a280a5c9c57b0afa3e7a49ec93d04dd05de0bb8bb902ca347a0bbc17b172505c6978933082cf059c0b88177193d30e661c82df05b630f261ccc3905ba349249ed117055d2416482893c99ff4a3c5cd44b3896633fc25c8c2e896712f42598c2c970703748118b829a9b057c0a94c5d803a11525e7c5f90e852ef63c68fff056915fe0688e20895b49fc256857f27b52eee02581449757014c0a24b8389664f3a5bcc04901012dce1fd843296e30c1c6a6497d92fa37cc14d8bbc92fb0a3c1488bce920f241c4be8b7305022dc24bec28705323172483cc7128262de2457c8af17562eea482c905243a25f2479c90711e51f0629387c10b6d25ae1e583cd14fd241e0f781e512d523ce48381eb11e52e065c18b81172209fc66b4cd1821206825c0ccd105022e02446c52711193c069b386fa9aab06446aa4ca7994e4432772cee520f63c02a2cc46908ba2fdaa2bc43307f6132aa2ac4731da93b5e61f842c981b30342378ed6a8a707ac7cd54518a5a48caa27c7150e221a02702c261070532ee7028cba99a30a1c14c8cd0a89b1c4c38b8680a1a709841564cb388de434a627c1b1189d2eb65d68cb2a27b1c4c89e4657983e195c614544b8a5a16842c25449835e07c2a23c7e927b135763958d5ca88b098419a82a6a19b10948668bb4a47f1cac91f5443804e14eca20c1a10b99457e215915ea87f19041198bb4a87b17f4379468b8d161f2c35a503fa07e21f2a1dc5c30c0550e607e8150a86f420c0394751898a1d42a1ad16514e1251e28b8946a2b32c348ac8b46a867264c08a897a92af2c5408d8a7a928f07e4317493f927e251c4ab54318aea1f2aa17c4070b7e12baa16d2ef005550ae297855b2853051c2e650f5803643d2a13c04b0159509611c8660a84710942ac4e079c0e00aaa10c4ef0805507e3958682a83b12140e2910ca2eb1a4c8ba541b80b2016c02f8b98a833016406d82fb0ef946ae2978355033e46aaa0bc52d25b71cd42c248058b4e157a20ec3f5091e201420e40bf8746137c35880bf03da24b2421c52d1085451e73385a11eeb014c2ac4ef19eda14947ba4e5d8a523972769c6430d6d3b4608181070b91390e28884c69c830dd41844c43836606b4621430986120952712c71125b5380627191469bdf13a422c428985120a5c14882851bdd0a26700827705123892700ce0104fa37ca71ac62701ea18a26b8cd711c823b4433a8ef09ae335c471a866b1c8535c6338866d1da5311e62381b1035a314a623cc47036635c2659ccb318551a6634c8c20997730c465b81af198932ce66081af19651a6665681af19751a5634a89d513d61a644f846958d2a2b8ca0ac69d16b51a5634f8694a82709fc63253fd80664ff2a08c29900e9503e019806ea81b05840ba8179173d40ce13f9032a81704040a754058c7a5012a04d2ef0279501e16486b6a80b4d9c8465403843a0b3aa00c3b3007d3426684846919f90ffe1ff8430a7ff08747b953fd851601b2503c6cb0d8e281a927c4e7249d4fee0d093f580324fd29fcc34b074d41ee0b681e31dca41ea9fbc65d27794fd60138430838f309c60c8c1b1842071c61153f3840e09429eac37927a94fc60788084a7df085c18a8268a7db03bc1888340a7d713b4200845aa7d319b481687c710e21a8a9f3c00d00263fea9f2c6cb0d8a1b829f1c3fb24fd4f8627286e6a7bb17cc2e453d38ba218629e8d363251e4ada9e7c4d30a094ef602a824aa75f097c0665389847a42729b1c645089e1a1a9abc34d27124ce28c3c23d24723cc4330837107fe)) (q (ReplayFast.packedGroup 6 0x9cc1518c250dde1f622b1cc35184230dc336830b010a09cc61486a9103e30c423b8563054630943ecc6a710d63f344018e4104a24fcc61387d90d563d7a40fcc370d5230a461a8c21010a09cc0c1881f0ac611cc6178625176d207e0c190908d5330a461a8c210cda021413986e90dda1bbc6178c250546307c32b902d0f8e204443886a9186218947948c2b08c20fcca3d46a988ee1a92042cc2101da30dc04286a9184a30d4336830b030630c460c828506f209543e38871103e3e94a4d8c2e903f19b461484770d4a3ce432b46a9986a19b418582810dde44746188c1906f209543e3887100fe1a9c61784771f4a30a22b1cc1f0cae4fa2222c01d0101038e07686a901021aa418c80ed00c209cc1508c25186a038c0668c2b00c230dca36866b0dde30bc2218f4109ce30cc6188c2d08d6158c222921b0d4d1aa6023804918521aa413982a1184a30d40718c2b07e630dc37794648d5330d418c801b04d601246148047183e038c32b82911b7a30ac23089ce81c701840768319019a13a46178c370dda13b461684f1186613449f68c250dfa0a5c07186a918621ef461484c91aea11cc56546a988fa183c284881f10da1aa403f864f0cce51d432b83f9009210cc22b8e6715a94fb603080ed0632033427482a10df24fb2337c66f02a5526e376807ea93310dc616549788f6525622a83f9185152462b3816902a5523e1f38c24a81f19b461b53f384fa038c61780b3019e01847fe825518460dd46138d4909d230dc21c8c2aa07b0fac60e4e4b83ba016c1be800b1ff2401c804800f04ad002e004800b1c9509d6045820b04ea40f460f827304fe39fc5b5506785f20c441898c21184e082c1be8db184ae3f1c7f04d4d8de2419a4d7cc3709c6139426f8c2b186630b42ba8c311da615d47b18bd10bde17f46df86dd0fbb2b845a6859916250ade26f82b6882330640ef8c330176199c2b0820b186226bc6138313184a30dc3988585186a1f74208848316d526be17c80c303ba0df412b87c31eaa054c6d881571f9e2daa181c66718620be4024805516d6307c6ab80dd08fe503c3af8fcd0606308c18a8c2104f24fca181cc1f0cce0ac41818c210622097c61282f705b60a2c4d7430384120c0c13c8250972703bc5b5803301e6307407b8c2f019e030c0e8815f291e3084a4884d309aa2e4c6168c2b04d609c49f5827306e615840368fc31a99524606780ef16d603cc60e948f1842057c0e8803301160314061949518565244135827104e60dcc0368fc50ebe0c147eb8c2702a60dfc1c08561252952560798c1d01de2dac0af81d10116016407b8c2f019e11a4a07875f10ae524e1838c36a92300a406284549727134c26a84d7185a30ac6198b9327d5523e0e88303200146460af8c18a1570bec16d90ab206d45460b281529efb4f6c224477789b230ba1fac3b30b8201942788d49019e0fd461280ef16d61ddc8008c208eef3c5c19993ef1be21ccc1bf867d0e350fd61d985c109e235241fa8c2d0f96170c8c8857d03521acc7be43f5a91e0ecc2e084f11a92033c18b805b011a134c3c0881b0eee30c487b8575185235d422983f5091e00a435582d68eef016c1d981630eee06ac6ce91511a06006401386432645523e02d84372666344c6168027186236740b181ab0eed52362b0948d291619b461a548d8f863d541bc8152a9170c2c1bc825480230044009814f1f8e0942a44c80d101e3d547de814f001e0942998c27301e239fc998534d903e20747f1934ca90f018407780cca90b0fa4613508388de0a6c223908300e9520e04583051ff15206a388c2aa8ff136461b547d88023c6a699d0811a6551ee68e8c36a8f31ce42f654778ce230d24dac20f183e086468a49b39846307c61282f705b626d210cc01b0052086c10c9477042e088c06280ed01e203bc61282f7136526d614689b49367085c61182db186230bc60e86150052114c5c9862d186a0a344d954779406114c0628080a827504c60e5475841e0a7c1355473860230daa38c4e3186d51be06e8070a8db1a8461887bd18520fcc0c18c37044a1bb461287ab28de307a350d46d18520fcc3508047183e30dc376946f85225192a36c04928ce135461b866b28da11242b38c18a8db089461286ed0cd61a8400880ed101a203c7aa886f00fe09cc142829100fa308460f815718323eac2b3837302a11a86a338c370cd63474376880f10de01fc139828505221a846108c1f0c9e51ae1079056a8d3089461b546788d2119422e8b6b18621ef461454658cd630a432b84611a3a486c3515463853601ca9cfc467273d50be277942ea73f1f2c61550af87ea2de46145029811642ba21cd24f061619d4271824d087230d434288eb205211842358c2918621ef460e8c1901be07441bc8fdea05330d4377924f0cea138c353886b100e3f34814524f850230d2814c447002640a2882c0e3061609fc2348e009ff712fc9274e4581be075472247dd86363fec72280df183a1bec3ee4ffb8dde19b414082fd1042306c0eb8c18904320846118ffd0f8e1fec37086ab0d6230b46a9c5c31ec5208627880611a9203b462a4411816219b41408ffd0f8e1fec7af86ab0d6230b42088f628fb31bbc336828105fa0174102800b002600141058c23062e0b4416b82d907660cac60d87d91fee1d8c68e80711856) (q (ReplayFast.packedGroup 6 0xccc16783b5030a49524dfc0b9185a13b41d5830718461acc0138359137d02e61d5939f017202cc17c80fb004a12249f68373103e309c7a08c19186e0c1c1808c23184a364460f840304d61f641398b6b02ca00cc844814c9e830e7c9f68373017203ec60c8f4116d6021460e8161029a1e347e5943709e230dc61983071fde308c1d98c1aa86f486c61b53f3803e03c48474f41a7da0d640138f41185e524c2748c230766043429c84529e8302e49f68c1906e603ec0b2814d1eaa1d941da8489186e0eac00c8025060e2dd461182c72252092c7a053ed89120eac9cf82f9004a100c13853e998663fbc61643aba73e30dc1838c2322aa0c341d553af888230629cfd34d18410eae1d58c26a69b0c2c61b53318e86413e38786b490e319b4185828704a21f1c41187fb10e120763588c22832b306426c80e10c8e199c014805b2662413c6108311042e096c33f8195184630d404583070dda1dfc42b884b103a1b8435586b1185a13b46a184a90a6a12c49cf8504a09f4cc4070820500420c2c9a6808b011a308c616830f042213b460f9487019a2dac0798279183a09440af8fcd0ebe413a9a6c30b00b6136407082051ff240241bc8256a66300840ef81d103ba30cc60e8c2709e2453a6d8c30b0ad219d46d847bd89b2138c3de5315983a0744090814d030a309c1b983dd076a4952932c3e901e63072894c0e1159701bc562c4811869282626c830d1ff106ee13f81ba93671f1c7e688110ebe111c00380728c2b30d43548c1e88d7021460e806108d61854612446b89d603c42358c310c3e498c28f446b89d60fd46158c3508d626cc6128c3501e230ac61b86ef14123e9473f8c1f051a1a92504cc35185630dc3358c2500c203c40668ac509b60a7c12f8c2305ee307c16d8a08958b30ac61b8c25087230824d9c061010a307430acdfd29090fd661a83f5080230b41fc8c29003a13c40428c1d00c226cc61784c90966038426984730c2a344c6248667158a03bc83a948720f2020461082f9184609cc8144ac5985e309437b86fd159518566178473010a307461886150c5e2b124d9c3f507f210044d980f1003a3f3c04281869367133446a43f589e2021460e80612666114c2b08575186230641fa8c21186e30d490d9129185e03c49d789b2a2531364894521b85f20c0493249b3986a01840788fa51cfe136c83a8dbd0cae26ca894c1d100b6038430a86ed08fa4d3428443f5986a44a490d8c2f09e2021460e827b07ea0be417e9265a90e30921fad3330cce13c42298561183207441848c2701c240a45b78c2307ea306a894c085183a13c42298c1903a215849998667017a30d413d83790cdd0c261be9129061109ee13d8281183e3ce4612521b89e2114c90d8c36a43b3ef41bd521b810a307460c81d126625232849c56108a5038606e80e1212544761298b6a81b7037c06d9093983a02145b5509198523cb4615507b810a504a834c45918553d7e0b28b6a9e8300cc60f4297852e3092794c16518313c8e27184e509be30ac6199431185936b62b484489a2b26d460e4bb78ebe3f5c0904b7186ee309a56ac3eb184d26fe98a8452936b0fac6124877a21230a2438c30b050e134427884e909da1b946198c2f185a120406e8f090bb21422436c66b08de50dc2244849a926308c05e80b305f203dc83a888b09ce30ac61b8c2d0cd60fdc4248b6b10d730640b290829093085c3ec481f861a30da401cc3508ce055c26a8c1910062dac06e8185053603cc03a875f100e207c60f90751bc2199c8348449185a15a42778c32903f2dac14986a890070a840778d150fb303bc150831104d6020461a8047009236f40248c29008e195c60f82a106220a444e7847308c21ef6617888b18551b8e1478c1e8d531354019848128de1da4411876710de037461b86ed0cd6141436686a28d4b30a41f994648d430a842b1c7d51849094e042921c81c70ddc60c4085810a158c61a825318561a9488e8c3108d602140718c270d4230641bb89be8d4f19ac61b46a186e6094c6158c35223a30c43508c2f1f4a30a41f9846b010a038c6138c1903ba52443ca881128f5094e12986a584e630d40768291088b39fc60f4253810a038c61380ed04a630cc2789075291d094e3528c1904a6199c04280e3184e30dc39d81dd01da447461885650d4e21246d68c2f088a3c8a353c0851be2308c61b84e501c6309c39d8c3510961a9c27484ed185e30b43768b708d4f212c3fc80851be2308c0458c3709ca038c613873b061a077402d8c3501da26d483a826d184a0dcc3778fe70dc62dc41598c2d112e10047918c2e8d4b02142b1c0e30ac6309a129c08501c6309c12985638542523a129cc3709ca02140718c270e760c3460c81dd186a4474618856504a613a461786ed20f5094e272808501c6309c39d830d186a03b4030907509b6309437786e510ee211c6d68c2f1f4a39fc32b8665136502160428273184230d40308c370cda158c3de804918621f640ab8c1906f2094ca45847d08d61f0c6178c2b1eaa3cb488f84e907f21cc493285610e2a1c5c0a880fb2245094e61a85630f7a30c43ec8c2118320de40428157009230dc33682730d52307c103902d0f8e21c412986a70d4a30ac37486ed0c9e0fe461784331e36399c79447d98092424a354cc35184230dc336830b010a) (ReplayFast.packedGroup 6 0x30b215bc14f1856306407d801f004a0adc1ae80cf01c2036c6178c25062241d4846827109ce30dc6198373185a30d4335844086bb0f9460c85e3062a0c641888c23184e30941bb835c8bc730dc0448c1903ae02e402d818f056e0f943be8f55029e30ac07d802504e209ac1b983590d42401c5fa810d185e15842b38c330a7a30c427583eb8c3e180a1f2c14f29010d760a78c2b183202240eb80fb0172401c2b38c310ad230cc7ee815700b6410c7e5861103560fac8568c1c856f063c0a793b7289a1a040e3c7150219053e15b814f01c6309a0a7cc1900b6053c2f187771842202460d81d701720224565877f1096410c7e58c35186e071c12f867f0cfa199c15b837301f6009c00c801f004a408c1f2839f06ba45fc1d5853d03321b943708d430d563d8c39c860b27d12b2e0e385e30eee308412f801f019e038406689af89d230ba1f2c3e50e721d0c37284f10ff6033406787809013042408583aa891b0de460c41c7856e30640e3848c8ff30c4c18b8c251846036c13f9028838f0adc1b980251e7a4fbc1348c2518460c6406d8c27078a071a3bbcc1906f20ada0a7c2b718321fe45b8814f16d613442f18027003e20246a489af186e3c6c3bb480981e20fd461784d718651fe60a78b6b010a30740b08c18829f30643fc8165029d1fe626882b706e600943fc80c3186a0a641438c2520ea30823fcc27304d230843fac2871869053e0a780b500ea30dc61a8f23273d053e01384d101f602ec60c875f1fae424c0a747d3984e352461147cd9832007c3e645e3804e178c22a47cd9bfa03dc613907506fa30823cec6f1186d1d8601a80e11706141461684b10fa5178e15b8373183200940658271091b0de461042b7856e13c46198c1909a2077c2748c2f01c203ec05c84ed185a02347ee8157018a00647e78f5e856f306405c80270032114c22a85610cce123461782b716d602149f980f1183a02047e781d104e6097c0ab866f18410ade15b8c25004e114c29c856108aa306407d85e30aea30cc0ef81551eaa059406d8667183202e48198c210756042461b8c1b09ca2dba2f1c2b7184a036c01384530a723d6c61885831aae178c7aa8765186a120ca0842b7891a30bc013845508a6007c15b80f720f226ba246c02708aa199c2298c19017203843ce8c330aea30c43e68b6b0ec2178c6ab847f184a1e4c7aa848d1f7a1d94610806f000a095a3e6c08507ea058c60e4761804e114c3ce8c330aea30c42f18f551aae11fc3b287608f3b038401384550cce114c29c8561183202e407d81df09ae401c044800b1836308408483aa8ec3036ca088c34891b0adc188848c8dcf09fc0dd8005049d178e60c80fb0ac215d46ab8150823b0a1c08e8fde856f306407d8027056e0c44189830f1842309c611845308aa1584333832508b73f1c1bd42b7983202e407d801f019a222ca4380cf01e630bc5b58c1d02be07440a68fdd1eaa00043b28aca838f022c60c80b901f607740e38c25056e3084188845b20ea521c0798b6b183a057c0718fdd091b1ef461b445b838e309415b8c21062230640ee808b00b602e401284d109e213b43be877f186630b461b87f710961ac47f3873b06e61b9c3338270856f30640ee808b00b602e41be82b709a213c43be8c33186e1fdc7f342b798320df410581dd0116016c05c80fb004e0adc3e687f51ff20af41e986dd186d071e60c81dd0116016c05c80fb004e071c60d845b185a1234610837d0bc60adc3fa8ff907a60fac26984dd0e7230746178c330c72066c79245e389a213c44048c330bc630da246c1c71836042c0848c1903ba016c01283ab091a032c26884f104e220246198c3706e6178e3fc8fe6891b071c60d810902160eac3ce445b838e306c0858109004e13b422d8c210756115222dc4ed038e306c60c81dd0116016c05c80fb004e082c1be82b70f9a1fd47fc82bd206e0f4c355831d1aa6409c61987c30bc63d5419242b79fc640240aa90d906f5071e60c81dd07860ac407d818f1fa606642d98d431a5e308415b8c2d1ec61aac92781c6856f03ec60c81dd1fa6066405c808b0b66350c6978c2106fa082c02d8027056e116c2b090071fc212343b042b78cce0adc61b4d4389e213b461985b5185934be04580b91832077402d82b1031e34bc404884b186e3d9c333867d1a8630d461686ef0d621b827b3cc1903ba02e407d802708b615841bb90069a5f134461b84e509be30cc6168d2f1a861c5c7b34fd398320774158808b00b602e40138fd30efa134422a84d1004e26bc229539f890630c283bd0771c72199c859c03529294226a338e0116d5420e9278c2505064f3c5b5428185020a1c612948716d53fbe79c8b6a9e8342cc60e49bf992603dca0946a189c609cc3508b6b08d21d541f1c66b18690eae33e867f0e3502e605c8c36861b30bc64980f701e230746128b6b02be11bca0840b9817230ac1d5939f017a02cc17c8025060230941868c2d07ee3064201826b05422dac61a81650cd6420a186c30d184e02e41d5939f05f200944df82711aba0f8a4dfc3ab060e308c3598301184a0c3461380b9273e02cc17c802506e60d641c0871b1832042c60d868104d6378413982a1183e2dac01981651f6902e661b830d184e0be400f80b9185a13b4066939f004a0c1c180921b184630948a789bf04d2)))) (q (q (ReplayFast.packedGroup 6 0x1b820a5c06b001630cc00f80e3184a4234617814f1856001c6108675001a004c60c80b90332074460e80852111038e0a78c2b000e308433a800b186601ac0068013183202e400f924f0332074460e808508862dac8828c2e80d7004c0038c21029e30ac60c80b900d6038c61b86751c96309c1898317184a308c92787d51ffa30bc3e388111b9a38846168f1f1851038e0658013000e30840058c33029e30ac60c80fb0162038406d8c2f184a1f341878155186e308c3c98675243901ae61b80e300d6306c0058c330b8630b42d98013000e30840a78c2b183202e433a8e4b0926309c35883171845038e0658013001630cc60c80fb0162038406d8c2f184a1f341878155186e308c3c688170295004e0038c21001630cc0a78c2b183215842b38c310026038406d800d185e3094065861f0f9a0c3c3018c37184619d41bd8d730295004e0a78c2b1832159c6188561000e30840058c3300d6306c05c801f0026074460e808516d630dc0718443185e519c1418e0081c7188406180cb0c06066c10040139832001c61083790ac230dc07180071842002c619814f1856306402d80b901f6007c33a81511ff23f747ef8ff72012055c9278257184a004c103908d088e307c61784690f562daa0a8c14f1856001c6108675001630cc0358c1b004e007c045808d11d6308c61684ef0b8612bc06692cf0d664652071c0071842002c619806b1836053c61580270196038c045808d184630b42e184af186e182c3598675232a23aa071c0e3184a001c6108c1900b602e47fc9009186e053c61580b90cea493c12a40e3800e30840a78c2b1832016c05c830f186e308c33a808b1f720dea003c00b1866053c6158c1900b602e400380cb062a0c641888c23184e309461b808b03ba036c3c0881b0296054460e80e30ac2159c30186211861038e0a88c1d010a2dac07186671832016c0038311184a036c05c83151846022c18c8c2703ba3fe47fb814f1efa30aa0a8c0070622309418c8ad481c7001c1888c250632309c071903c829701ac60d814f185616cc2e188931859038e00383151846022c05c8311184a036c60c805b0632309c0ee8781103630dc065800b186601ac60d814f1856038c2b08567186218841868603185a16cc44940e3810a2dac0038311184a036c60c8319184e077418a8c23011630dc06580c3001630cc0358c1b029e30ac05c80fb004a401c69b837302ae355c13681fd0c4251740cd840f185d001e61b800701c6002c619800d029e30ac60c80fb004a080c5b584690296199c224880d10223d543b482b704d20dcc0b28150856f053c6158469183209cc0b280748297080c5b5814f18560094135827328ba378430a400781c6002c619800d00d6306c0a78c2b183202e401285610ace30c4003814b186e080c5b5815f183a18841868c2d011a1d6c350866704d5001e071800716d630dc101c14f1856009461a87d9044a3092003c14f185630642b38c310ac2038c0058c33001a01ac60d80b901f6009415b800703a23074310830d185a0d740628c37001630cc31080e3029e30ac01283e304d65174401820287c7053c61583f7001630cc006866710d630d21aec14f185630dc00f8d950ac50c36277943a856f053c6158469001630cc0358c1b004e02340008c2d00de13bc2e184a70ed2180c25888230c1a140a003c05b1fba1e0480583731022001c138866710fd038e0058c33001a01ac60d814f1856306402d80b9003e30bc22184eb183a03340e880f116d6057c07185610ace30c430f86030b8630b404688570ebe0c3461a40e3801630cc0358c1b029e30ac60c80b901f634dc405808d08c630b461485c31e3d003600f80cf01c203342758c2e8017053c6158c19004a15a40058c2101c60c64006837304d209cc61b82b701b630947d582a1183e30d45b5803302ca21b215bc06b1836173c071800d06e600940058c21063209c415b8c23011630dc33382691832077c0a78c2b0ad2016c05c80fb003e34dc3c086a1102230bc4478c2d02c2417c60e42b79eca1dca006c00b1842038c18c8c1903be053c615856900d6306c0858109017203ec0128bf50f2a204415b9007011602340068c23185a112c1d9866722aa09c435983810e350ade0a7835d1855038e0058c21029e30ac61380e3056e036c612831106bb30dc1f1835c856f309c0a78c2b01f630640718bf50f2a20447f1800b1842077c2b4806b1836042402d80b9004a401ca41800d1846112c18a866704e230dc1c38b9b0e5e1cec46e400b891a0adc612814f185630dc33a83e51832077c2b480b901f60d74005900687cb053c6158c1901f60c3c1898c23184e0df422d8bf4856f30dc06d8c1903be053c6158569017219d492781998ede4f9c225406b986e0adc6108c1903ae053c61580b90cea138c1f28199184a036c21c806b16d60df43fc8c2683330f94065814f18560adc61086751832075c07d830f0626308c613820b20ce0e8c1be8db10ac2159c448806b186630c43df80e11f9630bc876819887cb053c61582b7184219d460c83e506f20d721f2cc19056e30841bc806b829e30ac2718c1903ae02e4044805b0f0220443bf8fbd056e308433a80fb1fba3f7c12b924f0026081c6128447183e01ac7f7435d829e30ac60c80fb003e033c07080cd185e13ac2738c330882) (q (ReplayFast.packedGroup 6 0x2dac237800701c207b460f8fab041e1ccc6998c2902aa00d4408876928dd06562688311000e222c27884ed089a30bc6198c2d03c200b47a8826503290786046805d16d60c444458c2f09021bb4070805928de2e0c3b387690ec630a443788230d461424282864f0c1e12c42168c310aa20eac60c81df1c7228241838c2718460dfc1d783dc82f301745b581e11842052c1888de1183e05e40f68c2b1116053c61741fd9f3e09aa0f6c05d16d600cc27a8c2d09ce1aa461741e1986e01745b5830b03a641e40668c2301723ff47e6875f03c230ac27181a883c301745b5949700ba2dac859807083a70c2c02e8b6b019613440bc81a91856222c27884ed185e30cc61686ed09023c2443881db03c2082c60d8c2718460ecc6c88207183d06a6237822a82f301740088b6a810b01745b580030066307c7d58373275d017661b805d186a0214333866d0cd6308461581a9183e51d40618178835330d4042866b185619b4610866700ba06a4061821904d506a661a805d010a199c3358c2b0cda05e4610419985b60caa0bcc0811a323172042c179185e30d40428c2b00ba3e94614846100ba3e940788c351cfe307c32b8291139e36f44e84179810a30ac61a8225184a03bc376805d1e722de460f82910d49021602e8c3502f2031427484ed185e30b40cc8c25010a3ce45bc8c29099235d46de865708e62b1a042c179186a0664612808500ba09ec68c8c20810b021460e84f1186613a4617861300ba06a431589e6835313b461684e9185e031402e8c351e722de432b84c91aea36f44eb419982f213b4616808d010a30742788c3303aa13a46178613186a1bb407084d1018a017418d83010dfa066445a875916f235d20ccc0c500ba30d4146844482f330d40bc829702f230d4077907504f630820bcc1791842094c61280ef20e905e60428c1d02f230cc0cc8c27136a05e46198199184e1cec0428c1d03aa139490d806101de41e46118ffd20521f0c3e380e1108e1fec61786e527c21ba4358851f185a1834113947c8333139461a8085183a39146128313290d05e661a921b010a30740bc80bb03a6073c6138c1b204620820bcd07b243601840779079290e308c1898c2706ea3ff43e187f70f7e205c077805d000e066444c817907a506667fe87bf1ffe082c0428c1d07960af436e902903da0fd20bccc1b073e06a42d985c3185a137c857889480bb021460e8253184a01740708c2f02f20664445417984a630940428c1d02f2521c0ccc313290905e6615827304a630941518c1f0542308461a805d01c230bc61b866d205a1f1c40884e709d630b4619888f183101761298c25054230849a68c37186a094c6128179290e13441508c2100ba0a8c60f8273010a3074336902d201206646248ff8833330d4610866d011a23ac61684ed0d0905e61298c25054230841398c35010a307417c8313061e30dc6138c230cda074c81484d909ca3c8c6178c3308d605e4618415589aa117486a403d984a1bdc06d84ed186e30b40aa820f042e307c611828d007905562768c2d09e230cc61b80db000e09ac13993e5223a05462408059011a0c042688d4d1c7235d401683f91ea1053e0338c3309ae03846f08c1f0066052c2768c37185a30d424082930dda01c45c1875f0ed230a47eb882307f214243078c3108ae15842b9857918323e7c0ef827106e64542033cd13186211fc033414ba0ea038e0798c1d02ea378460f80e30ef6308c5c98c1881c730d460c80cf01ee30bc2408de1183e0a4c03a875f1fae03cc60e837317263f446118c1b07d237c410b8c2706660d0a033c0670b1605ec0c48932816b30a401a847f04fe1e745c19498816711b423c9090816318f4331407f90ea2daa008c0db184a038461780670172222c615846f016a02cc60c8f29002215a4619908d00c60a6c610867106f226cc12a40119e52306406d8c2501c230bc03380b9111630ac23780b5016202cc03f8c33211a13ac0318c21050219c40089489088d01fe7948c1901b630940708c2f00ce02e44458c2b08de02d4071807f1b5a018c3388c2081c711bc40688111eaa1da486d800328c502e65b580d9183a036c61280e1185e02d406780cb06220c3c61b8c21184619b41438ffd0f8e204405c8c2b08de002c4d983f707e630b461484bf1aae189428d40b996d6306406d8c25062230841438c370cda0c3c6118ffd1f9a1d7c3e18f550626309c0708c2f0162059418481210ac2000c039847b223e30a203fc0cf01c230bc06d8c25186e222c0668c2b09ce002c1fb8c2c80d70c4460c816500d630ac135866707e6118c01a8c370f7a111c408876900e601f614d8c3480d70c441348c1906fe09ac39983730cce018c00380af075630dc61a87d90f7a408c5b5888b0056059414d8c2f005a038424091291f6a1d9c3b48c1b10de208c03f86a30a0a30c432784b100d630a425984ed0b8a129a035c5510859004e70d8d9c801b06a460d400b88de3472003c14f185651c461b800b186601ac0068013029e30ac60c80b901f6006400f80e3184a4234617814b04e6001c60e81d1073a2daca4380ef09de01f46168157011a34da003c14b04e601ac0058c33003e038c612908d185e004c0038c210172053c6158675010a3654079946716d613bc9ad83411b8a09e461686e9101e307c42582e5103a) (ReplayFast.packedGroup 6 0x11fc01e8c2880d3002c60c81d1183a324c0ef8c33019e01745b593a100ea30a4a33847f185600f687b8c30800b003461290831832002c06780c500ba2dac02c88571ff23ec485f875f201200142b0807504a210fc3339068801f306400580cf00ba2dac0458089016e308c60d90e50f89003660c800b019e01745b580f3183a074480040099832002c0798c1d03a203dc61780cf018a01745b5805910ae3ec43af8003006a01d469b8c2908d215848848c2a8003306400580cf00ba2dac61381dd000230940798c1d02be002461087f50d11002660c805d16d6002c0008c2501e630740af800d184e033c7d58c1f0066003c7e2806d00122eda007c05d16d63eac3714001801a01745b58001051609fc0388c1f041e3082000c00b019e01745b580591832309c0ee80011ff240247f188570ebe031401e8c2900de30841be86891fbe1b9c03980b50cce01a40078085064a30ac2b08fe880df003460c8c2703ba01745b580590016033c00088570ebe00f4614806f005a00cc60f808d841e002c06180c100ba2dac00382710cce00ac9a883f9185a30ac7ea8c3480df306461381dd00ba2dac02c800b019e00047f6403d80ba2dac01a806e800300346138c190016030402e8b6b000e022c04680010012308c616803d183e08448438c2900e201bc3af8fd702ca0482039c37d049d01c600580c300ba2dac139827f04d23082037c00b019e01745b580b300da324c039403d984e01745b58c1902ca01745b580091832077400580cf06ee036a006cc19184e077400580cf018201745b5800706e600f4610800d011602340048c23185a085c0378c29210e307c0388c2f192603dc60e8c2502be036a038c0070116308c10b808d185a002c0609087183e022460d800900020dcc60c81dd019e031402e8b6b09e602ec61280f901b6355c038875f1fae0c942b0910918562fd46198621061901c602e8b6b0516002c0678ac500e1036e0a68fc327f902ee60c800b00ba2dac07980e3183a09840af8185051e229a037c00d001200041b98c1903ba002c067805d16d602ec61280f701e630bc60e847502be378c03740bb801a002460c81dd001602ec649903c81770dcc60c805d16d602ec7eb8165029902ee02e8b6b0ebe0a5405940b5801630bc64980f71a29003660c81dd00ba2dac1b9800d1fd6309203fc20f1a6500f61268382801b4994005c151185601fc00584f128c1002e0a88c2b00ba2dac01e8c2100fe30640ee8c2700ca3524611800b0ebe3f34106400b816a00346178151185601745b5800b007a308413f80b310ed02d602e8b6b001600f4610827f001a30bc0a88c2b00ca052c6138d49184602d43338ffd1f9a1d7c0598c2900fe30640ef8c330af615d40668303082102d603f800d185e0544615805d16d6002c01e8c211832077c619857518623cac05a40b3806a11d4a37400d82a230ac274806500ba2dac005803d184209fc06d80b302f23524611800d0cce3cb46148035017620643b1900900da052481340bb82a230ac274800d0cce11541f8811d185a30dc03280b302f2352461186b10176001c8a6848f0b6612c487c8195186607540ed8c1d183606fc0d141958c4631520c9c1d11839003608e8c2d186e054461584e900ca02cc0bc8d4918461ac401e8c21041602ec00582fd00ba2dac13f80071ffa1efc3e38fff102e1fec15e86e1073e1ba428e84b1092216cc0c9800c81670474616808d02a230ac27480bb00ca002c01e8c2105fa01745b5827f01b602cc81481950fa502ce005803d18420bf406d811d185a023402e8b6b00b202ec0a88c2b09d209fc83b86671e5a02cc6148c31006a3ec460c815702be400c60e41958176002c01e8c2105fa01745b5827f01b63f7c1be8c1882f3309c0ee8c18823b054461584370cce00f40a88c2b0016047461380bb18420bf406d87cb0ac2392c60c411d82a230ac27480bb00ca01745b5800b007a308413f80db1a92308c21b8667023a3ff413a8c291f9a00d43af81bb08f230c4a18946082a3054405dc0bb00fd05260a48c1882a300f4610947700ba2dac005827f05fa036c0d48c3480ff002c01e8c2100ba01fa0a7d105186d00f601e8319184e052e1f3800a823b3b4c7fd403d801601745b5803d18560a5408e403d807a30bc031908e823b01745b593db186a002c06d805d16d630dc33586ef28b6517a01ec06300160c6c61a80cd023a00f4a348c2a823b01745b58c350902002c37b829909e6036c18d8007023a30ac27884ed186e1bf46198c2d13a6096c9f28150823b51a400540e185f60662005cc25001630d205cc4bf0a390216234946e80e7464460e401180ca0332005c05d16d6002c33380111842052c03986a7185501ce188805d16d6053c4d74011a81e002e005805d16d60194615846f119e002c0328063227a480c005806500c601745b58c2b08de30844648c18801701745b5829b186e01745b5817900163084342830b03a641e40668c2301720c4c0458ffd184e40247e6875f002201d460c8d5703ba0df4791811c802301745b5847b090630a461890f71e4636dc619400b82f230dc02e8b6b20ea13440ca8c2b289a038461784e709d621246168c3300163eac60f801103d9002e02e8b6b07ee002c4088769011a11bc188826127ca02143aa807301b2055c7a040e180ba))) (q (ReplayFast.packedGroup 6 0x1a262d186cd0cf519fe1e593d88cf725741cc8a708cef04240d3456b8a5217742b54671a5a21ca455446578a522d5c72e462d963a2d0a30ac129026a00aa246c1cf0919184e2c791828c23119ca2c460f8936510a045c08b2831129e01284a68bc71c549b8449389263a0a2e2c643283d15ee32394068af308549fb45638b46505a284c73126c5136e03184da8a0b1ce496e44f58e5a4ab2271c52d228d1366075875089af0d345ed44d186b20e22264c4d9112d12ce10893a6894f0064993449396fe4ac2248c3572481123e3e5911f099501460288f92891b034ca24446b8622365222dc1d72815112e02783fb098610c205cc4e701711126388913a888f1c3c38b81ba888b0eb481c444383de46a2220c1371c9d10e630e841189e61bf2207c5cf0e850ffe30b8fa30b6d0fde2eb8dae87eb17340e184ca87e710949d6865f0e2a19042ae87b923610fc666590dc87cb106477843e38bfe1d0a1e9c26504410ebe2d38f84873b18ec5da42b78b4e14b415b855886fb14443a187490dfe1cbc189837d07b90e0602790c286fb47ec28883b715de390c265804f01ce3fca1bac50f06bb0cdc37d434187b61dc2195c42524690c9639085250ad620dc8cd43158c661a3c33b430f8a5e48bc879430d9c6a147431341b5823606d2185c42d0866013c265430794f60e3c553430386062d8436d8b6486071b5436b8b5e85cb2d8c5b486d316cd0b8e24f81a485b703342ff85cb0b8e00fc3888715232e1d2c68186bc85a31cbc1c442cd8c86191c16b42bd893e50a429e813f00a6012c7a14225844a30e461d42b79e5e189a14dc2cd04410a5e1a4836885270e1c1c4831903f90a4618c8270851b06440f283c51f361e449fc428b869a4a2a143c35517350a067d380b7251e4e2a13fc5fd1ea509ee29a89c084f3163466d4275879640620a5c43b0d7505260a4814a82c7057c0b18b7684db0cd437d42578c661c9438642558a5e127ca14855c84a745849ba400f8c7a004c0588f4304220134175800e84a31cac5e7424f8e4a20c44308702849b226c115c7eb10761c2c1d3408d89de0232113cceb19c632a45c78cc5110a3352112c08f1872348c1718d30843302bc229420d8036009409f420b818607ea103c0532215081617182dd1be9080e027910a820f041c8cf41f78bea18b4274858683db04dc2ad87190a6214cc95d837083c30d3469692c283a70eac95b41bf828e426a0d1c103034506ee0578456835314f429d8f1883331cc4130838907064a1c38c87170b06161498d84f1089e0334991831300f202dc152419584c21ccc1c4871725c1064e9788aa882f31754674417795d61b4451241558c3245e42db41518baa376c2dc414f963a2d4a0a4c28512f9000e001913302922d6a0a6ca87071e294a0a5c97d050609dc5e241498c9e44cc96641218052446c16a411d893e1ae2071c1811fe103860128019048d036e02380828183109c2ae40bb869a04cc1b840b5869a02d45cd40b780a2011c0c440b5876a0f82059c34d256d02361fd84ae810b009c00e813c80ff01fc4c8811114b501fe089811512ed01f627780cc80eb17445974073966a2c6c5a040718aba16b2037c7110e320e1a035c43f0cf501a65ba83ff0d69019e5e7894701990176031807e807b50340bb40358a5a508a019c5af0ab5004e24f86ba801f029406180eb0a420b42006c02b1e1a4b02005c4c7099a002607580a4800f444c0b4817b16f5001606480312675000e56d868d15c5000660c800f16e2003c1b9800d1842002460c805d16d6001460e815f0002002c06780c3000e000c7d58c1f0066524c0368c230ebe085c7eb80131a7e4c52007c00f0007000c612400f8002003ca498c22801f003c613800d1842002460c805d16d6001460e815f0016033c00382170026306c7da802d0066307c14e82e51ba9003e40f8000801b4d34000400980ba01f45b540058002002c07994731849000ea3980018002002ca3f89bf185d000600580c100ba2dac0038001000a3084001827300120dfc1c08295051e309460f820f00fe01ac614400984e601745b58fad0dc5000e60c805d16d6059460c80030326000c03487670fb61d7c4038c1903ae306c00080051842003c0048c250016001c649803506fe0e0401e8c2b00ce307c037800d184501be00580cf0f3a0382033c00b1926030c060805d16d6001c107807f18520554333826b28ba30da01ec00b192630640ef8c3303ae306c02e8b6b00ce07dc1d540358016324c00180690ece21bc3ed875f0f9230640eb8c1b00020014610800f0012309406780c300ba2dac6818c23006a307c88b8667186a1bdc24086a30d9e0caa01ac2092155000e00080051842003c0048c251832002c067805d16d601647d8802d000600d40198fdd1852307c1b9808c801f001c04580891846306c006c2170025001660c9083000a307c103800d0ebe3f341bc824e801b001460f805d16d600cc8418c190016033c0b2806c800b01745b58c1902ca0034612908300023064005805d16d6003c00281d1183a324c034875f0ed23f34411803d029e30aa01ec00b1832074460e8c9303be30cc0eb8c1b21060314060805d16d6001c0fb803d00de30a43ce876080df01541fc802b040a084c128857d0cce3fa201ec00b1832074460e8c9303be30cc02e8b6b08ea) (q (ReplayFast.packedGroup 6 0xe36069809686130f149fc425383ba0c220e9ccc7279234820dfd1a514f502664b286c712b9008e04c87350a6a14842c283b7077e06fc276838d077650f42f786a90bf6008c0e98bbf26aa0d7435141d3876e0eec1df81bf013213b42f787350a6a14842c2838d2136074c38b8401287a1aa42fd84a904a60d7436ac6a116b61b0482341d3886e14d40e9438d8bf617bca1e87350a6a170c66881a11eae02bc00c93330c76190c1c6910b263640e437d851f098e2bda2bac97b0732240a290c4ed0aea1b5429084ed0bf60edc1df8099287a1cd429a873d261e1c343448cd10ea2426a290c6d50e5213b42fd85ef037e14d41dd85210dba0eec3afc9eb0eb70e5c5384755a14a40349f884ce8dab1ca427683bf0b1617bc2e781bf00460eec5798aed131e2b9c52c8acd08321b5486e4751876e4c3c1df860f093e4a3c2bb80a3046e0bda290c3bf076e183c24f9441003210cc2908f4305e603ac37d851e8e7b098489f4729876e0efc04c943d0e6a14d498787290e2e33441ab835921361cf484386608e7b1c5c32f47299a4e1c32370c7170e1913b604c8735077e0edc64684ed19a20e1a36ec6c122f50e361d5838c8d472bcc3638afa8d431b1c2ecc6bf16b113b604c83bf076e3234a1e873507c20c646688388813350f41dd83b7095a02641e2819281330eec92a84ed071e0edc1dd83bf004606fc04c84ad0b1614d42d28a8b1552261495991bf238e046c353818f0b922efc2e78aa521ba1b044278a9f1e224d140e544ed877629141dd8a7d05b20edc1dd83bf013212b41e2834b0b1613b42d28a69117e230c4bd81eb07e2173c2ec8c8d031e4ddc3f787f10fd6215445187ff0c3a46741f7839309910fc61f8914a89db0eec1ca8922895b4bdc5264115895a261c08a88f8895b046c088892a81330eec1db84ad0e7612b41c7802307761a8404c8a550bde13b204cc3bb076e0efc04c92b28d431b741dd8a7d095a008c1dd91d70c1a06fc29a83bf07761b8493685c90b9e452c450885521ba25ea256c3bb148a0edc1dd83bf00461a848eb831f0c1e0e5c4e18239268a115484c86608133183c04c85ef09591a860df80230a6a0efc1dd83b70d421a8c394873d0ea22a7c3608755153229044b58a7f093e27045df92eb0806173c0c7875b26ed1d561db83bb077e06fc394873d00461a843518a9f0d820c7c3aa88bb06b91d5629a8755130625fc24f89c1177e0f2c20185cf031e19fc3adc7f11146072a3aad1c71506046c29a86a7031e2efc55247518bde47d239ec3bb0e7a1d44360838f14e11d461dd838f14f11cf639486a3076e0eec29a8bbf0dc21cee1c78a4c8dc30efc1db818f0c1e14d41e890170fe2228c7c685cf0dc11ca61dd86dd25711b8625685c68dbb14d42fe872d0b051a8e1dd802323ad1a8618386c70d7e1a843518a89071e295a351c6a3093e2a7453646a38a6a171c2e680990b9e063c36e8a43151e260454086a3152d1b768a5889b0fd6405c1c78a4a8d4350f49508a728d1b0eac1c445778f7645541c141bf8aee0c7c1df83b70c1e14d41dd86a124aa46fc2d18e4f0d1a08b42ac81bf0042130c34482f7042e0afc98582a48d430efc1db860f07761a843468fc1076e0eec1df860f063e1a8439a85350dba018c12e82611e9e17f43868689019a4a3c03b922f055d1b76307868d0e6a14d41c4871706b21b84a20930f22920304917804505551a8639a853506ae3e7c1c44577876e0efc1dd80230aee327c2d186a11c9d15de1dd83b70aee108c36e93970d191b7639485778a6a0efc1dd8c570aba168c39d870f0aee1b7239dc5350aba315c2d1873d0c763d3c2fe873a8e7b0efc1dd915f28111cee1db87170c764cac386c3890e1a0e1a344c32d06660332011c535077e0eec1db84b10d12008c9cb93ad0d1a1cec2ae90cb0cbe06fc8e5927f21811a362d18e4f0d1a1854018907e8e771a24011872988564eb41db83bb287a1ca492a44438886266c0f289528e531cd429a930f26ea4a3c67f863b07121c361f0825d05251c0e5a781eb13551b768af8ed10279160647d81ef131512b629a8580805b1dec9a14023804600b42c583bb09da17bc936402d80461a24361858b09da17bc3ee83bb0bde18f4a1292fa80471b240118b1500461b241db8ac100461b7434486c90d9a1b0c2588535077e0eec1db82d915c639c447789ab082a18f408d93cb0dc21c2c4128307072e2da41118f110fd24c147ab8357213a0f2c058944126a22d8487d8d99005a4cba011c6890d860eec0118b130c7a509497940238dba1a2436183b700462afc31e94250e05008e01186dd0d121b0c1df84ad13522b8408d84150e16088c33244ada1961a22011c689096214d41df83bb076e3dac93c80232882421c1fd878b09591c2e2a78e53052d1c0e1cb89c88dcf0eec97946e59ca60da2371c4f71b5d1b8629a913919a246da36ec6890d860eec53c84b126a91ace0d093848d131b341dd8a710d9a1acc34485a523591a26359858b0d121b341dd8a71077e1b344d18b0d168e2b6c0f5841509ee187436acf8927951af661e8aa08d671b343648b5b09da17ec2f785fd07760d74354c03120f91a9e8ab86a58f2219fa351c67f02361cf43f744ed8a6a171c2c38583080213b47ad468989620efc1dd83b70d12300c350c329037d1a369c285ef234d) (ReplayFast.packedGroup 6 0x169403f8d2b0c5238d40c781570c1a008c2b083b70226161c7a3808b09d202247758d5b1a92076c22d8e650f261e547de884d21ae0dcc7a283e1063238f400a90ff1dde0dec36d85ec81f73d141ef408b9a56055c0118561077645042c384e91a92073c0eb8d6103b616d426e8101108a211c7e5808b173e05f465480fb032e4adc62083190ed5075e2b081571a56161c2748d49039e0bec16c81d708b61e343ca8f550f6e213408081d916de022c06a8c11192a05f4021808105ea342c1398fbf02c5076626f8efc839f39ac69a811f83b6047a0b1ce191a52047e2da84dd2192116a08ace651c26356c1048bbd08b5044e01785a500fe34ac71a81570c1a008c2b083e71d66076c6a085871e8e116c04487951d522134080c5b509ba179a07dcd610b6a4aba06bc22d046e00aa044cfe51e1e3d8a02cc0890b6a13749538b6f00b22e7a03fc6230bea17dc03f802f0b4a035a06fcf6b1755035e1df83bb030e062c030804501e205140138105019a03641db83df0776035c8df40d98e6a3eec67f40d7865a250203fc02f077e0eec1db85a50f620adc3118e67028e04a47a2852d02ae15840c58fa504e601fc68b8d7703a2037c2be8f2d0cce035c6bf825306f2363c06c866e81bf158c1ef80bf87d2363a03fc5a50f62399c15b8f450c46062c7d284d9025214b40ab807f18b2310405f856307be0fa463c40bf84e615842be8f2d0cce035c631825320da036463c407f8b4a1ec47d282731cce018415b862302523d1429681570c1a158405f857d1e5a199c06b80df033201fa06fc45b0f263f8c7de87af091a36cc720906d1b8e036617c83e081af3e7c1d5826106bd02fe2d282b70c463d140ab860d0ac2158c1ef807f08b63f8c3d7848d1b8e02f697892b880ff0f7c6a083e91a3d01b60688e3e805f008c2b083bf07760edc16c876100da1ce403f84e31cce1ec409e90b1010a009407d8103017a345c05f8f1f1e42136406c8d9b175231346bb802f11121e343b684bb071902fe02d87b109c6189c3178da10bea082c762876b07c2365406780ed189a363c6c38ba905fe077401781e91b361e7c25880d71b5102f61df82d90776008c3b0876300fe399c85880bf041601b439c84e3027a036431385f50ed60edc1f08113004a021476280ed1b2a022408287b10c1a1be405e81010e9a1e7c258803501be1154001941b1d6a3bd47448c9718263bfc17f802f01ad037e1db9451059a3b4a05ec0cf0ac212240898089017a32446208b77192e31bc63c8c8900b6120479a40bd81be02f41d28115096a21f43ba88230a06141c24086d91dfd045675682ff1d0904067408c051dde3ba4776829900b2132206fc1130202134c06f411383b2075c6a040df9abe302c77b81d709be037a080c08901be302c5cf8bd9182612d402d86f70eb1037e0448059005e3fe40f48fe31abe3ab41e68fe081b33c943b440bf9cce138c09e80fb0f621584314862f1e3e3c8426c80bf0afa3cb4977863b215212c428582f901b2347c6ee8bb918b2016c0eb877d1d21036604481af039e31046458c9916ee058c26f80d91a6d02fe303944a80ff0edc01183bf034a0eec0a0806d0e721d8c3b08561017e0f7c98d83e10f760c4c1b981fb05f218bc65d811f0d72037c0898227032206b403f894b1b7237ac3588ddc81bf331465b8ca919c6343c6808089039e040406f84df200d02fe1db8023077e1cf40d285f50776050403687390ec61d8416c80bf0c5e07ec06780ed01ce03cc6b7828d0796044e0898115123d0a3665b8ca919c6341c5c7800103b2016c17f802f03d2340414680d71a1d0a3625884bd0f3e33ca0f4c4b50ee502fe1db8023077e06941dd81410ac23c9465d811f05da0bd417980eb03d2033417c86b9051a331465b8ceb1952343c6668d0119ba016c10480be851b089c0d68dc71bba36e46f583a30d62044c49642279aee345c6cd8d871b52056487341e98282018403188a5044d044e0888113148d01b63b083bf0e520a343b18761004615841df83bb076e17dc0d285bb0c5e1ddc3b781e5129e064403687b102821aa465b406d83d23c8426c8ba9197631340178053027a03ec68b88891eaa1d941cb806c8edf1ddc3b085bb076e008c1df81a50bee0a343b1876f1aed1dde1db85f70eee0a323bec4df1bd516ee01183b70bee0efc14687630ec207ec07985bb0eef0e64498477389a63f6a2ddc5f704160f840d285bb1b1e1dbe0c8929e8b774a7c0c883c987ce361a146c7630ec2008c2b083bf07760edc39e85cf0bee17d40d28a67124a293c46388c503ca43140c88a611aee138c733820b0c4607ec09e810f1b2a0f846d080cf01f60a347cd8d171b0e363c3d082ff079220e480384d30b751cf63b0873c8ed314b479785588ecf078c9ce4761877e0eec2ba87610776168401183bf076e1d9c1cc870d127625344978e5b0692064441287e926ed1d862d0802307760edc3b187670ed2046c3b7872d0bee1d1c1e18399129a1d84497476f92ce2b0c9a58b428ed30e6449d476794be2934532934b12451d8e1df83bb0ae91d8672d83490322422c4124751869206441d385b923460f0c2e78df88e7b0efc394ce3503f618a2386c70d2866044c0888a5e8e1b24ec481811b12451aa608889048d4729341cc892e8bdf4b1c5344521a6fe4dda276c7bb05ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fa05ec58b0c52078c05e810f1cce02fe52289850236471a05eca45255e26140c886a51f35022e420883f0fe22284290406f8fde1fc441f88a30e0a16e2021c3b700de4b54987804306ea1be4021406f8e6a01bc089944a80df0efc00a858b008601bc05e872903f618e4907406f804600542c580431c3a0eec1df80bd017e022c1db806f0b1618bc28b82f1003a3f3c0a0858b000e240c0c8894c817b010c00a858b077e0eec1db80bd01b2143c97c8639023d036602180150b16189c31785f503f2480205ec0430e6a00542c583bf076e03640b380bd0bee18e408a838282cf010c39a80150b160efc2c385850bee18e40b340d9876e0eec1df80150b16047a05fc0150b160edc05f85870bee01be39a858500de03641f04167876e01bc08ac3e106261bfa05fc043017e1be2089c0150b1601fc79587b0817f0edc01183bf002a162c39a8043017a069403f83bb05b2188c28885171e5a02fc3d882f1003a058c054811f1f9e044c65a8cb116fa000423c84b902ce15fa089c3bf07761c3205ec6270b0614dc178407f89d23e82021c0150b16065c02187b1056e158c1fc85f508aa065c0218563002a162c3d883f91cce04a439a907f09c614b4248802a80873d1403f810f032e022c00a858b00460efc1dd83b7017a010c1e581db0b9e061c0f1811307de1ffc3fe87eb1e221d04383871f26ee07644bd89a7072e06644b6411387760efc03f811303ba352c08d92f28227076c00a858b032e01fc08783b707760efc011808b017a010c0c381890c7204542fa81a500f207a44bd89ab13260d9c2a28113019a066494786c70e2e036421b86b506060fe44d182391c1107a60ec89570dd61bd46d141dd92da0c9c4d541d9832207620edc3b7002a162c8fe80d107c24f020eccb0302362992021c043077e26b2021c3b7032e00542c580bd00fe043c1dd8023077e0694045873503b206440c381150312044c38c8717228216142fa81db019a010c200844f0d6a0b946d541d9960a046c533407f876e065c00a858b077e0eec03f811f823e0d64089407f876e065c00a858b03b217dc2fa81f900fe06240ed81130e6a1c642c2871703120efc1db80bd004606940ab80cd0086007420086b5010215dc139825d1972337c65590b919ad076e0cb81f9076e00542c585f7017a17d4066811301b21c5c02183f9089e197c00141d9876e00542c591410225075e5328f9b12f5073e35f8a78832f00542c583bf0776065c39485f72345065e1dd83bf0046005404581970e1a022c1dd83bf004600540cb858b039e173c39441cf839e0e6449d8903129a064429388ab0cfd065e39a858b0a5a399c08785830b9e065c0e7839912ca1b2404c8035126d073e491857503ca29940e3c3cb03223e6c3d08f110fd214820cbcf452345058e013801d0289054e38b81c681b31cd406c40a7877e403a045c0150b160efc1dd83b70d46022c0538017003e01849e640a7802a162c1db83bb0d4604541df808b0e6a044c38c871706b245042c285f70bea033408f863900fe0624021801d08020fe404086b5098e0cb42bb80a705ee08e41ae8af6823f061c0c58045028904560fc862f01e2062a089cb9b256e0c647a283e081171cd429684e31cce3d143d8907f0252022c89086e081174c147ae813d01164a3a080d3332131022e1fc856280730644293802f91564fe200ac3b7005e169400a82b9007202f404540fb82361f0205fcf33268e161205ec73500c60194063858507c21c64868408b805e169400a86270c5e0ae42fa81f90072022c03f8735031202f405f80d98b0a03460378319089102fe1b983b700460efc0d281570086007420083f9089e101435a84c7010215dc053827304ba0cb417b82390dfe000c7238da71ac61f5c7364043876e022405b80432666099c1c1903909d902f60fc80cc81171cd40fc85a509c61ec483f856307f20334044d28f01b101fe1db930f077e0eec03f903907c21eec18c92b706b22eec87082f680ff0efc1dd93a507064c1426d8bbb21c211ac17b405982362ac201cc023077e0eec1db92af007212b40c891de807300bc2d283b701f6008c1df81a51b1e00e417783c8807300bc2d283b701f6008c1df81a51b1e00e46c182e7079100e601785a5076e008c1df81a501f6363c01c8c4d05e60f2201cc02f0b4a0edc07d8023077e06946c78305056235ec1dd91bf04e60b64047803905ee0cd40448306802b0edc01183bf005e06941dd801500fe0162044c6c70d7e08a203fc5a5011218e403f90d70f9e02f46c740898b4a32bc6bb9039017d01fe31c8d2b0b0e4f04274914e80b300541db8023077e00bc0d285a502ae18342b08d8700b20dcc68b83e707da363c6bb81f90c7234ac6d2858722823d1c0ef92b70112054c18c8d9b0f2a0f8426e884d28f1016601785a5002a0edc01183bf034a361c1f383ed1b1e35dc31c90d6802b044c00a802f0b4a01fc6958e3502ae1834011856105b2161c7a384e90112022c17382f305de047c17c832d065e034402c8fa5099a0c32068c1151d5101660c7852b039e058c104810108b635846208b9f01a20162080c78d0f2a3ffc42682b502023aca08fc5a50b0e13a469580cc8227005401785a500fe34ac71a81570c1a008c2b083b70b0e3d1c044808b1e8a40e2045ce871d02047c69c4015805e) (ReplayFast.packedGroup 6 0xefc00a86c713461afc4d480238c7a509200ac015004602f402083b700862adc59b8191073247744aa87351bbe2c1c937811b036a1fb43f788290f4e20fc2a681b90ef2103425c808f0912133457641b583224f6433f83c307d22d4c3a38f9b0b9e4a143d041178f4e20b47cd8e5b03c6162c0c34043804602f408b92210046045c5698023076e045c55a80bd0086046c2cc81d9036e045c0da41d9844608e43858419167506de02185990046045c0f580bd036e2cfc27e86c70c3a2cec42880b1104e10349e541b78086166408b80bd03d6008c19a878b167610649e5882710a210e20dac023167a1afc1368b3e822f06d405e804303d60edc0c88117104e21441c78a830e6a2aac2cc8619180e08a42e78ac307b60b8208bc3b7036a064402180bd0236045a0dac3b7004602f40f58043023606d43d288290f4220e43f4838f036e0f0c0ec819303ba396c93d858b0b9e4f020eecab50d4e2d0a0ecc3b7004602f40f58043023606d43d487a510521e8441c87e9036e0f0c42c872d0e8e173c93d90dd0b322b4a0dbd3d9156a045e97f8e5a808707ac00a83bf004602f4020856107760edc16c81e900862c0c5588b1103220e6449d91c706e606940ec93d90fde1fc43f587a710aa228c3ff9453036e0fbc087811701aa2b3c1298b1703ba34440c394390b161e348e290c684a71c7c2ea874083bb1cd4100807b0312162c20790dc83b30edc39a83c3263a1d1458b404383d2008c05e80410776094c0ec83990086064495740438a5a010c08786a7071e2aa4494872d0b4615640ee858483b3094c0f58015077e008c05e8041076e1cd46ef81ff034a0e644a68961126606440ec852d021e15742068bd1017a15841b38d6705de08e46b6923107ce18cc347865b10ba4f620ecc19128a61a9c3d089670fd207649ec4253817a01041dd83b7071e1a8c6ef8a82845307ac86e8c070b9e1d1c56141e980820eec3738fc11bbe46fa0edc63303af106473c411183ce166c86240bd8776008c00a83bf076e29344bd8a6903d629940c88111017a075c53d41d987861d120ebca6514d2075c11587ff10a20fbc30d831b0821075e1e183cb024629f205ec97b14d207ac05e885103b2186a05eca4d12f629940c88a6903d61e8c41d81d724f6043c52f80bd00b1076627e8a5282230eec00a85cf0046299453485d50de629f2082ca7b00b31b1c5384041802a008c1dd8731008229a453280590b9e17543a18a7c80b30eec1db8041149a07a40118a650322005453483bf00b20414491822b10a2497486e410594ca064453481eb020a297c9368152820b23047278209021e29140eb879106110166526873107860f2c3a28a7c80830edc02c92f7076e016446680410776082435140598082008c02c88df07324704104894c80b307a400a8059008204141a483bb0322514c35387a10fd20e9c1e181111d064ae2088c52d002a0efc1dd84910222059c0cb411187763a0c8d1410591c60e3c54d8209258d010602c8015004607a41dd811100822cdc583926f23ba23840c8934504c22d1c1c183c303b62b5a020c111076e0eec011801503d20efc02c8229072e07643988041238227949a2826107122cec08290e10d8e511459f404186920644a2987a50f421f8441488390fd20a5c1d38789078601048e38e0525e501062938e5b24f61de42a685990ba61abc25b865900821072114c6a3073225344aa893b0322514c29386a70f4220e43f4875083b3016400a83bf004607a4333856107760edc0ab83970222076459b8b0724de47744708191034a4d141308c9d195a2d1c56b825303b710649ec8b8b0a990766088839700b2008c0ec91c1160627949a28b3b15a610642cc86c70e16076c59f41d983d207ac0888349072e016416c819128a60ad43d287a10a4e1f8441488390fd20a5c2a685bd074e1e2402086590d5e0f1c1144111872e0edc16c89c9268a2aec363826d1e95016600a83bf004607a41dd83b7021e046c088828d03d60a6402c81d906920ad61dd804325e64d141308383161a0f0c1d387eb0ffe1b1c1f7926316290a660f48015021e046c088828d03d60efc011866707760edc16c8e4f03fe2534497819124aa0e5c1b38fc1034a359c9a2826105d225746b48d6b0d8221ea146cb071c9e25520f4c3bb077e07a44bd83970e6222cc4b6934504c2268c36389ab288a08dc9e8422785da0bd43318c4b0d7508262968491032d07a61dd83bf12f60efc8e141dd8e5a0fe4956845483b7088ca2241978a5a393c2d185630c2a0fe42ac4167802e007c0308f3f030a062c2d1814482a749ec8bc90dc823f03b473f4119a51e00ac3258f5c81b31b3464f40bd9c9e07fc454852d0aba4e0421580bd0a82010a05ed28f1eba1ed4037c1a502a5010e92a8e4f238d005601183bf07760edc16c8015008601bc05e80d9021e399c1e2858b1e8a0f7c0d2838f14fa29944bd88bf14be1c8c08c81910072151480b85cf0bc2177c6c587f10fd6189c3148f1f09b2228c3ff81e31b1a311439f83ef097603541808fda82272c5c08d89ac81b301bc05e80150b163d1401183bf07760e3c53e8a6512f6064480b87ef0fe21e9c45181d70ece452a05ec06f076e0eec39d4059949a01644c4406f8776010c1db83bf004600545418f4525720f2c05e85cf148a261454a819100de)) (q (ReplayFast.packedGroup 6 0x323a0b3c06300c2228c40083ef06360ab2018c8f103c60e641e1806500c601845fe8e3700621d0476e889b113a228c31187df106a200476a8ba507de03746cf8368806301946a880631c6e01845fe88f10b9e17942ee905311be39ec22291248043018c7bd838307864f1c22488d10042162c1a2930f24120d541c4871d0e6a00c44608399115a23c447488d70b4e10fc46981670a96209478888310e8236642b585cf0db6237c476878f0b920d0e1a186b68a9714942c58548868b2304031872f07120d149e3858b00c20e5c1cc88b7115a032430385a711ae234c292816727660aac474822306d21f8c3f2882d04ae152c8c788e682cf0184087811b030a07d445940c9a0d60e6445693c7018e00840648167077e0b3c45c86b70d8a23b230dc06500c618469ea8d3c86f3018c0308bc906f22e52303c063089201949438bdd0bee4c3a17ac06305ea38b22f6c5251cf1179e0c8925e8bc317842f38b550d3a2b722f3c6970d222b6a2f0c9d513d61a3c4f645db8bb6303c46d8ed88bbf0ad475c45dba176184460045d3884a433a2ddc19f078116d6076818316f2157a2cdc641041e19822c3c3d70e89161658e93068aff1bb437b8e8a8afb1b1c58a45778bba3972290c52115c650544f84521a25644b434d89d4853f427421942698d7e2b82124c061008e083c14f808104d2030c0629475049219f429083f9251e12e4229454188c25152290c0470a4114ae7668edf08ba3bd2290c65f20ad141e9e5811b0dc9140e8028a5289db3b7477984671df509261078047053e09a404080c3049251d2274ce8507da379226fc71b09bb16fc277934689b712340d144d383224a92264cdc118e206bc6c444bd8e6a161484c871909710c9e18e8327147512ee786855c8973475470344b795260e4c4f144b5834a0432256c34d070d123638d846b8a7a14ec015445b953e0e4c4f54439954e0f1456040ff92da0e4c4c24037806e03fa203c4071a5910763a2860a8493083c850824888232a9c1c989f0849342541dd8248864727c419189b8880337b46eb86751b690f9e2aa8f48879343845d5866281f301ec0fc80f8878f145c37f43b1818617cc1d2c2e10e910e8e4b2839914f50e36596843f16c10dee21f8bac858b192c16286b686eb1dec35b435f82ca05745c2435d994205bc5ca430d9e2e3edc1c243098a7a0432182c3b119a10c0658f8b4885ff1924325861485f72bbc3d6410182023d1a0eac1d503be3482134c081018609a217ac3791a890bbe030804528590b9e09281cc85cb28c43638a3a859b3bdc3778e84857300dc06a82dd01ff03fc0d885da856f2b5c2ca8932856b0c0c17242998a221c0426580e904510a5e4a28ad10b3e2c8a114c4cb222a131a0e2c1b915e61b4451841b98d9e1b3450b41b7a56a02f651886c516b1003e1dd83bf12f606e41df8015132a003c39289a713560eec4bd86c7036d010ea108602801f0efc00a89950086264c4d5898d0b1e08a44c7800f133a1b1c27e89a3017a07142068f6f0d7e209c4d488510c2e17445f58996838b0efc4d586c70532268a020c58f1ede0714242400f877e0edc4c48297077e010c4c9800f132e00544ca89ab131a163c29283bb12f60edc4c4834900820ad48868e79104a1afc31887e9174226a215ac3bf131a010c4c983bb12f610640dbc1b7134501061df80431326003c4cb89ab131a00544ca89a70d8e268c020840d0533197c05ec63d0d7e26a2020c43f0d26163c8868ef1283a20bc2e784f30dea48a2007c3bf135601041df8229131e010c1dd897b1166003c3188299135202f48dd4299844e127c00984cb0582142a007c3bf002a26540218993131a163c114898f0a4a0eec4bd83b713120d243ab8881104a219c14c89a918d2003a14cc9ab22ea06dc4d34229877e0a641df83bb12f606e613691ba80870efc1dd897b23760efc021898f037208a4366942513450a6636489aa845318f41144255858a192c9d141e98e5e17cc3a341b9877e26a402191ec817b18d431b89a3268a269a021c0bd07760efc2ba85a712f60e5c4b6838f130a22cc0f489ab037226a402185590abe14c4299861501ae0b1496f41b9877e06e491341e9866a406a0dcc0bd077e0eec4bd83970aea25b42d38239036b508c38a8bb4817b0efc45983bb03d202f4a1f81b504722ed4866863f0c2a15d20dac3bf0776476a05ec3bf077625ec8dd83bf13460eec4bd83b713120d2400a8995017a06d44cb852904ae1b1c4d381b9135506d61df8015132a0edc4c4899d017a228c13a89ad13460efc0f483b70c1e14bc45983bb12f60e3c2ba89850e5e06d421386c1251e26a41c4849f1382097416d9429013e01ec0c28639099502f61df89a303d226741dd897b076e26241a48015132a1fc412a89ab0372269c4c68633051a265c297829927b2063c5df80bc8533262414bc3c3078a0f2c4c2877113590a362c985290ba2413212ac3bf008107a61df898f03d208a636689a283d30efc4c781e90c7a1b0c4d441e9877e0eec4bd9425237507761ac810c83b31b1c4d541b9877e0eec4bd91bb077e26741db8989002a265419a84930e0226344d684f30b261c841e583f6836f4d148dd41b584aa02f636089a8811f192c1104043884a010636389a2802b010413680bd077e00548dd4041817a0efc00a89ab2376) (q (ReplayFast.packedGroup 6 0x4bbc09f48a38a72216244cc6e70ab1225e2998890875f0ebc92141258e4600ac09287ae912b18f43c590cb10e248e43b586b4912718ec1308509260a4274448d239047e00aa43ec63b0e664eb443e488f8dce21d2445c17f0c4d22260c68fa50c5d221631f86410f692206387887f8e2e1c5414947d9a75a1f6243ec68304ca197c3ecc63b08561f6243bd09d0c76197c02a939290eb185496b405180a24e5c37393ad10e9014600c842b00a2212243ac63b0ec901469d6865f0e2a1c3c02848718c7a4c123c1c03d127e32546088d610f063692437c38310db37c435b486ba49209aa430c6c322f52176977818890b31cd472c485787f2197a425d27f15dd207638b881c90931994330842b0ec52076387881c908f00ac3b188418842197a411c6eb0c7e0a2a382c66508421c12410c189030e01ec100481f8312047c0c3481d87120e1c2cd93369037201c2674819a75a10942e9865f0c82185240bc5a30069040631f810090230974407c8070df120362cd92b69017097414e88098dfa201e28a850d0199200e062820090031df41e3401f8772007a3ffc77d1f020332275c4eb0df10aa63be82a88ffb4a44114461987d218623fdc029003a091a180c30116651fe689284ef0fc11fde38b94030d6d1fd632586b68fcf087c35c47e5830a2de42ae47e397f24fec89247e18a5e50a23eec6e70e351f6e297871a8fb31b9c3b247d587b603323e3c0e10a7d0f561ea80cc8ddf007437746f78f8e1bda3dac13b0f691f4e3e7855b0ab2107c30a47cf8a621b9c30a84270abd1f3632387150c8a18542ad4203898e080c26547c98616390a3e0c4e30f811f1e7ba855a8f8738d406647c188621ec2028c0510ab91efe13087331eca1a0c342864522011dfe098877e8f7b42541c447b78206069a3dac12d00551ebe0cd83088f5711ac0f047a78ef24eca3d2c7330c864ec23d1c3cb0eef175c6694107820e48ca1f7c5370eed09361e881c90baa0644126414d87de05320f6c5a703d91e862d087b08dc3129435a46d9826e3a9a303c6d9140e2b621d4c2b3091614a40c883a90b79010e56d86e115b6181c55587a115ae0fbc52983490d9e1b043668a0f15c22b341df8297131a00545698ad1008614a481d8add107a18cc8b947a18c0e2b6c3cec6cd0f322b32021c0431ec919f62fc867c8f3716bc60147958ede0dc21f7cadb07761b920e6c7450e860fbc0e647938a5a1dda3c8c13717951a9e2fe86a68f1b030c1004785818a07ea300c60101991e061ed8e828eff1ee4006474b86521eb22e0cfb70e95131615589bd054d12ee15582a7009226f200fd395075e04c42d381f50abe18bc314804f098a170400f40ab81d202aa002c005097512f600284bc89b7001426d448d800a1232235c00508d512e600284b885ff001417f4197800a065a104c00504110466002811880a3001402840d7800a035a344c0050d1118560028614811300140444281800a0a021f9c00507e51df600291f2829700140a541ed800a07b20d4c005035101f6002807c820f00140834779800a44823bbc0052589066600281988eeb00149e841e1800a0782033c00500cd1dce0028fe48edf0014699476b800a421a006c00500191da60028cfe8ecf00146f94765800a4c8a3b1c0050f691d86002917e8eb30014a024757800a417a3a8c005230d07ce00281f28e9b00149a844d7800a135a39fc00526e90a2e002828a8e7b0014980473b800a4c4a285c0050a151c8e002928e8e0f001495d4705800a1f9a37bc005212d1bd600291228de7001483c46ef800a35f219bc005066d1bb6002876a8dd7001478c40cd800a0332015c00500551b9e0028f0c8dc31b3c37046e58d9e283a163c2c70f1e073438787428dc30edc50746db86aa0f5c5cd46d98d9e1b1c50642db8be6270214bc005093e047414b86b105820cdc7c082da8d63127c08e8beb043e1c3c30e46af8e5e0ada14bc0050196031414b46a98e921d0c388870f0e5e172468186b68d4f1cb47a746a58f360ada34ec5f3056e0d143a487110e5e1adc68193dc8d3700fc2e54691869a086233ec0050a224662337c2110d6d18d6389871706a21d147b986b685af0b5c30ec3170e89039e28891f50c5e125407390c3045200747a641bd8c8606f230dcb8b27f1181e56d85b78d8e2b8a2b2c005179e1e148cc43ef862e087c1f793fe839b1ae40e686b689bb1bec26e86f88a97001437c86fb26621ad46fe870f0e891376002872f0ee237f43a14445a21a3de42db443b804a4a6220dcd5d1e66100a1f7c71109ba1d0a1e6c42b1f6615721d9c11d07662efa1bcc49f002650042e54369959e106c56d43458e1e0ada18dc71b05eb001421d42b78be61d0a14bc4a305b50736324917682cf0adc14b413d8be618a2064c41f0ab1031e1d981a480cb0d840a64063827a156a030c63722e900c62e790ee804322bc0d98906803f02a40e64017879a09e2002c017000a031c46588d1076a0f7446683c50c360de423782f4802f4efc002c8c10042018c7bd8383078611240308399115a06240c5810f03c6001483580c9119a02540fa93dd1166237c7cd8191288e1e82002c06100420e64456818b03c606240878397116e018c7bd838307860dcc4688065003e005c987800511e2482494381f50a0a23a446b8145087e00c40b387410aca) (ReplayFast.packedGroup 6 0x286c4cb8b5a94ab08f40584a4fa14a16c443c4a4b8c9204860908912948f192435a4a3d8a36417403d818c946701ec0fc818a945f30342408c1717fd15062c78b0c8a5714ac75d8a2f1d921194760452b8a56150476384671d7928be238845f1db1102e252840a8fe716a43f94a2997d23ac42348ea2934f372c1f68e74932f1b1c3668afa8bbf000c2ef49818b5244c4302814f1d65245648a891d1619257e347891518e62bd451a8091134d0c4615783110555254674a8e55132e24544c0891d882a10645794915882e106457344fb9e0613ea488c0b10e9a1ad2486c6cf11ce2544486895e921f2474487891519862442513c92912ce240c1f8895492e307944b84a23872a2a9a510cc5112e1286e36486c715e5286672b8e7305ba31ea22ec45d1d2d285623384611d25284674a8be708f63ad20bdcc51120505a61ef891702e205960b48d4102ca2f9a0b4c16902f62e524ffcead17ce11a474f49fd8c1618aa0bacbe702ea371a4b1c91b0d8a258a4e9c9d302ea05845ca49d39a3605945d7434f869e1cec09089d288ab115421b80cb0fcd275e715890292fb3b4c321936f080501a63a6806892b7009c4ad4971872a2612231cbe708c63a7a49fc605127e3aca48bc9630d8624da23fc97d1619044636586c7122e27f450c8a21144e04444b8447d88fa11fa48cc91912e627fc50d8a290222288a4e9c71712261cea4d7c60f0055262616786b692b71294a204039962a2a9c4d58b3f00722b02489c49d0d7524361808cd292171b4457a47c18f821b2c36486c714211f063e08a2f0da22bc23e0c6cd0d9e2852316c6cb0d9e2d6a0a7cb1d029e18b42cec5d11661120e51e86c71465093648588f5121a2454489824d123911fe36586cf12b511f636586cf13422d1455c8b0b02222ce21fcc5a10f420fe43e041d3a75a1baa0b5c9d31921057e0e9816b02be32aa23bc47f135e120c23b847d17e111d690690b7217a2622166c2cd13ae118c23a8e9c859b3a4c5ef84691d1d05660ac82cc87df240c2ce899282b7190c1f7402180422e020acc15b176205645234a43975a2db42318c470002290c0d78cb087df3d841f7802a948310dc5ba415b82b629045214a47970e2e32521ccbf08c63302520c16b02be328c2318ca488ff26bc23f847908e2303a23fcbf708fe3b22506ca1d0b3a246a505c4c7086e176a504cbd91d0a11a473d4a078c7622024d7c9af140e11cc23a8c12940f302c23d8ef489f72b8c56684fb15ad28169e48ba293f7190433149e78c4a176a4ebcbe108ba2f924e9c47f08d2320a4c5c7cb16e90b365cb898b0599274680a8a3e859b2e745cc4167859a059a4e7c41f0f6926fe058874d220526f64d9912705ea23ec9a949b5a24e26ce17a86b6935f3b34763848117e5266e02988a493332f0470a84691c150a0e029843284fb266413e828317b126665e682951c45265e589841515f126465959167162522ee013801d027d1d4e31b86d30ea51076065841c815f02bc7a882188bb722ec2ed498b88ea118c6a74989a16e428a2cbc9090b2e278a4c3c9e3087e27b24c1cb2d167e17745b442cd859a167c2c98944859b25542cb8b2280eb0b3477f8e890de23bd2039c07500e5260655782b31431079e4b38b5303ce26b24bfc2b3143925f64d18abb153e00e459d44f189ee2bea039cb2116a217740394075963601d4039445389e2114c307860292f30eec50949778d2613e44b5c4150081255e21f804092a743342129381235e0134002943f014a031407584af1ee1253e29788f907f617324a6c3550c1e1c8a3b2c7790ec9252e8668bb5025204d43b148c1826e23024a3c5a30f6124f619b86fe92632e9c7ec83fc91a318ec468492d8a521c9a492c77d0dfd2486a1f87cf2845241e212942324ea1f3a444d3ad111d16d62d3855f120e16d4444491f8be63d92483c5a703111d463a8823d120b1c5c33048c1884a221447688c10ab923ee42086eb0e0923e62979329224923de31d945091e3108c39d48ef9e9a2bba15dc43705750c46188827091c718dc39348c39242238a161c6e7058640ba442cbb5110a43321f9c3f31185040631d81008ad71c842b543058e260c121fec511099d0f9e1fe83e6894f009c25348418c7e2102476c53125811dd639a877491d708446ea44d78e2a135a474c34d26710186392806091cf46cc47e81ef1331238e47b897891bf3a8c5f484631d2d1fe63f084a9028e1fe2196c32d054d0c1638c830527b91f7639587dc91bb1c6429985310e0e0dc235ec6bd0d9e27ea050c0a100ad1f763bc87dc8c8b191494448db869a235e3998f12811b3d8c046858891a71c6496083510f6a030439d457f8a621ed2166c57f0599232e12d88ca91a31cac24648cf8a621baa466c0270951232e16182209193174432b430196320c02463c93d05591a6634c8c43189e35a2462c1f90199230e28884252036133c8158664918314cc37548bf917e28143618a0a917f1b143688ac8860b17cc1828746917732cc84f8bed08e62fea45cc5a30a5a032445bc6151c9d00ce3738032916b22d456f86c5141922d635f86cb141522ce37d8fab11650ea61a583a891671be488f8684820f1de408348ad8ef21a0a228c4510d0922ae107826a80cf0d0439785a700cd22a6397880186822f3c40080cc914f0ccc03d82ae914b)))) (q (q (ReplayFast.packedGroup 6 0x399c1dd83b5077a22cc4be909d02ea0a641ae891682b701cc1da804b02e20f7c0b283b51e6205341dd83bd06de04ec69284c51f9e029478b83fd03a2056c37c41d19236257449b84171429060e02481699e4248547e74073876a0eec4be8073047a06da039c07302c20ef41da83df077625f40b881ff06e20d4c46981a11d3628844b141618776012c1da897d06de014c09685571a4a12ec7e7825b0056107c0b4407382ca0db41b7812d0276131412d80730f2616ba0aec2f50d690446088816d02c23282088ccbd02ba346a086c1fb0c5d03ce23e81111231038e0d9890280e704ec44c404b80e6012c1dd814d047a097c45a407380960eec0a6823d016222d2025c073076a038c11e804b01e5021e03f845880970434071836b047608f41b7807300960ed41dd83bd080a03f4043417b85de05ec231408787be1af4001808719d903f688585df0859021e751845d1d2e237c00480f108be09241518c7b20b23ad47168e73010e03540ab81830c3e0bf46e48d451d6e03f42b481d121d10436071823d00e60ed4079804b01c60dbc7338073076a0eec117823b000a4b641b5823d077a25cc373855b25ae0c0417a833f20223c8408682e309950cfe00183df021a06944e0861f02e228a2180c6b5131212fc24c849f127d0bbe7478bdf08da3a5202fce8f1d32380c6398d8b1c4e370c02f8ff481c70eec071825f14250a9e21588f084bf1e2c12f807307760ed421682a706e2292c141425f80e6012c1538371027604dc12f84c506221dec3fa40e38776284c03983bb076a295400182a706e2101407142a787760ed438b835113124d9c1ba82a681c70f7c0b88e971d46117446f845f01c63ad2039c07312f102367fd808d0f9616b42c889fe811b1acc046425f826e155c7ac853a82eb0dc446987e282cb23742ae415b82ca18944e9407380960ed41ef83bb0c861ff40a6807302ea08bc11d836b0806056c3e586bd0f82048424c843308ba144c342825f019905ee23c845f17c105d63fe83b50096190c1dd83bd02ea0dc41a886b508aa0d3c24c849f0cee05ec03c818503f20cfa0bdc643060205ec78b86b682f705c432183df05de112c02482a526ce3cdc772817a85df05c432186ab0cce0f7c13984711c4e4044177887a8603190c206847120220c022bdceb508c23a7a180c17107be190c35b82ef859e082c3f941758ffa01cc1da804b0c860eec1de845502420a0c1778127026600ac2bd825b02ea0a94808850b099d0bbe32182ef0602097c0ba82ae86030bbc536830088ab1ff422a487b942a21ec72847fd847a1e2a039c04b03da190c1da83bb077a01cc73388dd0aba1ff411784030ed64fd424c849f097e24fc6c286b6927f082c4fe47fd80e6012c73383b50c860eec1b887130d6a06f63e581bc80e70ed402581ed07760ef41b78a61027601cc2bd825b0f8207b432183010aae100c5f58499097e182c3134607953e0e544ae430182ea0bbc15240738c861adc78b82cf26ca030c4a4404b8776012c11e80731459026655d82b3146101ce49f804b06d608ec11e836f07760ef41da830100e6026488585df88661c3c09040998c0e1af420283df08ba00248788f4301ee03d407881a51486177c4d3899f134a1b5c4d04073876a0eec025822f127e0c0411d823d06de0ef435e86e70ab60f7c0018ced0132168c0398483893e27049b987fc80e718140398eb6813307fc04c816d1b910c061b5823b047a08bc1da83df0776056c32186b5093e181418091310b521af40398eb2860318143e583b5047a053411d822f06de0f7c1dd8005097e1af40398eaf1d42119c75b407380e61b1c3658301090524fe49f804a92e710c49fa874d148d24fe1dd823d0f81012e025897881e70f7c0794077899e1334078877280970ef41dd8a5b00960dc41a78077076a1c5c35a849f0cee1e2c49f4077a022012403b90f0927f1af41ef8471009e1fcc3c68f37055d1fce62889a30bbf1b1c367897288e3126402b809b067f03349b382ae85df40447f884ce80970eec50982ef00960ed41dd84050f16012c52d83b507be0eec1de814d000605c419f812702660bd42388a29055e237c35a80f701710cfe2d888e51d690bbe0258a5b076a0f7c09b8885027604b4262877b136603ce0b885de8097296c1da83bb077a427402582ef142644c42d4909d02e2190c19f80f308e3404403d90f102420a0a079c5a90fe6062c07982ae867f0f7c0ff82bd1b8e35040b0893e85df0ed41ef83bb077a04dc0ff85af02ce1af46e38d4102c224fc3f0849f1459012e1da836d14b60f7c1dd83bd14c205c45098731213a081c321871b0a6e14d43db8471009604cc0ad857b04b605d4152901100f6133c3b984cc82eb48f419f80f7099d012e0ff88e5041a2294177804b02ea275a238c6430e62280c0de4465a39211c474984651d1d11c622f84711d391f8e8a293e30fc529b69b382a494cf01e41524a5b8776296c9114a6186da514409d812d0ef1296e3c5845587761f02202c43708aa101435a4a5782ba34ea4bfc9370d9a25721afc97f15590d761af835c942b394470182df18e514ee7f8862e833b067429d84a50b9925fe5458a171e162be244fd1310b523a5472a8419162625fc558466d913e456a335c66d0cd638a222ec45d142a3a3c2398e9c88bb3a8c22e8eb09437) (q (ReplayFast.packedGroup 6 0x4d940148f1c835b1cb4a1e81cc830717cc1a282db06f2485a0c0c1e512dd05ee1ca891a82e70ca4a15416f83ca07bc4ce416ba3b22d620b0d1d920dd057e21b87ad266635e4682415d85ea1f6a0adcae1159a122c56940e38c7a08844df406983360bd202fcb13143a2ac47858a90809f18b4172404b82be28145c8404582d62dda008c0450ea2012c022805f00d20ed41ef83bb077a053435e815b01c6404403c807b02da10b40ae804b008a017c1de83bb00d2038c808807900f605b40ad80110e6e013c37d807907760ed4198816106e21c643fb416d8a22133c5b9822882c30db409381811eb218a417a84df0d69038e025805f02b600441da83bb00d21af40a683df00fe038c3cc842c80ff37bc37c401182b60ed41de83bb00960114034805f0d7a05341ef85a5022210b4008901100f601fc0aec915017a257c74b407f880a117428786fb06621bcc3b986b8802310b40a680e308ee1bec03f851706620042088c5a50a2204448fa415b876a0eec046c97d036d017e1dd805f02d206dc1da83bd0776012c034805f02d21af40a6808d008a0f7c4be8405020e08ec1b580fd08ba0024266804f030a1e343ab410786e21c5c1a8835302421ad4015849900f21df41ba82a480bf01143a883bb036e01a41da814d02b6011408381811eb20eec1de901106de05c4099836d011a12c41ef840501fa3d0c3db805f12824564367930c80bf0a8402f857b24ce117c308415b87760ed44be9389036d041e1b7810702b648e4188415b820e0ed41dd806902e20114099812706da0f7c0a681b7080a03f40bd815b0b51041e1da83bd00d20dbc0b880450266049c1b6808d07be0aac12d89af020e2602046c3bb011a05a48f1808d009601140ae804f06e20d4c0b6807b00f20ed41dd816900d2053435e842d07be05840ae80690b520ed41dd816d080a0f7c0468169029a1af421687190e26162446a845c82db01140ae8079076a0eec025808d02d201a40a686bd085a0f7c4be86fb017a0a8c9b682a106e2227c284873a82bb0ef41da8069011a05a4022814d085a0f7c0b8891517be3a5c2408e931f320612046c3bd00d2011402583b507be0eec1b78127026602b49d5842d029a02340c0807b02ba1af48f18161880a119428d80cb09ce087c0a5415d829a10b41ef897d0df64db40b8891512a22854986408d811a0eec03483b507be10b40a686bd02ba05ec20291e282bb0ed41dd80690d7a053421680450266049c1b683df0b52478c0adc2f51406038e0b088de811b0ed41dd897d2712478a034c04b008a04dc034816507760ef49dc80738df60cc419c8807045101a6022813702d2393c1dd83bd076a01cc87a93f511ba07b42ad91e312fa1cdc3ca871700d21ad40468049030902364018dd1034244943cf4073826e0592027cf390df50116046804b008a05a40ae80e307760ef4027851100e64044024945680e7012c022816902ba013c28883bb00e6023407183bd02b6082c3c2838109960fec219801b047609c4154415b8a222e9c8fd85ad022317d4492404f876a0eec046804502d21af407183df077a07fc2d888e502b633ac6e3816d120606cc0d68c791b1e013c66880fc811b012c0ae8799076a01140b4815d07be0eec1de81ff11ba156c35e858b0222257451385cf011a270495a4169847a198438b837082bb038c039804b030605742169279047a0c420aec0e3009601cc0b4818321ea0c449fa836b0ede01140ae8e670e6d05a611e93a903a1057602580e3030643d49fa804502d20ef40ff83bb01c601cc1da83df0622044411d876b02ba258a0b4c3b502e1038e79880e282c305845ef846f1d1d058623d846117c1038e0b4804500e6012c1da83df07760ef40a6824d0d7a038c0b085111c8610dc2324161829a1af41ef8161202205bc4af891519ce3a540b9895c82df40440a683df1d6a3a5c6768c7b141a0fbc2a28173012224d20b0c14d0d7a0f7c0b040e3876a0ef41dd804b00e601140b4824d029a038c28884cf2022282a071c14d0d7a0f7c071901102de257c48a8ce714ae25720b7c6bd07be097c74b40e3829a1af41ef80e30a22390c21b82cc81c7053435e83df04be339c5ef829902de038c63989030c4a18840d882cd1b1610dc01f429981561d3c37f425f922a0532071cc7319ce370c0b680e2849b05341ef81ff0b6205c44728ceb1d2a371c0b688e7120610640d681b3127224ac3c3892682d30594022c04b00e60dbc022805303a205a20fdc51118ee18ba0e8d23919dd05d645d828282d30114029804b02d201141b7807307760c4425d877b04361adc0db408d8d9e0932022c36f009602340228d251f9d02361de808d041a01cc1b78310811b0dbc025866500e604ec04687a1029a1cdc69284c51f9e0c440148f9f08ae154c23a408d80960dbc69283bd03fe04ec332836d00e60ed42628fcf0622086c1ef808d029a05c450885af0ac2280c4e988df12c21a3c918408d8b161ec40b3407380960ed41ef83bb077a25f40b8807302b605d40e881fb1a4a443c04641fb847a08ec216843307f60a62046c97d213a0dc40a6842d0e321c4c1a9808d053107461de836f00a622ec14f4175876a0eec4be8f31036d058648a897f17be05bc673415b82e20f7c2d881ff11ca258c4b88dc680e70ed4025817107be01cc0ad81610306) (ReplayFast.packedGroup 6 0xc164f786c513710c06061851b270d0bbe6c291e1059d0b964f789b91392276c4ea89870566024463342e38df61be49ad80f726be0b8a166c1cd0e1e1adc35a8cf725361d22160c79903610aa6362829c854327944f7896d13c6270c4e483a913b50a761c98aa484e34dec4dc4039967e00e492c8b4e849b1b2c4dc423d8d3e4bb211dc0e1136908be0d0844a84174af45fc41ed8816285c3648a3a83a31b2c36489b082eb00440ba80e10ff607440f382ef003626f20f3c6ff205636442678055136505d611a863d268605d410582e4806708d4121803283a30734166870f0cdd05d616682ef0d6e4e1c6c24053a5ea00461da805311b605d41dd801100a6013c74193bb07b906ce1a6920282f73b4c74182c107b905d69c4805282df14bc3cd923f0f6905b60d985c482d313f44ab416591fa25641bd894280a70ed402941078a16132a029c3bd00a5038e51d86c516c9014e083801101c6014c1a7846081c705941b780e3077606dc08380110cc21c3c150825d07c24e920b2c0e3077605a2071c16506de0594071846100a6041c00883bb069a1e2c0b68127026609c40908029065213cc2888283226216a4302814f1d96074432c8e1882db038c029878b020e059408783bb08c20af40b681ff0b5644c4302814f1bce079c1f4816f0a0a2434487416d8b5a05d4498416588c2014c083801107762f2c117823b10160d0a071c0e3020e120a071c16508c2038c1dd81b682cb041c00883bb08c205ec23080e300a6041c008834d07762f2c0b2822f047607b4126849f0f361ad40b693c483db041c0088bcb045e08ec373846107760d3425a812083b34e0c572416d853a406a029c3bb00a6284a071c23d1109014e08384830776013c083816d03b21184008834d07760dcc139823d14aa18f4214805306be049c0f680e2843f0e3457141ed86be1eec1c141d988c200441dd817b825a04ec17a8121045e087a0b6c10700222f2c1dd823d009d041e1dd8107069a0a7c230880f0a11041e284830102f6118408386b102d905a60b481b6820f05ec083816d8ea206da083c10702da44c40bd81ed0266118428486350ea2076419484f30d9e28044ba8a1f144a179c51541ed820e05ec2848169055206da083c17b08c22304286810683a32aec4d18b3b164a179c5a3410782f611844608509026e06dc2308107045e0bbc37c416d82f61184284851103da1d440e885f3060a4194164837103f208ec737816c83a314440e882c90bf224920e8c1ed0552074472183fd20220c2c00e921f03090c2e7a684af01960e920e8c75103da14440e883fb099640441c0818483a310cc185823b1e9a491c1b8417b8a12074430386cf02f5143635881b683a3118411e939903a114261dd850883b32cec59281d90ba22d1a23fc3950cc507660ec847e8a13013c11e878b142502560938133012a17cc0bf87630c56198c25f869a898b48b42a6443993562cb45608439162a2a9c59f84c515c5137e4fc8a0112ea283c50e8a1f144a0f14262cf6f0322186a20bc4170d9605ea25dc5af02ce37a2252c61d08f1096e325825a89431c3c14c83e0890700441a680b304ba4c42240c4ef0ef911f65808b11087e2b3a086c10d0c4d11ee3668afc86d324541b4446fa2e22d721afc25904ba262202fc91508de017c916854d104a1fa4366835e88f30f743a2445f8be6051c2e48711056d076655d83c5153d06be0018c7f03b2364c0d78dcf02fe05f422f847688e31cbc5e7877d019a145c07c409981322d62237caf316b22aec4d18a9f167628c41d48b2486bb0d74015446d96522c442c68b4a85530eec31a82a906e107660ec89a288cb1fe473187e088c311841dd922288c7285c3668a3088c30eec3fe81c484af1a3c5a5405f95222c0c5808b11161a2ac402f92c906961fc412b445f9bde11d2148c2910e8905ee0bd89f8866323340d041b18a9607340d8833088bb279c2af445596ca2bec5538b2d147626ac59f83a91581112e38893dc886f16c44729136882f288c4b24039887200e2205c6d10d962bea105c4a10d69068e3b1866080a7014c2d68591041a0af435a8989097e130c24c80c3041624fc7e781a287df09641c44395a102438a1bcc3bd0d5e039a1bac0e9078d0db683284ae867f11d402141a383460cfa1a1c12109a24edc1c1870f06850d76235840a86a31dac523434f8e6a2044150433f8c0a1e0a198c70f0d6d0ca637f923d01fa133a090c2f5024200aa164c88b0c5509c617a82710e2250a4252802b04b2088416492e686230bd4370802a859b0b340e686ff0e1e4d9435b430180220bf627a82db8efa1bea154c0110df208bc15482db05de0734166870f148e06c435b42ef8a22143417286b70e1e180c3a142e59ee60b8e301874885b71ac416d84a5148d0b6e34e86f90e0e049c35485ff14790aa637c82a905b60734166870f148e1adc25083eb1ee61d2216dc5110b510b360e68f1d209d0aa634e85a8854745dc1d242a1869a0e2214fc72f07b6407a14cc3170d6d09c6246825924d2088212fc2f504b61c6c0148f4884b70bd40158e630d690936297895b005611040f6848327e90436967810c843f2f2c09b813b0242087a0c0c1ef0301087e3da825909890796321868a827b00242634095860a04f415b83710e2202549ee41b39e2e3b4a0d8c6fb0df2))) (q (ReplayFast.packedGroup 6 0x2202009c039069a00242a9813b025a004c91f87dc8027002400880390aa61cbc1a6829280130ed41dd82c10096008438a82a70072002435b837903d23d94229944e8013008438a82a70d6e28b401082a90352020c15380210e2a0b0435b8053002200e4154824301b623940ff804b0e5e0d34009810b086e034465d80a50012031410c8a4f1265034647f86bf1201004e15380210e2a0b0400986b700a600e415482430e5e0d3429f8395080e04f426682c08027020c0ff80110582012c0108715054e034488881070d2a37a447380f300261b04221410780421c5433081a900421c5416086610486020c06891110072012c39788fb0216041c052925b0e85041e32f81ff1976004480684371205034601c808303fe004419e82c100960084153872f069a0d8429785330abe069c212900d02ce17840dd80430302429c43c40838042012c16080390e5217e4153871501061adc3c0942f0a16041c376862e810700e435780210022020c0688158810700e4397804b05821ca42fc834d252a008435780110abe03442138043010621e426c8f1f0ee20f6c08342c1877607a424982a703d20ae676988b083d300e4397834d00220d040e982a883033a246868e6d1b4e37a464b82b905ba06020e9c8ab07110596295804282b30aa43fd87c681a300e4397871501a21982025c5af0776012c154802102ca05642d6801104a200e43c0872f069a154406d82190086142c2ed4159855200440b280e10ff6008401c81590d5e14fa0acc2a923de00e4008816501c2068439780210e2a012c12882a7069a14bc2a886b701b608640218f650c420fac521815911fe1b0447e416580420aa42d6853303a5012e2d783bb055200e4397834d0022012c0f480719f520e22025c04b05520b0400880e10ff600e401080710a7d012e01c82a90582004407081a10ff61cbc010834d23de1abc29f85510bc206ec06d804308ba290c02581650d9e23d2160c021055200e439780d1846a0d34008838901a209aa038c72f0aa2010c3aa8a0b0c3e142c1ed874680430eec01c802100e20b341a6923f05520044123805505810b36038802100721cbc00882a904260eec3fd8247008e015414242c1869a48fc0088247008e0d34397868d067d0a8e92d833b0ecd01c603885ac81d3192415186b880e3008401c872f0aba2f2c008821300aa4152010c039069a1cbc38d80111a4e190401093370ee100861668039069a1cbc38d8071077618f469380110552197412182c1037611d44ea88b50682008419d80e901ee133c45f402183fe1c04457800900421602166c07100720d34397871b1a4e0b32171d3370e890b3631e80390e5e0d341dd82a90cba0b040dd8475116a0d045e780cd0a2e1be2160c01101b501c601c834d0e5e1c6c154865d00e10aa65e58038854f0eec1da803905431cbc1a68f1707110a767b285bf08050a2639793ff0ee10a16021847505e211dc02142719212278c2ca89e8845f25b44ed8091137100e61da803883a32bcc59d848b16b106c624c80cc835f049c099802a83073c9c29541759006180a0b6c393154500e61de8038829b47648394039829a00e4396847902460c4c37d414d8776004420880110305017e244910280730eec01c849300bd038e31d82a70fb5017e509816d00730eec01c805f036d00e631a8038817b1b44545405f80720dac482405397c6254a01cc0110072014c02f86b10179017e0e2805380a600e402f801101c603fc08fc6b10601038e00881ed17de038c18240fd83a226dc36889d8807300e402f80fc81ff0c1414e86c526f503f600882e28073013c0298039082e04cc09381ed12f2292c12f86eb1811014e01c813700a5017e01c845f00720dbc07e803900a604dc07f810f029a1e640d8805e81fb03fc5168011007203fc02981370f82053409980fd023e03940048a0a823f00e40298133024e04dc00880ff01fa053419e87b713664fbc14489eb13be10640d740ff8072014c08f836f012a03fc0ba8511059246e424a417581fe25e208fd22301ff00e41b7878a80730044029837101fe00e408f804f02ea02f618280bd0726082e36789f882eb00440ba86a90476011c0c2878d0c723ddc37f411f80220384027811f05c614bc5fc93b92881047e008811f059a09c415482a0823f0044105403981fe0dc40298011007216a440f403980720dc411a801100a623049c091ef08ae047c9ac8285055209c208fc63d0d6e3c04167403981fe014c00881ed11820e0401c8bef01c7038c1c986cb13f100e60c1803881ff0dc4029801101fe03843fd804f023e0b0411782b68583144416080e70616169c3e4411f86e203fc02780110ff6047c2f9869d06521a6a08fc0ff009e0b040db40ff86e2014c07f8799023e488a142c2e512d9047e00885b5048618f49a188eb05de1d2406193871cfe188c0c240ff80220dc48a18053067a0e3407f828510822f1c808811f1cfe030c062851306da041a142c0ff002216d414285f303520d1461f85c6850b11540c1c6cb04e103fe00885b50c7a2dd40c18b75067a16d48a183a921962f1c20684c3023e10e426f8321034a03fc34c828509910ea62da9354871b00441c0c24d13e1060e0c18c3e86f71ae435a870f09490d3e07b851a868718e437c43018c7a4d0c5ba82ef09460c02194d1d30951) (q (ReplayFast.packedGroup 6 0x15943a14143828605ea074c0e90d6d089e078851c816b002405a41618c9e058210dc52f12b506ce32381b28433009c45142159f0e0eba106c01126ad080e2b0867083d3192448940c98a6203220e9c71909b506ee31e822683670d6c46541a98e420fda0d3c12b05e9068e2978c5709221f620c6c3db04ba0e0a0c0c42308561c8c25387630fb505d621f8c8282df0f5c3b8416598ae2fe430a85ae82bb067c4a7412d8b4604b2079cddf01e5056612c829a827b16940c4413b8a5a108c42c412d8a5a210c2b1933308461562083c52d0b461cd494940f39cce14b42d0808510b1012615793ab00921992071c18925b601244e540d1903a1982062c5a5020101b681f806c816f2de40768186812b09941e980718f76389201cc511059100be04483e080430f440c8802e80270c9c1914009877a0ed40098493001200e4010801309ea02cc2208341069a1cbc00888e91be23e3c149821b0a6a1adc7e4859b00e214541014071802200e401080b311d20eec6f8821b0d6e166c8f140218026124c1dd8071036e025401c8009002602dc038801100420384397834d0682034437d836f008e3ddc0c64095807202dc038801100421cbc357830f0b51008601c872f069a02dc1f1929500e20d0409680211f1e025406240d184b61aa435a85bf0e3502de05b80390e5e0d34008834103a502de01c834d00121cbc0798388812b00e4397834d001201c45e58137040d020e151874280e300e41a6872f00220d040e9807080ef10547784071802600e40048341002201dc038859b04d501c601c8bcb024e04dc05d872f069a01c408f830d0ec60884246407180721cbc1a6807080ef002401c8bcb026e0d04008802104d603cc04a91e080270eec0048077002600e40598f4504ca0d34008808301c60924123813300aa02dc0c288032316034402140e380720d3403b8009002602cc1328645035e2f2a068c5db0ae60eaa041c039069a01dc0098d2709ae4272009c3bb0106002400880d10492038c84a813300260622068c13d027601da009c07700721cbc004808300260344083413d80720d3403b85e31a4d038e01c80770106004c1a681a91a4d03460088137061e038c5fc40138776020c1b780830026092401c80090e5e1d0c0c481850c4205d2009c01306de020a009c039069a01dc39784d101a2020c009813b8b8a28b2009c63b0026197a068c039069a020c03b872f09a21a0c38a86470ede1572041c077007200245e580bb024e020c06882650f55034601c800907762f2c09380bb0e5e0d341c280d1069a1de40f0822108d503467db829d0511031619f80f102c9020e004807700722f2c09b834d0176049c1dd80830e5e097c51640838e5e349c31d847f053a0c341e988d080ef01dc01c801111d202cc1dd859b009d01de01c80110042020c068802100720d34004872f179604dc1dd80f3025a04ec30780c5040e0a14808807682770eec06887c0825b00e4004802101e62f2c09b81078d5e16a2079cbcb026e1cbc1a68011095a0a4c21d933681a3008401c872f002203447d484ac81a300e40048bcb0176049c0d140c584c606ba038c76308fd01be3b1848c802719741ca4009876a01c424983bb0072002403880c5002601bc78b8ed3145901be397834d0c7623dc452899b0486198a009c3bb001250f406882a9018a00440379095009a038478b8013034e07fc008833d06c2148447285b1030103467a28008818b00e40d9807180720044010807101073ea43b84071807201c4010872f00220aa410682e280e30044010800900721cbc1a68f5d04360b8a037c009287a0aa40048039104601bc1454013877600242968039069a3d7400882a9042a004c12380c1257d004e004852d00720d347ae865d0ab900261da800906de00e4009834100120044038820d0042124c1354071801200e41a680710dde008413287b480e3002401c872f06820044010826b00523e7c2a9855513f6020a009c00906de0eec01c872f0012004c03880c501a20d3451688bb0c860af48c040c5877603140388f170571034631d899b0cc5031601c81b300e300e40048013041a1cbc1a680110042012e99b8386804304b401c40138776002409d80390e5e0d3400880210f7a00e4397834d0012012c377807101a205bc09e80f30026041c38a80c4827b00e4004801300960344083871505421ada096c34d05a1041e01c834d0ab248fc4e740d180960084068852f083628b2079c2d31f6e10742e040d18096008401c872f069a1c6c3218a2c8097008401c807103fe004c008833d001204ec397869501a2012c2ac900d02ce12ec7448c13157a23ca068c0110a621554041d0130509008601c8013001204b41a6808300421bbc3758009025a00e41a680130106008469385551b79020ea1188cf03690086004813b025a00e4397834d004205742324021801204b401c872f069a008438d85310dd6002401c834d0e5e008438d83e70cc50086010803880e3004c0088039001204ec096872f069a1abc39485f9202601c40418219008611d41f386f4818b0f4c3da4083801200e41a680710d5e349c1f3863b06de198a038c0110012004c80980390d5e01c404183e70a620a12038c00900721cbc1a686af0022020c1f3877100e21992041c0390e5e0d3400882928097004487940218022) (ReplayFast.packedGroup 6 0x175c30c9018836720ac416817d90be01f20b9c09f0a3e131a0b0c7cb091e13320a5c2ab00f222b203ec65b06c6221a03dc6c7001a193c03d8003009e005403e409b8b9e3d4a03ecb61169e2b8c58a85990b522cb4766843f25b23b7a03dc64f009e1b5400a807184c20792034c72f20c1019e1dc9038801b00342d380110366007c03380690fa62e9c00d825900fa0cd41168071054a05f496b4069801a06cc00f80670b4e193c12d81b9076e0cd40b9807b00d2097404d407b8a1e1bfa034c3350c9e052c03d92d70a6601a20a5c01f0b4e193c1db8173066a0a9411682370296058204dc60b0f8501ee12d8067003e169c03d817d0c5218bc1c1850f0136182a0d9c00d06da265c17283230b4e032439187d303620a2432781b3056a000c22b8ee71dfe1b046b28567165505460be82270c5d026e0b9874b0be20f52034c5a725ae157c29880d714ce10c202bc3fb0d69003604d81c700d20b8c04d80570422071c10f8ddf025204d40068221076e0542110c94d076e26bc116825907561c3c1108383057e0f82034c09b00ae071c034821fa236087a0e3c09b001a265c02b821102c20cd40948135043e00a429881c70e5e1d1418d837f032e0bba0e3cddf021e0edc10d814f0d9a2bb44c78afd15d62ab40f581c684ab13ec5a784f115c5087e09481350c2a035c39182548423015c09a81290f4d015e04d826d001a015c04d864f132e23b436a8323023b0edc008872303620c0424f82c1023a12cc45341518d822d345b38ae113522cac59e8abf03d6164c294819102a1015e04d826d00ae01a2038c22d04b20b0c03840698c9e1b5202bc09b132e01a402b41b1845a095202bc8ed0aba1c6429980d700ae095400240698136265c1db864f11da393c0ac800308ae109c39180690c0a053c77186c7043d01a62978beb0e1e01a20acc73304c2134406b83b700ae0bac3b2409b801a026c067c72f002203062c383c08137193c0db809b026a06e400683791bbe0e340a782ff06b6030488d861481830d54008864f02b2084424486cf12ea28ac5078a1f144a07ac2c992a28137193c0db836d03720d6c04d80c10dce096422440c183720db41ad835511da00341bc8ddf071a053c2ae855b0b160304387838707861b3c4ba8a2b147e07ac2828cd28183115c0a786050022193c06080cf0cde4ef2067c6e90962055c1398e0d199e06c4067807b067214545e18dff1c2e446423484d51ab1030600886cf0ca627d45158a0f143e289451a83630519026e21380c10e2a06c428a809b099d06c635b82cb03621ad21adc00d06b50e360dc838d07524ad21d5c385028e3e5489243a985fe2faa1c6c1b906f2193c16e870f07132fac0db42dd8a5e030447687230fb60e2412c825d005619348d582dc86f3193c399826121fa06da1b6c64f009d0d6e00883c0868b0a242b1844f0c290d0e397858703990cfe574843f15e90bae29882ea866729f45348a6304ea2932006c3bf0c9e0714006872f256a013c1a083b910121d0c24087e6801b0034098864f038a23b47c386cf143e004495a89f5145628fc50783330bae115c51a8633087e0cfc3028a2519f60d94146433f97f215e45f5400d8262193c0e288ed1f0e1b3c50f80110666003450789f51456115c51a8a250c660a3421f836306ca332212bc25715ad0c3e55b93d914d1003632783b900190bae38c87150e22098480e82eb07c101c612c8071205d01a6187871a801b04c45fc842711da1c8c3d7800d04b23e1c19980690e1e2fac19f8f9507050cfe09888ed17f2109c39192e5001a09641108fb7070501a60988bf9084e14bc4768f8700d21c6c1f7864c861f192c187419d8e5e0d041f180cd03e6066e03d8184823314b43dc8bbf033a066c08c433b90b6209c2a3854f0e124212144c3570511039e1da8511077a00443c885a70db203840f380e680fb169c28887d3174e47d40fc822900fa492c1e041bd837a100a199c73304c23c549d984d10c8e1dfa036c28f00d902de05b8188865b138c3ba8265032d0ca65d3834323e90c9e12f80f98a26027c19980f8864708dc02b42e58b4e032439787430bf20b9414f8323046e1c8a191c25d06590c869d2886e860300ac373830086231344015430f85ba0b4c12e84d0861706940ee42c18582253414f80cc80af01e402b430186b204a425a42f3880e100a178c6cd2089066639a85a51e2a160c2fb819885df1cbc1a084d10ece0b143a1831124b50b9628580cd0d12027c07c41b38b4e0324130873309a21f3406b82e505d60f841aa81b30f9e1c6a175c0cb22d50b96130901d1c4a0d5c43a41e58e660792171c33501470d044044057814604d4213805685bb0b4c1ac904085a7446c01542d183d2107c24e82eb0999052e2d386e705d24b5c2ac8129269e052a166c8270fbe216c32d918d06ca150c44142c986ae0fba15cc7110e2a0ae2034c49f0a5e1ad403492608423092c10890ea833b067452542c18a5e17fc8f842bd8dce0c6a15cc4a50d6d0aa624f942a854f064471842a398ca19d464342a19d4619d4716429d8c664f0a14dc74918b61bfa14bc511093e132c17986fc85170a5c5f587150e1e0ecc3a240638b5e018a144c259256d0a1600a83c084bf1cbc3a187710bf21f5205acbd7016a0c64059425b87f2158a123c72f04c207920bdc72f0682))))) (q (q (q (ReplayFast.packedGroup 6 0x3a320d9c3b71391037600682f103661e6406e41b381ba06cc10e81b3077e06cc1db81ee81170f2c2ea82a70322022a0f7c00d11c207bc983822b002a06ca115ca4d079625ec0f58a6306661c842eb82791136334c52f883b0d821b342c5903b14f229641548a6483df03740d981ef043b087427a822a843b1cbc10e83e304570cdc37d421d8e5e1d0c275860283df06cc1df81b3076e003436e800d23764c1c0d988e103de087400a931e843b0e5c4e489df079644ba0f7c00d260e23843669045050a00348dd931f072e175c39089c903de07ac1e5889b19a620ec2c5903b055227920d9c1b3011907be13a89c8836700343678397137106c636089ee834f26a408d8b12833306f40db40dd81ba003436391a48297287408d897482331d74412410d99860fa47c840eb8e3e1c844f040e983224f6206cc5050e81023e1ab81b080fb17c424b869a80f747e4090406386ae0964109821d011d0036006811900c603a44548011001a06640068011234606cc110822700f600c403e92450bba1c949358591087e0f9203ec00d00c6004403d803101d206cc110926b0d1e1b340758297193d01ee008800d01b201ec031800d036601f4397880101d101f600881990022468c11382210d46052c92285dd0a5201f493586cd193e14440d38575021a06442c585b9146e4c0a0d3c011077e1b3c088414b802214bc03e86cd193e144424f829707ea0f0203dc011001a1b3c1db811080c7018c03d8011001a01f41a081ee80c701ec3978011001a018c0d982212222089c018926b0832052a03dc00d0366018c08c8011044200c42f78227222201ec9354063801a018c08cc01101b31b3c00a811080c7003400881b30232036400d802505921c441dc8062823303a400681a702320d0400881ef89ea1b343ff8c9e823300440068199001a00440d9822124d61b3464f91a30e3e069c2f78119248a1b3c2ea80110d460f2c3a0889b114208ac42a81910aea08b40f7859f180d08b61df891a823314b400a8bbf0232292c66881a11736006401741a7802200340d981a70e5e0b2406cc0d90273089c110926b087e16bc0b385ef027203240ff857508ae374a0d3c011001a06cc8d185ef044e175c110926b02ce16bc366843f193e032422b86c11dba05f40d38604844f298c1cc8944834f14bc3cd82a917d61ee40d34119802a0462110c961073229d209cc0c90e7a109c09c855e83cb09842288f6506821df430086fd01e2434a0d9c00d00221e940ccc6c102fb468453c411192360e644fa40e98022003403ec6c7074500c6969893a801b01f40b7807d076e03a403e835500620034008836d022216945cd8a3307aa17d428786268223088407586cf141e1a3c51a40eb811a1b3c5078a1f146a1064292913522de18cc0d940e980fa0edc1bc40a38d9a296203ec03100fa03a419a80a30e5e0d041e38766814701f400a803101d21e740068031014603a407580110f3204420b9c58f0421044620c847b0d9a14145748af514b22ab4292858f0c664c22075c6cd0f322b9a074c07d01d200c4193899681d316dc03e80a301d2004400a841901d6149489a8f6f0d8e209453d8ac1053a2d82075c6c7165903a6006857c814701f40518335055503763638a7a8147193c36a803104c206640f2407d80620db403e872f06822f3c238877d019a03ac37f407d802201f4046c6cf13e901f6006803106da01f4110864f011a04440e2408d8dca02343678a1e811b149489a86cf22de28d4500829d104901f6327808c80f710640be403180f601f4144803109ea1df400a86db06820b3c95a809b901250f4074403180fa005403e8195014600c420c86e480631b94116825b0d1e18cc39a80110c9e166436781b713ea28fc19d871f113600c41aa8b9b0786094c3a0809b144900c6500840506920f2c73c80310e81028e006807d002a088203ec00d0022193c898807d014610640218a5315ae2b4457287210caa196432881728147193c006807b00fa0da4110833501ba028c58b40dd801a08dc110407d801a01ec898864f044e0cd415282ab00fa010c1a0872f01ba052c40486cd15d1052e21f8725081e3bc206ec3410d9a202457a407d801a01ec11382a522620cd41558011029618cc03e8a6915ae095c5918b530676149489a843f102620cc4318ef1090e12142b783150cf2179406e86df200101f603d800d044e0a94898807d15a22b947b68825104e3c4442881b880fb003403d8227054a44c419a82ab029618cc008868f0d821b340be8ae914c62cc4595833b0a0a21441df899527964374415882d0b9e2c7442f89c10a4601f20bec68f0c66149489a8f6d038e20ac416817d14f9052e8988b4b15ba2ca45b186131eda2284413885102950aae399826121a6134403c87a6854b0cd411b8b17068220243668ae6846f2c1c58091310bae1c841df899303d6334c1db931c844f0034898864f044e08dc39787bf008608b434780110d9e27d450f833b087e1c943a188330b9e4f5a11bd2b50f4a08dc12dc6cf145508de11686e50d9e287c0e38a3e845b1b3c51a4227801a08863678a1c82e70b340b0c851113606e20a5cb2908da06e45b140d7829608dc06b87790d0e1f2c226817302c1028609780a080f701ec00686c71a8e2c52108c5250e4a39e20e3c5990e3e10fc2eb8ef08373) (ReplayFast.packedGroup 6 0x1c6c17e863d14c629e42e88725087e195c52c82870271020e532800d14e2024c041858b24da167c0bb892281070034538809312f607ac53e8c0710a2209c0418a5f0d8a443453c809b881a432a041c00d14e2024c4bd81eb14fa301c4278f110baa48e49d493ad0dce00ac391808310e229e446b922514e9020e53e800d14e2298c0a48d2714e901ee0dc800d00f6026c4f889eb09263f0404185990b2605ac4ef4083813601ec0dc89f11372279400689eb09263f041a0872f01c6277c04186db09ea2724066817d12da07cc362917b01df06b4404818d01de062a0c6d3430e8615c4a01417d8236396c7bf945281070d04397808281c727b44dc80e302d704b44f140e38ba214a47cb8833106a20ec4298f050da2185c24489db09e63dc204dc07b09ba026a063c725087e412477884731dbd028611081110682089c10d83b9087e1a8c16793431cbe0acc0be4031806207fc2ba814122a5026e0dc809b167e0e8c050858b0b322c5448381ec8143031c58a80e302d61b6c0c68289059e07b41448a1310e207a4090889100f210a4050416b965a17449418afb01f647fc5b040fb8ba2149c3928f97087e095c41940e3962a1c0c4d5915d1cb620bc41387a910a2514c9e98ac10db62cb2063ca3b0da22bec0f18a128137003459d8b5b235a026c2c99159164a0a2445c834302d5026e0068341018e2c3407182890db613d4167877d013606da071c5270f7e2c945aa85d10e4a2e2421f9283106620d4778823b15e5031e00691ad019e0ee47c38abb0f7e2c941a48b550ba214a47cb828d106618c431b883b16b24f7c782407b8372003403d89f1137227ac4f289f3012625b47e080c70baa4374368885113b6209c07189df0236396a071c425102e48d44f1814913d9031e2cc859313be041c4f1407b837201ec0d180c70b1616642c980fb012648e40bb91311126040410c86610cbe0f24448853701c505de91c93ad0c2a208207dcb15165a224c09640c784ea48e40638a3f0da22bf49cc8841050e1c8c01588d70d8a2d8c5b388711482053c30285a903b23b72063d239018e28940bb86c5273221041438b3d00561e94438814f051d031e2ea80c7271e1754063923901264e6442087230056235c147876910e20f0c90880fb0d8a26a45af81eb02f31c7c66940fb8baa25d451a8a3903d603ec38f86ad02f10a3e30285a904361414147902509e636bc1e193a50706092433040c7a472024c9d493ad0dce1854143802b03ba488c3c587a510e229049a18605018e0e0c12481851006417414eca2f1df10a3e30285a9043613b2143c8410c2a174a13acb6914762cfc143840b14260ee431e81e31582292c58a8275165a0a24438898906be2244090936714cd09d630988a104e90a1e51d8703180e21442058a13104e078c8ae8e5b1629078e31e93b48347003459d81a30b2645645928289117207120d1c00d16ba17540d189a3038a06dc3d28b5502922c941dc812f851200345ae91bd08de03745258cd30056078c03c812f0309052698188370291068e0068b5d0baa43740db8853109e1e9441a8f1116aa46f49818741164a0f0c143846e80f706e400683a3022246b403d858b0b3e23940da86d1126d01ee00691ad2472024c8d192450baa044436886c5193e05f403d939910821e942d8870d028200ac10c86051a1501ee31e81b5084a2ed42d79275047e21c403d413b98ae068c09d41b9837209cc365933c849b14bc12642098412377a0dcc1b90d9628aa126d22f23a106e60dc824c84ef126c00542718d7e2c4a0dcc1b909fa09dc37486cb03da284c138828f143e21c436d8289149600ac448842901610a3e31e8b7517d612249268a24837309dc8ff827709fa1ba436581ed142628fc51a82710c7a06e45f585d5144909de374804e84e3162c98681b5819206d444b942281cb37ec147827717aa387c0728df118d60b7c726425784ae3bc20d8c5d70361095e41a823b881a20ec42983fe846f0acc730421b888e4b6432f41b98c2e332c8c441b18c262e240a4c8a1106a214c0dc40dd8032009c017c02f0ed102ee297863d0fb6086c1e687228167197c3308055097102061a48172808f10842148722801b037405a80dd0776003406e92b50e660ed40de400d81ba0eec32781b7010202cc00680470c9e02ec026805507fa071205dc64f0475011e00680810176193c19e8257178e011c11d40bb8c9e083c435804e810308dc06e8009001a193c05d83bb053a09c415280c3055606c404081488557098c43542a58df6479437c429d846e03741da8009001a0a7415284a107050a9606e823701762f2c09382f5001a21b214ecbcb024e02ec1da834d00120a741c287bb13650a7617a886c84e31a541384285873624ea138c013067a07ba11bc0dd077608da059c0dd077602ca116c39b126d083611689b883334d8437d40b381ba0024138819917ae02cc10683b50439066606e83bd0012193c1da82850e660662142c6cf12ea28ac51f8a1f14020f2c0f585050bae334c2c98a0e84e3037400483b504e22f5c81880b284e3037411b87911796043c00486cf04b728ac51f8a1f021a287212cc9e913e6277c08689e2846f003411b82578d9e26e211bc6cf045b0e6c48d40eb91e627a44f980eb04e2278c3d189c8845727c41cd8964843b099c1f041ef856a)) (q (ReplayFast.packedGroup 6 0x28d206ec0dd0d96287a06ec6cb01b9038e27c804081bb283c50e858f087e03bc0f68a3f0dae283c349843f143a163c06e81f500ae2fbc07140ef947e28944e8856b20424622071ca3f0dae10fc51c8dd900c20fa433640dd943a14940a58549142620945f789d1049d000664f81110aea0504386800080af4fac6f78056819f02cc02480cf27520fcc91c93ad111e038a067c0490166031c2d381b503d9031e1d186cb022102b600680ac816701240278799038902ae2d6870d0b22050405940018122000480880ab23de0aba059c2b51a1d02865718a3b165a2d845608b65087e08da034c9f50d9629ea024c0690092140a034c04915ae01a405988950092033c50740698092294c0638049001a283c56d926b00d20284067c6c515c101a60068adb15a2024c572898d019e05843688827159a01a46708ace819f162c0bb9130818f012450786cb15c502ce024800d15b502b61e1905b08dd0286397874526861d0c5ba83d727fe13bc2df8602810748e49cc884680d320642d781b480af4b64263404980ae238402b800d168e01245159239018e3842024c05703722d3c03488e1010600345a385ef04120122041c8e1001a2d1c0498a2b247217bc083808306aa02cc31e8e10810726745348b0702362cdc5a98ab701ba0f2c0c8830f0d8a1fbc5a681170c7a0f22034c057001a2d1c03d8069145600345a386c50da22d345f78aec80f71ccc8f5887680d3015c59181b9169e2d2c21f88e10c0a053c0068b470126086c2f780690b5244c476e4069a472267451593a9050e02b457680911909015e0348057019e27d40068a7104e61b4452c806f97de020a034c05704e606e4034872f00de033c4fa8a7b14ca0d042498a751f82028453184f50db604b45268a5f24da03bc4bd81f300f6020a077c191081e054a050c5930ba214a47cb8833106a20ec4298f050c2e48dc24484f314b203ec7b892f280f70d0427a80cd0db61cbc077406f801a1d6a034c05704e601a40378093019e27d4532897b14fa175403d8a5f24da149c9418a5901ea1cd4050808b03d621fc52681550d8a0d54943848922f64ce410b86ba81eb49b453e8a650baa25ec4fa82730c0a16a4362831d03d645ec7438de70c7a4d9c7bb407b80f629f45328a630b26052443e8a74819f0e5c02b40bb8432198c1e480b6814348d484e8429008e2034122407b820e3f02037c00d0eb6015a031c11b00c501a60dc805704e606fa031c7d1054d015e006807b00ae29c44fa86d114b22fbc902405780f601bc02b8063037227c400689eb137201a41dc86c5023e45ea034c6d113b61b14145917a80c706e44f8849306821cbc1f1852f049a07f4034940300c6377c7e04063937227240dc89f1001a27ac9a189ef0566124c4f689e308b2164c21f8df71cbe0d9c2d78cd902620f0202bc06300ae14d42fe81e505762f7202bc06300ae0d0439783e30f7e44c42d480bb2472031c06083b9014207cc067936917a6173406688bd0335033e91c939910820492060c72f0181031e397874526860f5c7b940bb8e5e0f8c3df9131001a2c945aa8b0d087e1c941a0872f0e86173c3ff891d1de1015ea1e872f01764ea40638057275a48e447c8165005606042dd40bb801a46b406781310339018e0dc800d16b6018c449827e80c706e40318a13165a16a458a8599001a2d6c1238b61131610fc5f782550a323b52031c1b900c617f442183a280c706e40068b5b018e07b202bc52f0e5e18f403187db079a262c1ac872300ae0d72037c07b00de26e400689eb0da21b144ed8bef13dd020e362917a80df01ec04180bb022603d40498031009304bc04992390a6a1cd409c8355250e02cc12e863f0276212c2e6819f00de224403c92770092037c19c8201030904ee18f87fe827304bc04980dd0272488a018c8e50b6200c209cd239273226ba097d2390f1618f443890cb047e0d4439f40f581ea020a089c08323fe020c07a8093027204ec089922324724e64420846b0056067c93041138436024c2d4913117de432c20680df121604bc21f8cf90226071c3688ae68277086c91c85a9226204ec16a92fd02d64bf4898815f09e61be20b5d317266a2d8a0afc5d703524c74362904916bd04ee5f793548273052c12d40f583da2fbc50940bb80f6020c29780bb0276168c07a93a9275a48e4391802b1a4e057c8be85fb05b503d60dc83a2817701ec29780830176162c0b38f8502ed02ee03d8083018e14bc0f693a9275a48e4391802b1a4e038c8d580bb01ea287c097c6d115d103d689a812f0bae4d7205dc093244614bc91c93a9275a00ac3918615061246ac693815f0f1602ec5ba84a10946170c1c1825d0492033414e80f5030904be51f8a01142e175c1e586e281c704443688c9e818f14bc0da84250b5e49d45fc821502ca04d413b4083801a020c2c585930b3e45646018b2512ba0d146ef4083801a2d740418b0d235a031c59281b70a6a038c1aa8b9b07660712071c00d16ba06548de846f080a2f742e78cd3038a07ac09789a2818f04341b285250e42184c443863107120712041c00d235a07140db8beb0f4a0ea438782dc80f706e403d89bb13ea29ec04180c70b260bf453140c7801a29c42498a6501c60bf452f8a7514c616a410d85d1018d038e0068a71092629d4397923914ca4ea49d686e70e46) (q (ReplayFast.packedGroup 6 0x2ea00fc01f00024e5c018408986ae08cc04f82ed019a098c92b407581be02da00fc001002a001c00f90450d9206fa00fc031003e1ccc03a863b014e000484e91e91082092442e808880eb01d42d440cf8a0623842c9932080eb007c0538007037e01d4047c6c9208901d6018800100da001c1ce84250aba185416886bf22f500fe32f863f011d007e00080150002001c01880a7003e238428191310b52086c06381bf09fa00fc3978075216a033c5bc8fa501da13a203ac87908ea00ac28c403f837e140c10d80c7007e42d403a80cf8306199203acfa500e900fe281887908ea146425f9373076e00fc2e585852049031e06180cb0a3e14ac5bc8878818313f482440b3903e198a043c78d04d64b9a025c723009500ae21080470852012a00fc06d00e24eb440c802b0e4618540ee829301a2021c39783b705d202ec00f80b2817706143f2824926360e0a059c8031ba24d0c255803e815b15642118614814f001c7e0408f8cbe19943878241062102269cb802b04821c12043c81f01a1012e015804b09a1007e9cb93ad00e200ac00f808904d501c6120842b0cc901be32082330cc501b638a915f0dcd00c6006875f000f000400a80068047301c7c48e5a803f1cd42684007800209b40038001010e00c49a2823900da2cb453d8b6115c61c9400f8b150a4a163c0118b650c6e01bc5b4816f15824f0c4128549077e4572037cb6116ca18dc5968b1515c60c0c332843f081a4b64047817280db01bc738806f013a01b403780a706e609cc00381570062000411c9345010e01b40378071015a000411c86630e2e1c3c05986bf16cd02ce07c829f179e0332056c37304e6001c0ab8031000208e49a2808700da01bc038840d0d7e2d9c53c8b130e5e3db41db800f0d5e1d144128abf167a0f0c3f480e880e3027433283030a0a103403880a78d7e2642047c3631c1d01c613480710d2610fc13885251eda0c94020882b104a1794280881510ce3c44418848700d6456c2b783cf0f89007e00f8e71011e18f48af8888810f021c5968087000200c4011809d8d7e2caa043c06d0b5244c40008031268a021c28c8255013a2bec58a8b4f16c22b8c971843f25b23b5204ece710b5209548988519268a262c76a809d0d920cfa04ec6c91599021e043806d0b5244c40008031268a08e458a8a7b169e2d8457185250e4a10fc0538b650c6e02ac3318447013a382a055c43f081a4b640b983631c15029e9a28b6115c62c5431e8beb01f62cfa043c06d000200c49a28239004601c42d49131010e198c318844704d21c9421f82710d7e382c2928a79013b0d9c1b18e68810f10341348693010e1afc5a64087887e09c427e804080e31afc5af406f8002008c018406d8002001c01882391296008c73840678d922cb2018c031143501162e890488063001c000803101f2055c1398067008a01c436a4045801a2b6c592854104be00345ae8b5b16aa2c9456d8001076e00341b98a71161a2aec292804480cf000400380310b4e1f4c04786d4808b10fc36b86930e424ba41e5889b113a1fac41a88650cfe43ec2b787d700d500c600083bf001a2b6c5a38b2516b613f401885a9008a01b403382470d4101b627e85930e7202b40d440458b26000c0228ef5087e37bc76f4031801a00c45ae8001000e1764191808f023a009c16940318002001c39c80310e6609840ac84d1083e035a018c739001a001c00085d9076e00c2033cb49134a2c9c5398b0f09fa441a022cb09133e441c5354031811e0c8c373800d043e23b422b802b03ba06944e0937316b62d745a38b2515b63b6c5aa400780de00041df803100ce00041d1926b268a08e42ba809d0b2216b40a080ab0e5e0edc15b87430592069404385f90d12001c16b82f7013e0d04066400789620b6412f81bb0a2632ec053804513322824003806d18161bc460a40aba68a02ac9a282210746468c36b863d17d60edc2ba82270d463554922409d800208e403cc4250cc900c600083bf006201be64f86c9074500c603385af02ce06d40a081ff0bde1c3401888c31989019e006867a809310fc03b401f8b4e06d2000c001267a45b4000804900de019c03c8f45003e02cc04e934080cf01bc05980010126019a03dc131084a201203cc0011f8101be060806f00f602ca037c049000202cc7e0806f0e6a1694140812d10fe02ea037c001009202cc99e807900ce031c99e916d267a47ec37f935b00de182a03cc00100924cf40338079018f14448b64079809200047e0806703f21bfc9ad935f20ea0e0a033d33d0d9606fa000c0b300ce224c03380491e8a02cc063923900ce012404980f30f3200042d280c5043201e2063c0490166019c06382890b4a031410c80cf00f207d40c5818703ee054203cc1970b4a0f2409e80790056215c25e40cf8512065c2d280cf0312062c0fa83c8819f01e4423409b8b4200d2033c0b300ce033c0248799271d019e05991ff00d2019c06380cf009202cc04d81ed142602760fa86af07721cbc12f863d1496027428990711f3a1c8c1ca871b02160b9a04dc0c100cf031c0678049016603745968ae316c22c5489a843f0b1e03bc0fa81ed1426019c4c1809b1de1019e02b8bef056a37641f683e91cfa019c75240ef965a2c542c7852516c245742a481ed142620945f7883113062e2206ec0dd0d96) (ReplayFast.packedGroup 6 0x127c288829709960dd4114402b8d8e2a7a012c6cf01262a7a00fc3bb13f1006e5f78aa50dd21afc5534013a0a22712006c0c318d9001692d8f3a8003001405a8000800b0014399800d00020d3484e9235046a00243b7802509a1003600680010022001400f8013024e04cc3bc873323ce00040028733001a004400f8013026e0d34103801a802700040088005002600241a683b5077600ac39981990709006e006800100220014009801f024e04cc0f08779026e00241de810f007e1ccc1a681af091a074c17984071c860d3400683b507760c3400d402b80020044002801307760d341b880e10e660ed40de826728d60174026881b23c5004e0008009000a00041a680131a4e00ac31d834d046a0ed404a402b800200143998013005600bc1a681af21020dbc332402f80020d34002802b2406004c132863b0e66349c977857f005e0ef44b4813e805f0ef44cd402b80020024000834d00260dc41218235000a18ec399802b09a202bc9cd402b800a1ccc000834d004b0ed410e8386802700040098025000a0d34901812702661de4399834d04ca02bc340402580020024000834d076a00143998025070a0f8406587330d221a12012c001069a00441dd8371076a0014a358f17009a087400883bb076a0034518833d0a4211bc50c4013801a0004008801e800b00041de800500020dbc0028001004a004c008802b005e04cc9d5402f940e4df4331402b8776509c1da800900221e44503820d0cc6155c96c802b045a0e6c18e893312ce25144b08903125e10fc1e5809101ca4d8463a402b93aa27b44f1822f0b2e05d2009c001004a0014009812711f5004e442810f00120eec0088a070cc640342d6802f03f609640ff8285007a25544b3810d128900160128001069a0dc411a8243005600141dd80130f3222249c74013805600140128001069a0dc411a824311120eec00993551161004e0128001069a004410d800906e208d412183bb076a210447d804b0e2200c49ac833d00260e0415a81ef047a0282018cbef06150016015800107760014018832900020044106938d0da208b2018c3bb002200be10686cb045500162d68001069a00941b88243046a0ed400483bb0022001432e8425005e21ac0cc8382805f036c19e80fd178e21b4458402b805e0004015834d06e2004440f402f80020094004802b0b520d341b88243046a0ed400886e7010d00ae0008025005e44442d5834d06e208d41da80090776004406d802b10d603ac13e9361070500ae06d833d043603ac015827d25da031c455402f869a00cc1b8402580020eec0068037161a00040048b5d164a00bc018810f007e00941da846f0072163c56d40398a4a043c2a48825038a3c4401c85cf01b100fe0068b5d164a2c340868b46806300340008011146200bc004834d076a0dc401880e10da206dc579851103cd00de01780010012009400883b50f2204dc1dd803101ce4af44024031801a28c44f589a316ba2c942378b47063a40640f58ce4805f00041dd804e80573a2414a8c12804b0044006801f93d60e6c4ae401b93462aec59d81d1013206446c04007a2d21532000c001077e006c0128f45004a007c000800d0036029c003875f0056169431d832d00ea197a015c5a50c761ccc04d9161213a08cc40f81630ec200ba012c00d0036029c003875f003e18ec281800126420094249909d246a4c1c11982410f3222248228f6b085e4bcc76b8bd324fa47342018825288245ec41c857727210096003801b014e4c8400f8503000206fc01292f30b1e149401587810d5e09449c880cd03f2023c285809f0c56132c26785cf09121034222402b800e4c84281801f037e0094979858f260e023c00680070ebe18ec000865f081a427412093970e421ccc023848d27220e1c2ee910d07860462012c00d0036029c003875f0c7600042d3915f1242222482282c510c1007e006801b014e001c3af801f0b4a03140798219079202dc059401f800e4cfc2818001001a1d7c990803125e6163c0128697003e476c4dd840d02360344111870b03650096012801b000205ec01280070a064c8401892f300020edc0039307267e1c9421f802b208a105493e8041105613cc433811524260c848bd402b8b1e006c00080070a220454983933f0e4a4e941c18df10d6e45ec9098869106e4c0c9c8807d12790096003803125e64cfc2819321087e00343af8001037e1a4c00f9397081a0094983872f0056038c82240258d26163c0124031801a006c05380070ebe000403893971111009636b8525087e1c947b68ef1008220ac41285e50a0220544338f111062121c035915b230a15ba00fc81d0cbd006e00083bf000200540038031003e4c8447080cf00a24bcc00d8733092648d431d9307081a175c39092a91de1006e018801f00a216a400380cf0a064c847e0815711c2000416c933f087e02ec3978341076e00fc00d802500521904119835700de49e40a2845708fe201c76a8e0b19f2068494e84ff06ce365c0448037190500fe00380312642140c0678051267e02ec1a0872f0b523f04000826b007e00ac03a40bba5e623840d8930680a300c40008051006200049cb8007000202ec1a0872f006209ac01f84230856012a05dc031000202ec0128233109102ee000803100da001c7e093ad0c2a03441db8087810e)))) (q (q (ReplayFast.packedGroup 6 0x1d0a04cc0d90e1e4ed404c872b0e5e0154396803100124c9402d804b012a032403940998e1e4eb4330865f276a0364004809902ba02da06cc03316ea1be437d84e70ef9035e004804c81ab004402640d3836a00c440c85ae80bb1fa441c819100ba1e22068c361009502b603680ad0ab5006e1c983970035033e0a680311ce102968c980a48193174478385290e4a10fc2c98b56818f1b1c03c40c58012016a061c09714e102ee11c8038817325b40f589e880f7073c03c4053a5a2080c598400b924201ec0648053084a04d462b800a816f129c1e040b58012024a059c43f1da902be0008984815700048e040a5814a212a054c01f0d61029e00084b6813f000495c409b8002477204bc00122c901f6000925280e700049574061800249c202dc001256500ee03c8361002201cc4f84027804e2924000803a804f00444e38001004d00ee1c78a7e804f0e4c53f401d87962da200cc91f004a17cc15b87110b8e1c3c0539065016a006497283b9076200740188cf10172126c01988910cc500762f98749056e1c449ee80ab014e00641dc82e106320be43578c5b03563a9c0ab8d031e8a171c9f5870f0012419439c860d0b66010c01383bf0d6e015400e91fb0006392420081d5018a02dc03e8060803b3fec8e78369003a026c23182250076027c02d80d3040a02cc73b403b9b7608146294027856e1c440e193dc8033029c0558ea70be61d2435782b70e224f746818f450b8e4fac387800920ca1ce42d980bb05c2068462d83190032009c0618043015e00ec26080a8807718341e086b705b2473c02a84b123f6000c724840103aa02dc422876d018a01f42098097007633d2062c2a31935030e05d83b1014e17cc15b87110b8e1c3c83280310172197a05dc5f30156029c3a482b70e22171c83283d90ee603c40c240b78bd617a421e84e51dcd02d62f984e70d4902ae05585f3056e1c449ee8749075a051a042c0850b4e058a055c2b70e2207049ee40a78002029c05580090d3a17cc15b87110b8e4f7457783dd01960094577837d03ea0cc2059c1df09c215a446c92a6814f002405383070d8e50d2057c4bf086902ae2f98748814f17cc05387970b8d029e2f982b70e921c449ee8d032686009405383ad0749029e0fa800901960f640d08027095202441e040a5803e23ba050cae1087e2caa04fcc7d190219d462f409b9c663b3c33a8ebe8133224401c4095a55e475c245916281130d1c0b940138002004a018c08900220d8400d803107760e4c18240898f320222048c04100710226044808f84da00e2044c0312445021e00091d680631e6401840818c7a0eeca12803880e70e4c00d403196ea1e2c0188f692685007e00f8081076e0ee40394081892e0b6a00fc3b50071006e04080011252291400f8a9f077627e49bc801b046a1e2a00dc0010776006c05880890852021a044c0b101120dc4093874d16e9022631e83531221006e0048aa9076a2a0c1de898502e227e4121836f06d61b44545812100362a540c892a5152614e425a408780020eec05e89f8803f000452286cf003d02060ab8024805f006c54a4025805e009203ec0d301aa3702005d1af014a46d4005407980020c1a037c995087e263200ec029003a092a035c001151a0e3c1c98a5d00222772030c84d0f6607c2020c011004a01d411c8665268a509431880790f160efc136801100de162c00a92d9081a0b6402a803f00fa012c206804d087e1c94349858b0a4a3bc42a380410b9e20ac279881510ce18ac243806102fe01ac684407d9e962c5453d8b2d06920842037c015284a18c411c80790cca4d14008806f00fa015401f86930096163c58a407d802a08e43c58079268a1994a12863100de4b6400880151322015401f804b087e163c58a86d31dcd01be00a92d9002201bc00a8055007e1a4c58a8a7b01562cb203ac2390cca4d1400a92d9081a5094318807904da004416c85a9226201bc02a803f0d26012c7a58b15010229ea037c01500223b7c037803e80e3163c5c4406f80aa10fc025406b834e29e2032d15d14f50156000906300aa00444f6405f994e072202ec2b100be16f202ac00102d90146000845a805f0044017404d8002471a025c00114c60e3c54940478b66181201fc03f14a60004032403f80022a1c008839313a900f601f803d14a100fe000838f150900f60008011139a0e4c5424039800246fa018c6f9007a18f401885171e021dca018c03d21961e2c02a83fb09ce1e7c01c863d1dae417428d852f224a03c401f8031041e1dac37b8103008e00b40c2923a808f1cfc9964031800200f486583fb09ce18f43c5879f1dae14bc01c9125007e3d6c34280310e6e00f43c58047046208d48df4047807a18f4865878b09ce1e7c76b852f0072449401f873107f6146c07b80f120ba00343b588b70206231c5e38ee5121100fe38d821302121daa01ed1cf1ff61022018c0310e921be401cc7590df500de004872f237d00c68c980308067000400491be806349fc3a4402f80024bd2015cf1104a5009600092548037006c5f78a9e8037082c00d8aa7004a0a2c554898500562a6c24f840315460edc00a8193152607ac2eb817904f2162c1548a90804b0ee401283bf0d61009600d8aa70356003c01289f88057006c5538297005e27e41dc86b10049006e00d802a805f) (q (ReplayFast.packedGroup 6 0x1c5c32580c50aba1ee409582bc818b1b3c5158a1d261a2232001c0c3012e0ae400c9243000611e49288742818702cc00486c5018301bc4fa40b384da00ca058c349068e2a0a056c4930ef61adc387864b0521028e00d89ba803300c402880a1015a006480d83b70cfa0cbc1d2401980620144056817b0286015431983bf00123d14051801900ae296457482c7131e2a2c2948aad068e21cc0c883c50fda0e9a056c79900620712055c6c100a1028e01886cd00a102863608096813b1b34043409780022a9400d838f13de004453c408d80f201a4044c6cb00dd0216297805680ff173c03bc27b00ad01d622b87cb080501ce2e3805680e30efc02886cf00df000490c406ba06a4fe2033c58f007d01460288011018501765f7805680b3169c056405780e6004400d89e48093106401f404386ee15b201ec3bb011d00de8258f0515fd000e0028009000600dc52c803d14e200c43648078807b000c00480a3006f000c01b800500121c3c01e8009020a00c4004803900120104034403d8d6a406c24c877d0071000e0018037009202c42068005003200f4018872d24561cac02a80d700ae0efc1db8043023615344128059155a1b24560405980ba02aa02bc03d0006001401881ec809300140018031007a00cc11c81ec808726544d5898f00de25dc4c6403d804a0014001803700322dd401e8f1f219500f639680d1000600dc5ba84890e1e1adc002872b00aa035c00c8043062e00f43a44043806e000c5ba8499000a231401b800316ea122400280190e56015406b862b007b173c01e8071007d00f6419883b209602aa001c00500061e6400280190e5a1cac01b870f0d6a4fac39786b70ef600f4915805501ae010c1b4842d087e38bc7b78ec30ce6209439380490d9a2a2a001ca1b009e1cb406b872b00aa010c001803d000a015c02c843f00120efc007811b19fa02141418ec10832025a02cc58f2519012654f8089164900de397872b00aa00dc04e800500321cb491580d700920164007811b22ca010c00c8419098a1b0441287271549016601b81b68093002453b4037806e00140188045801201e201bc6cb006e1afc3978009154a29e451c8041072227ba01bc0cf000b011400280370b660164395805501ca1cbc396871d0e1e2a44549802f0a4a18dc35f8aa7003e2a0c1a48e79081a197c3608a9e806f00dc3978045151601243648aa680931cbc54586cd153e1c3ca1280d9244501161c78058807b1cb4004804a800b0164395805501ca1cbc396871d245600140228b0115d200f406686c3165603640334045800a1cac02a80e50e5e1c740228a9115362a5454585d100922a1a022c005008a01ac3668aea80d71cac02a80450c66193c0358059068e01d2022c06b000a03940228b03161a2b9c39580550e5a1c74567847d019223242448b751625011603580050e56015403b8b3b007e2bac27b843f12d61a4c59f80d9008901de02c806b0ba20d1c002872d24561cac02a80e50e3a01fc046863715f22b840508076811b1744146815b071501fe035872b00aa030401f406b80b20014396922b0e560154072871d00d62bb403f86330c6e2d1c5a680d90b52262c56b851904aa02ca03fc347269239e2002c72d00b21cac02a80e50e5e1c74002807f018a02345a386c1169903169158b01019a00f2046c72b00aa001403f809d011a1cbc54f86c115490276319863716b1023602c834700fe1cb4915872b00aa4aac416808d051a2c0c8b78b3a811b010c03fc005007e011639685a92456016401b872b00aa0394397871d0e1e011404686610cbe4eec03f80d5081a445c2a38825105a20c404e80c51526238c59540c5887e3e5c76f8e370ba219a49558a94813b2c8c54d8b3701c62d32022d22b0d2601145918a9b169a10fc1a38752808b027427e86bf1626011459e408d96ca2d3c5538b2d167e18dc1a3828c800b1cac02a872d000a023406c8b2d167e2b8c5a780c18e1e4f7c064408d811a1cb491580590e560154072872f0e3a1c3c35b85a900861ad43bd848927d6033421f80c51c6e3b8454d80c1168d03365498b25068e076a062c43f01923e0c71b8b3b152a03063398419068e39e2046c0590e560154397872d00d62c045488b03161a0d1c3198075851a010a002c72d00b21cac02a80e50e5e01d40358b0115222c0c1a38005161a18cc1468ace800b01ac5808b030ba21ba42d48acf08fa262c27e8edd000a3b5203ac72d0012012c03a80e50e560154062808d0d96289203ac6c7006e030403a8b4681831cac02a86c701822cec01f90cb0d26039a060c72b00aa0394046c5d1018200fa02cc009011a01e402c80370e1e509406640e7881a05a2066c08d001201a2046c00901ce02340668a70811b002404680e78012297c01b80e50e1e50945388a6f0e560154004870f284a29c4319872d14c614943978a450e3a1e3c526834b03ae010a017c02f15490396396913081c718dc49640e18072037e1dd801101be18f478082a481bf000407f40dd8b52252c2d740db8cd60a82066c00901b2481a05bc0db019a1bec189874481331bec05b80310132036c1a786f881b713ac3a140b7816e0cac21280d909ea2ecc353936b098e133428a90de816f109401880b7098e133428a8c610aba490c7d740b78012109404c80d9006202941e09243285e) (ReplayFast.packedGroup 5 0x10405785dd0e4220fc4508741107a20a4292801d00ce152200ec007003a2b041dc83b500c901060048081011a00fe31e8003006244c42d480e10022197c041884101aa103403a805b008200fc04840418062000c049807b008201ca01fc0a3008e3e2c01f8efa8123028c0238edc80fb001c03cc3bb00f1001e3748007077e0ef404640078d96001c03786e9006a00440664007800e01a61dd8034800f01a400383610185001e3638051076e0d8435f8097012a01742938001013e01f40148171268a432c08d8055081a001a034c3610d8e01440488068817b068402b40a580a2000c00480c6808b000c0224089949a000497b40698006002406240238772032c000808900460e3c01880d08047000406489f9017a02b406583610002022406480bf130a2a6c0f58003155200e40688a910106499c29c8023005e01a435580a500ad03464fc86cf00a103261c780ca8113022406480ca8113022406540cd80360e02065c3b5006902b600a80ad0196001402840cb8196168c01240cb97a200944a384230252032c44881370071032e01285a302021982064c36100f1031603c80c38d92021a00fc01f010d02de00089f88167006c4f98011013d02be51f86cb16d102b6220802480e7182403940ab810a156a051d1f70b3a2d4a03dc07b16e900fe233803e8133166401f40578b9a015a049c49f00ad01ee251805680d3067c02b40418a7a015a005c5a7001500d601a80790d8e01443648a5900d201040514035800629f403d8093011e27d436786d100a22964018805b015600d41f88098806b00fc02d858b24da164c01a8a6280f7025c056807a812725ec04983bf00d1024e04980510d9e003c4fa40938006024c4bd40ad8d8a023c4fa40ab8b9e17542eb805704f6298a054c003012502660008a44812b0d84026403382363e42014c38f015d007e00889da803307ac4ba400d935a36fc28340058d9e0302001c0050002000a002c6f90002003400292cb092609bc88b8d25016d001600680ad012e0edc00c8005013202aa006c0190052032c96583d90e5a1d24301801f001900a601486fb0a9603dc3b940298066025407b8028812b025c403801909260154004877324e643e46b88743000a0bec02b848b010d00ce00c880709260024078877324e643e43a1919700aa00146b882fb012900a615680328007030c04b80d90166000c05481c4800702cc0618097000606b40e6870f0d6e1ad406280291e3a45dc14d40c580320b3c7b992510e91000e061809700660dec24c89250166030c04b837b09120ae402b80d900a2006400484f31e3e0f04001872d024611e43a182990b9e))) (q (ReplayFast.packedGroup 4 0x2094017804b1e2238ec03b40238776005a00cc0150165005e007800d002a000c02886c1012e1b3c50e8a3f261a28ac024801708060154319871f0032008c2f68e79143e148c03b80570b9e063c000839f13ee27e403581ca80470d2c05b40198e3e149c2ea910d1cf24a5c41283a10055005e24492810125003e3cc8016801b005c3cc801500060144367800d143a28fc9868a01145601240118a1f0a4a3db42eb882500023c4441889f900864062006c001001e00541db8ab1004e0264541800300a20124561817100be1b0404b800d00fe0fc200bc00300fa013a00ac007008900361db8ab315862ac401381eb006601a2001c01500020104001805d012e1b140374003802e008c01b800307be05c402080b1003200c401f897d0c7a290402a80e10cc2197c06a822316ea00b406d840d001a12246cc889b10763aac04d403f812e482c362803e808300dc06f8034807f28745008a2b011625d201bc0070075005600a80168033006400ec3bd006900661df83610152023200bc01d012e1b1401b803f002e023c0604017800602d400083bb13f2287450f8a2b147e006400b403f803a025c362800700fa28ea01bc01d012e1b14003803100f228ea00ec007010200fc596805d008202bc2ee863d0d6a122401b8007010200fc58a8b2d00ba) (q (ReplayFast.packedGroup 3 0x294008804b013e00041cf8171001e001c2698028801f0004052839f02e2004404f80510026000c042802525ae04a405e80a500220144007809c8027000c056804b00b6406444d87eb0d9a00d404393d9031e0052008c003015a00040298025003600441da8137014e27cc4e48013002e021405593190b1602e43bb89e8802f000c05689e309a625b200ac003010a015c007c0930141001e2948a7d149a25ec52285dd0041000e0038003001a00f401d400d80360034368801e801b006c4dc80110181000e01180350032005c006839f002a00040b8800f00060144360809700b6013403083bf009200a49e58063225e) (ReplayFast.packedGroup 2 0x18001000a00240038025058a0162004c001000e000c00580cf000f00141dd8005007a03140028001000602b4a1f83bb00da508c05d80dc800b001c00480048017002c01240078002000c00680ad011a034c01c4005877a0042000c001003a01c4000c0a5002201440008089076e0012000c003015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37055 : (runProg 6 (evenMask 217) (s37055,get4 s37055 0) p37055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h69 h75 h79 h94 h96 h100 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s37055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z808 u79 79) u96 96),(R (R Z5233 u60 60) u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),(R Z6867 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,(R Z7520 u116 116),Z2444,Z2444⟩⟩,⟨⟨(R Z190 u100 100),Z3833,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z977,Z5425,Z977,Z977⟩,⟨Z1837,(R Z7015 u119 119),Z1837,Z1837⟩,⟨(R (R Z2660 u116 116) u119 119),Z7719,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z398 1),Z4748,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R (R Z5759 u60 60) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2049,Z7159,Z2049,Z2049⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z7852 u116 116) u119 119),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z587,Z4960,Z587,Z587⟩,⟨Z1385,Z6735,Z1385,Z1385⟩,⟨(R Z2237 u75 75),Z7337,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z5286,Z859,Z859⟩,⟨Z1744,Z6888,Z1744,Z1744⟩,⟨Z2487,Z7582,Z2487,Z2487⟩⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,⟨Z1002,Z5498,Z1002,Z1002⟩,⟨Z1909,(R Z7044 u75 75),Z1909,Z1909⟩,⟨(R Z2687 u60 60),Z7779,(R Z2687 u60 60),(R Z2687 u60 60)⟩⟩,⟨⟨Z464,Z4792,Z464,Z464⟩,⟨Z1195,Z5799,Z1195,Z1195⟩,⟨(R Z2082 u100 100),(R (R Z7200 u75 75) u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5044,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1459,(R Z6761 u75 75),Z1459,Z1459⟩,⟨Z2269,Z7388,Z2269,Z2269⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z5320,Z909,Z909⟩,⟨Z1777,(R Z6913 u75 75),Z1777,Z1777⟩,⟨(R u121 Z2542 121),(R Z7621 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4306 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1053,(R (R Z5584 u60 60) u124 124),Z1053,Z1053⟩,⟨Z1954,Z7075,Z1954,Z1954⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7801 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z489,Z4869,Z489,Z489⟩,⟨(R Z1233 u96 96),Z5836,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2136,(R Z7261 u75 75),Z2136,Z2136⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u94 Z684 94),Z5098,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6802,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2334,(R Z7442 u116 116),Z2334,Z2334⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z5381,Z952,Z952⟩,⟨Z1821,Z6965,Z1821,Z1821⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7672 u119 119),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4646,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u54 Z1086 54),(R (R (R Z5703 u60 60) u100 100) u124 124),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1995 7),Z7122,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z7829 u119 119),Z2848,Z2848⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4896 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1288,(R (R Z5866 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2189,(R Z7287 u75 75),Z2189,Z2189⟩,Z3352⟩,⟨⟨(R u7 Z725 7),Z5160,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6849,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2417,(R Z7477 u116 116),Z2417,Z2417⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5253 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z6873 u119 119),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u79 79),(R Z7545 u119 119),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),Z5458,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1871,Z7022,Z1871,Z1871⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7728 u116 116),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4766 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),Z5774,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,(R Z7165 u116 116),Z2055,Z2055⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z4977 u60 60) u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1391 u75 75) u92 92),Z6741,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2241 u75 75),(R Z7351 u116 116),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,Z5295,Z887,Z887⟩,⟨Z1757,Z6893,Z1757,Z1757⟩,⟨(R (R Z2503 u110 110) u128 128),Z7598,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R Z296 u69 69),Z3986,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1019 u116 116),(R (R Z5508 u60 60) u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1920 u69 69),(R Z7049 u75 75),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2692 u60 60),Z7783,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z470,(R (R Z4811 u60 60) u124 124),Z470,Z470⟩,⟨Z1201,(R (R Z5809 u60 60) u124 124),Z1201,Z1201⟩,⟨(R u57 Z2095 57),(R Z7211 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5052 u60 60) u124 124),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6775,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7394 u119 119),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3755,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z914,Z5333,Z914,Z914⟩,⟨Z1790,Z6925,Z1790,Z1790⟩,⟨(R u121 Z2550 121),(R Z7630 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4322 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,(R Z5659 u100 100),Z1062,Z1062⟩,⟨(R Z1973 u118 118),Z7088,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7810 u116 116),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z499,Z4876,Z499,Z499⟩,⟨(R u57 Z1242 57),Z5842,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7266 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u94 Z692 94),(R (R Z5113 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 Z1556 32),Z6809,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7459 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3517⟩⟩,⟨⟨⟨Z156,Z3791,Z156,Z156⟩,⟨Z964,(R (R Z5401 u60 60) u124 124),Z964,Z964⟩,⟨Z1825,Z6976,Z1825,Z1825⟩,⟨Z2617,(R Z7677 u119 119),Z2617,Z2617⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4702 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1107 94),(R (R Z5723 u60 60) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2010 71),Z7139,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z7833,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z556 28),Z4906,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5872 u60 60) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z7294,Z2207,Z2207⟩,Z3359⟩,⟨⟨(R u32 Z772 32),(R (R Z5176 u60 60) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6854 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2424,(R Z7484 u116 116),Z2424,Z2424⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5262,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,Z6878,Z1717,Z1717⟩,⟨Z2461,Z7552,Z2461,Z2461⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨(R u28 Z985 28),(R (R Z5471 u60 60) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1895,Z7027,Z1895,Z1895⟩,⟨Z2670,Z7770,Z2670,Z2670⟩⟩,⟨⟨Z452,Z4775,Z452,Z452⟩,⟨(R u71 Z1161 71),(R (R Z5781 u60 60) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,(R Z7173 u75 75),Z2070,Z2070⟩,(R u121 Z2956 121)⟩,⟨⟨Z609,Z5013,Z609,Z609⟩,⟨(R u28 Z1396 28),(R Z6746 u116 116),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2246,Z7367,Z2246,Z2246⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,(R (R Z5301 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1761 u100 100),Z6897,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2507,Z7606,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z304 7),Z4082,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R (R Z5549 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1924,Z7060,Z1924,Z1924⟩,⟨Z2735,(R Z7789 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z479,Z4825,Z479,Z479⟩,⟨Z1215,(R (R Z5816 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u121 Z2117 121),(R Z7227 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z657,Z5062,Z657,Z657⟩,⟨Z1485,Z6785,Z1485,Z1485⟩,⟨(R (R Z2294 u100 100) u124 124),Z7417,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,(R Z5354 u100 100),Z940,Z940⟩,⟨Z1808,Z6937,Z1808,Z1808⟩,⟨(R u54 Z2566 54),Z7652,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4506 u60 60) u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1072 u69 69),(R (R (R Z5678 u60 60) u100 100) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1977,Z7096,Z1977,Z1977⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7821 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z517,Z4883,Z517,Z517⟩,⟨(R u121 Z1270 121),Z5851,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,(R Z7274 u75 75),Z2164,Z2164⟩,Z3319⟩,⟨⟨(R u7 Z710 7),(R Z5133 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1566,Z6823,Z1566,Z1566⟩,⟨Z2402,Z7468,Z2402,Z2402⟩,Z3524⟩⟩,⟨⟨⟨Z164,Z3800,Z164,Z164⟩,⟨Z969,(R (R Z5406 u60 60) u124 124),Z969,Z969⟩,⟨Z1829,(R Z6990 u116 116),Z1829,Z1829⟩,⟨Z2623,Z7701,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4730 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,Z5740,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z7146,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,(R (R Z7842 u116 116) u119 119),Z2888,Z2888⟩⟩,⟨⟨Z561,Z4931,Z561,Z561⟩,⟨(R (R Z1338 u92 92) u122 122),Z6718,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2216,Z7299,Z2216,Z2216⟩,Z3376⟩,⟨⟨Z780,(R (R Z5190 u60 60) u124 124),Z780,Z780⟩,⟨Z1659,Z6858,Z1659,Z1659⟩,⟨Z2429,Z7495,Z2429,Z2429⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5271,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,(R Z6884 u75 75),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),Z7561,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z272,Z3881,Z272,Z272⟩,⟨Z989,Z5490,Z989,Z989⟩,⟨Z1900,(R Z7033 u119 119),Z1900,Z1900⟩,⟨Z2678,(R Z7775 u119 119),Z2678,Z2678⟩⟩,⟨⟨Z458,Z4781,Z458,Z458⟩,⟨(R u71 Z1172 71),Z5790,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u100 100),(R Z7185 u75 75),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2963 121)⟩,⟨⟨Z625,Z5036,Z625,Z625⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z6757 u75 75),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2253,Z7383,Z2253,Z2253⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z903,(R (R Z5308 u60 60) u124 124),Z903,Z903⟩,⟨Z1765,(R Z6903 u75 75),Z1765,Z1765⟩,⟨(R u57 Z2521 57),Z7615,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4246 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1047,Z5574,Z1047,Z1047⟩,⟨Z1931,(R Z7066 u116 116),Z1931,Z1931⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z7796 u116 116) u119 119),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z484,Z4861,Z484,Z484⟩,⟨Z1227,Z5825,Z1227,Z1227⟩,⟨(R u121 Z2125 121),(R Z7244 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3211⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5071 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6789,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7430,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3764,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,(R (R Z5371 u60 60) u124 124),Z945,Z945⟩,⟨(R Z1816 u100 100),Z6942,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u54 Z2579 54),(R Z7659 u119 119),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4615 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,(R Z5695 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z7111,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,(R Z7825 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z547,Z4889,Z547,Z547⟩,⟨(R u121 Z1277 121),(R (R Z5858 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7278 u75 75),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3326⟩,⟨⟨(R u7 Z719 7),Z5145,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1594,Z6835,Z1594,Z1594⟩,⟨Z2411,(R Z7473 u119 119),Z2411,Z2411⟩,Z3547⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,⟨Z973,(R (R Z5413 u60 60) u124 124),Z973,Z973⟩,⟨Z1833,Z7005,Z1833,Z1833⟩,⟨Z2637,Z7706,Z2637,Z2637⟩⟩,⟨⟨Z386,Z4737,Z386,Z386⟩,⟨Z1129,(R (R Z5748 u60 60) u124 124),Z1129,Z1129⟩,⟨Z2042,Z7154,Z2042,Z2042⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R Z7846 u116 116),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u28 Z565 28),Z4945,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),(R Z6729 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2223,Z7314,Z2223,Z2223⟩,Z3384⟩,⟨⟨Z802,(R (R Z5220 u60 60) u124 124),Z802,Z802⟩,⟨(R u65 Z1689 65),Z6863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,Z7506,Z2435,Z2435⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z809 u79 79) u96 96),Z5234,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),Z6869,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u79 79),Z7531,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R Z191 u100 100),Z3835,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u28 Z978 28),(R (R Z5429 u60 60) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1838,Z7018,Z1838,Z1838⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7721 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4749 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R (R Z5766 u60 60) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z7161 u116 116),Z2052,Z2052⟩,(R u57 Z2939 57)⟩,⟨⟨Z590,Z4962,Z590,Z590⟩,⟨(R (R Z1388 u75 75) u92 92),Z6737,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2238 u75 75),Z7339,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z5289,Z864,Z864⟩,⟨Z1746,Z6889,Z1746,Z1746⟩,⟨Z2489,Z7584,Z2489,Z2489⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨Z1008,(R (R Z5501 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1911,(R Z7045 u75 75),Z1911,Z1911⟩,⟨Z2689,(R Z7780 u116 116),Z2689,Z2689⟩⟩,⟨⟨Z465,(R (R Z4797 u60 60) u124 124),Z465,Z465⟩,⟨(R u32 Z1197 32),(R (R Z5800 u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2083,(R Z7203 u75 75),Z2083,Z2083⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5045 u60 60) u124 124),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1461,(R (R Z6762 u75 75) u116 116),Z1461,Z1461⟩,⟨Z2272,(R Z7391 u119 119),Z2272,Z2272⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,Z5321,Z910,Z910⟩,⟨Z1782,Z6919,Z1782,Z1782⟩,⟨(R u121 Z2544 121),(R Z7622 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4307 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,(R (R Z5586 u60 60) u124 124),Z1054,Z1054⟩,⟨Z1957,Z7076,Z1957,Z1957⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7802 u119 119),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z490,Z4870,Z490,Z490⟩,⟨(R Z1234 u96 96),(R (R Z5837 u60 60) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2145,(R Z7262 u75 75),Z2145,Z2145⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u94 Z686 94),(R (R Z5100 u60 60) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1553,Z6803,Z1553,Z1553⟩,⟨Z2336,Z7453,Z2336,Z2336⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R (R Z5388 u60 60) u124 124),Z954,Z954⟩,⟨Z1822,Z6967,Z1822,Z1822⟩,⟨(R (R Z2611 u118 118) u122 122),Z7673,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4666 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,(R (R (R Z5705 u60 60) u100 100) u124 124),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z7124,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2849,(R Z7830 u116 116),Z2849,Z2849⟩⟩,⟨⟨Z553,(R (R Z4899 u60 60) u124 124),Z553,Z553⟩,⟨(R u28 Z1290 28),(R (R Z5868 u60 60) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2194,(R (R Z7288 u75 75) u116 116),Z2194,Z2194⟩,Z3353⟩,⟨⟨Z758,(R (R Z5163 u60 60) u124 124),Z758,Z758⟩,⟨(R (R Z1604 u79 79) u96 96),Z6850,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2418,(R Z7478 u119 119),Z2418,Z2418⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5254 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z6874,Z1706,Z1706⟩,⟨(R Z2453 u79 79),Z7548,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R (R Z5462 u60 60) u124 124),Z982,Z982⟩,⟨Z1879,Z7023,Z1879,Z1879⟩,⟨(R Z2665 u119 119),(R Z7729 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z431 65),Z4769,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),Z5776,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z7167,Z2058,Z2058⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z4995 u100 100),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1392 u75 75) u92 92),Z6742,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2242,Z7362,Z2242,Z2242⟩,Z3422⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z888,(R (R Z5296 u60 60) u124 124),Z888,Z888⟩,⟨Z1758,Z6894,Z1758,Z1758⟩,⟨(R (R Z2504 u110 110) u128 128),Z7599,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R Z297 u69 69),Z4010,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R (R Z5530 u60 60) u100 100) u124 124),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1921 u69 69),(R (R Z7051 u75 75) u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2719,(R Z7785 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z473,Z4816,Z473,Z473⟩,⟨Z1205,(R (R Z5812 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u57 Z2100 57),(R Z7220 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3055 121)⟩,⟨⟨Z652,(R (R Z5054 u60 60) u124 124),Z652,Z652⟩,⟨(R u94 Z1475 94),Z6780,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2291 u124 124),(R (R Z7397 u116 116) u119 119),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z5334,Z915,Z915⟩,⟨Z1791,Z6926,Z1791,Z1791⟩,⟨(R u121 Z2551 121),(R Z7631 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4362 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1064,(R Z5660 u100 100),Z1064,Z1064⟩,⟨(R (R Z1974 u110 110) u118 118),Z7089,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7812,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z500,Z4879,Z500,Z500⟩,⟨(R u57 Z1248 57),(R (R Z5845 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),(R Z7267 u75 75),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R u94 Z695 94),Z5114,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u32 Z1557 32),Z6812,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7460 u119 119),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3519⟩⟩,⟨⟨⟨Z161,Z3793,Z161,Z161⟩,⟨Z966,Z5403,Z966,Z966⟩,⟨Z1826,Z6985,Z1826,Z1826⟩,⟨Z2619,Z7682,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4703 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,(R (R Z5730 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z7141,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u54 Z2882 54),Z7837,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z557,Z4914,Z557,Z557⟩,⟨(R u94 Z1319 94),Z6713,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2210,Z7295,Z2210,Z2210⟩,Z3372⟩,⟨⟨(R u32 Z774 32),(R (R Z5181 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1614 32),(R Z6855 u119 119),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2425,(R Z7485 u119 119),Z2425,Z2425⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3653,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z5264,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,(R Z6879 u116 116),Z1720,Z1720⟩,⟨Z2463,Z7553,Z2463,Z2463⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z986,(R (R Z5479 u60 60) u124 124),Z986,Z986⟩,⟨Z1897,(R Z7030 u119 119),Z1897,Z1897⟩,⟨Z2672,Z7771,Z2672,Z2672⟩⟩,⟨⟨Z453,Z4776,Z453,Z453⟩,⟨(R u71 Z1163 71),(R (R Z5784 u60 60) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R Z7179 u75 75),Z2071,Z2071⟩,(R u121 Z2957 121)⟩,⟨⟨Z615,(R (R Z5019 u60 60) u124 124),Z615,Z615⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6749 u75 75),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2247,(R Z7375 u116 116),Z2247,Z2247⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5302,Z897,Z897⟩,⟨(R Z1762 u100 100),Z6898,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2509 57),Z7609,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4114 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R (R Z5557 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1925,Z7061,Z1925,Z1925⟩,⟨Z2764,Z7791,Z2764,Z2764⟩⟩,⟨⟨Z480,(R (R (R Z4847 u60 60) u100 100) u124 124),Z480,Z480⟩,⟨Z1220,Z5817,Z1220,Z1220⟩,⟨(R u121 Z2119 121),(R Z7232 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z663,Z5066,Z663,Z663⟩,⟨Z1487,Z6786,Z1487,Z1487⟩,⟨Z2295,Z7419,Z2295,Z2295⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,(R (R (R Z5361 u60 60) u100 100) u124 124),Z941,Z941⟩,⟨(R Z1813 u100 100),Z6938,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u54 Z2567 54),Z7654,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4582 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1073 u69 69),(R (R (R Z5685 u60 60) u100 100) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1981 7),Z7101,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,(R Z7822 u119 119),Z2826,Z2826⟩⟩,⟨⟨Z518,Z4885,Z518,Z518⟩,⟨(R u121 Z1271 121),(R (R Z5852 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,(R Z7275 u75 75),Z2166,Z2166⟩,Z3321⟩,⟨⟨(R u7 Z713 7),(R Z5135 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,Z6830,Z1579,Z1579⟩,⟨Z2403,Z7470,Z2403,Z2403⟩,Z3525⟩⟩,⟨⟨⟨Z165,Z3818,Z165,Z165⟩,⟨Z970,Z5407,Z970,Z970⟩,⟨Z1830,Z7001,Z1830,Z1830⟩,⟨Z2626,(R Z7703 u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z368 71),Z4733,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1116 94),(R (R Z5741 u60 60) u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2030,Z7148,Z2030,Z2030⟩,⟨(R u54 Z2891 54),Z7843,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u28 Z562 28),Z4934,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1341,Z6720,Z1341,Z1341⟩,⟨Z2217,Z7300,Z2217,Z2217⟩,Z3378⟩,⟨⟨Z795,(R (R Z5192 u60 60) u124 124),Z795,Z795⟩,⟨(R u1 Z1663 1),Z6859,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,(R Z7499 u116 116),Z2430,Z2430⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5274,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z6885,Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7562 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨(R u28 Z990 28),(R (R Z5492 u60 60) u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1902,(R (R Z7036 u116 116) u119 119),Z1902,Z1902⟩,⟨Z2679,Z7776,Z2679,Z2679⟩⟩,⟨⟨Z459,(R (R Z4782 u60 60) u124 124),Z459,Z459⟩,⟨Z1182,Z5793,Z1182,Z1182⟩,⟨(R Z2078 u100 100),(R Z7193 u75 75),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z632,Z5038,Z632,Z632⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z6758 u75 75),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2255,Z7384,Z2255,Z2255⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,(R (R Z5310 u60 60) u124 124),Z904,Z904⟩,⟨Z1768,(R Z6905 u75 75),Z1768,Z1768⟩,⟨(R u121 Z2535 121),Z7618,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4254,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1048,(R (R Z5575 u60 60) u124 124),Z1048,Z1048⟩,⟨(R u54 Z1934 54),Z7069,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7798,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z486,(R (R Z4866 u60 60) u124 124),Z486,Z486⟩,⟨(R Z1229 u96 96),(R (R Z5826 u60 60) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2126 121),(R Z7257 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3231⟩,⟨⟨Z679,(R (R Z5086 u60 60) u124 124),Z679,Z679⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6791 u116 116),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7436,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z5374,Z947,Z947⟩,⟨Z1817,Z6953,Z1817,Z1817⟩,⟨(R Z2584 u58 58),Z7661,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z4618,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,(R (R (R Z5696 u60 60) u100 100) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z7112,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,(R Z7826 u119 119),Z2836,Z2836⟩⟩,⟨⟨Z548,Z4891,Z548,Z548⟩,⟨(R u121 Z1279 121),(R (R Z5860 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7279 u75 75),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3328⟩,⟨⟨(R u7 Z720 7),(R (R Z5146 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1597,(R Z6837 u116 116),Z1597,Z1597⟩,⟨Z2412,Z7474,Z2412,Z2412⟩,Z3550⟩⟩,⟨⟨⟨Z184,Z3824,Z184,Z184⟩,⟨Z974,(R (R Z5415 u60 60) u124 124),Z974,Z974⟩,⟨Z1834,(R Z7007 u116 116),Z1834,Z1834⟩,⟨Z2638,Z7714,Z2638,Z2638⟩⟩,⟨⟨Z387,(R Z4739 u100 100),Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R Z5750 u60 60) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z7155,Z2044,Z2044⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R Z7849 u116 116),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4950 u60 60) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1350 28),(R Z6731 u75 75),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2226,Z7316,Z2226,Z2226⟩,Z3385⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5221,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z6864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z7515,Z2438,Z2438⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5247 u100 100),Z811,Z811⟩,⟨(R u65 Z1701 65),Z6870,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2450 u79 79),Z7533,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R Z192 u100 100),Z3837,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u28 Z979 28),(R Z5445 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1839,Z7019,Z1839,Z1839⟩,⟨(R (R Z2662 u116 116) u119 119),Z7723,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4750,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z5767,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,(R Z7162 u119 119),Z2053,Z2053⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z4964 u60 60) u124 124),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R Z1389 u92 92),Z6739,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2239 u75 75),Z7347,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R (R Z5290 u60 60) u124 124),Z875,Z875⟩,⟨Z1755,Z6890,Z1755,Z1755⟩,⟨Z2498,(R Z7586 u116 116),Z2498,Z2498⟩⟩,⟨⟨(R Z294 u69 69),Z3974,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1017 u92 92),(R (R Z5504 u60 60) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1914,(R Z7046 u75 75),Z1914,Z1914⟩,⟨(R Z2690 u60 60),(R Z7781 u119 119),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z467,Z4798,Z467,Z467⟩,⟨Z1198,(R (R Z5805 u60 60) u124 124),Z1198,Z1198⟩,⟨(R u57 Z2086 57),(R Z7204 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5046,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6764,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2275,Z7392,Z2275,Z2275⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z911,(R (R Z5325 u60 60) u124 124),Z911,Z911⟩,⟨Z1787,Z6923,Z1787,Z1787⟩,⟨(R u121 Z2547 121),Z7627,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4310,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,(R Z5656 u100 100),Z1056,Z1056⟩,⟨Z1963,Z7078,Z1963,Z1963⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7803,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z491,(R (R Z4874 u60 60) u124 124),Z491,Z491⟩,⟨Z1235,Z5840,Z1235,Z1235⟩,⟨Z2151,(R (R Z7263 u75 75) u116 116),Z2151,Z2151⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨Z689,Z5101,Z689,Z689⟩,⟨(R u32 Z1554 32),(R Z6804 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2339,Z7455,Z2339,Z2339⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R (R Z5395 u60 60) u124 124),Z958,Z958⟩,⟨Z1823,(R Z6969 u116 116),Z1823,Z1823⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7674,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4670,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R (R (R Z5707 u60 60) u100 100) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z7126 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,(R Z7831 u119 119),Z2850,Z2850⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4901 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1291 28),(R (R Z5869 u60 60) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2196,(R (R (R Z7292 u75 75) u116 116) u119 119),Z2196,Z2196⟩,Z3355⟩,⟨⟨(R u32 Z770 32),(R (R Z5170 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1605 u79 79),Z6851,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2420,Z7479,Z2420,Z2420⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R Z5255 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z6875,Z1712,Z1712⟩,⟨Z2454,Z7549,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,Z5466,Z983,Z983⟩,⟨Z1885,(R Z7025 u116 116),Z1885,Z1885⟩,⟨Z2667,(R (R Z7732 u116 116) u119 119),Z2667,Z2667⟩⟩,⟨⟨(R Z436 u75 75),Z4770,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u7 Z1149 7),(R (R Z5777 u60 60) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2059,(R Z7168 u116 116),Z2059,Z2059⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5000 u60 60) u100 100) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1393 u75 75),Z6743,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2243,Z7364,Z2243,Z2243⟩,Z3424⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z891,Z5299,Z891,Z891⟩,⟨(R Z1759 u100 100),Z6895,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2505 u128 128),(R Z7603 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4042 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5540 u60 60) u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1922 u69 69),Z7055,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u54 Z2722 54),Z7787,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z476,Z4822,Z476,Z476⟩,⟨Z1209,(R (R Z5814 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u121 Z2112 121),(R Z7221 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3056 121)⟩,⟨⟨Z653,(R (R Z5056 u60 60) u124 124),Z653,Z653⟩,⟨(R u94 Z1476 94),Z6782,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7405,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5338 u60 60) u124 124),Z917,Z917⟩,⟨Z1803,Z6928,Z1803,Z1803⟩,⟨Z2556,Z7636,Z2556,Z2556⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z4414 u60 60) u124 124),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1067,(R (R (R Z5661 u60 60) u100 100) u124 124),Z1067,Z1067⟩,⟨(R (R Z1975 u110 110) u118 118),Z7091,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7813 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z514,(R (R Z4881 u60 60) u124 124),Z514,Z514⟩,⟨(R u121 Z1265 121),(R (R Z5848 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7272 u75 75),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R Z700 u110 110),(R Z5129 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u32 Z1560 32),Z6814,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7462,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3521⟩⟩,⟨⟨⟨Z162,Z3795,Z162,Z162⟩,⟨Z967,Z5404,Z967,Z967⟩,⟨Z1827,Z6986,Z1827,Z1827⟩,⟨Z2620,(R Z7683 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4714 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1110 94),(R (R Z5736 u60 60) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2016 71),(R Z7143 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2884,(R Z7838 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4919 u60 60) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u94 Z1320 94),Z6715,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2212,Z7296,Z2212,Z2212⟩,Z3373⟩,⟨⟨(R u32 Z775 32),(R (R Z5185 u60 60) u124 124),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6856,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2426,(R (R Z7488 u116 116) u119 119),Z2426,Z2426⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z5265,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,(R Z6880 u119 119),Z1723,Z1723⟩,⟨Z2472,Z7557,Z2472,Z2472⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨(R u28 Z987 28),(R (R Z5486 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1898,Z7031,Z1898,Z1898⟩,⟨Z2673,Z7772,Z2673,Z2673⟩⟩,⟨⟨Z456,Z4777,Z456,Z456⟩,⟨(R u71 Z1167 71),(R (R Z5786 u60 60) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,(R Z7182 u75 75),Z2072,Z2072⟩,(R u121 Z2961 121)⟩,⟨⟨Z620,(R (R Z5027 u60 60) u124 124),Z620,Z620⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z6755 u75 75),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2249,Z7377,Z2249,Z2249⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R (R Z5305 u60 60) u124 124),Z899,Z899⟩,⟨Z1763,(R Z6899 u116 116),Z1763,Z1763⟩,⟨(R u57 Z2512 57),Z7612,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4177,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R (R Z5564 u60 60) u124 124),Z1044,Z1044⟩,⟨Z1928,Z7062,Z1928,Z1928⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7792 u116 116),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z481,Z4849,Z481,Z481⟩,⟨Z1221,Z5820,Z1221,Z1221⟩,⟨(R u121 Z2121 121),(R Z7234 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5067,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6787,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2310,(R Z7421 u116 116),Z2310,Z2310⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z942,Z5366,Z942,Z942⟩,⟨(R Z1814 u100 100),Z6939,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u54 Z2572 54),Z7656,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4590,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1074 u69 69),(R Z5690 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1984 7),Z7103,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,Z7823,Z2827,Z2827⟩⟩,⟨⟨Z519,(R (R Z4887 u60 60) u124 124),Z519,Z519⟩,⟨(R u121 Z1274 121),(R (R Z5855 u60 60) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,(R (R Z7276 u75 75) u116 116),Z2171,Z2171⟩,Z3322⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5136 u60 60) u100 100) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,Z6832,Z1590,Z1590⟩,⟨Z2404,Z7471,Z2404,Z2404⟩,Z3545⟩⟩,⟨⟨⟨Z166,Z3821,Z166,Z166⟩,⟨Z971,(R (R Z5410 u60 60) u124 124),Z971,Z971⟩,⟨Z1831,Z7002,Z1831,Z1831⟩,⟨Z2632,(R Z7704 u119 119),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z369 71),Z4734,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1119 94),(R (R Z5745 u60 60) u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2032,(R Z7150 u116 116),Z2032,Z2032⟩,⟨(R u54 Z2894 54),(R Z7844 u116 116),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4935 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1346 28),Z6725,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,Z7301,Z2220,Z2220⟩,Z3380⟩,⟨⟨Z797,(R (R Z5206 u60 60) u124 124),Z797,Z797⟩,⟨(R u1 Z1666 1),Z6860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z7504,Z2432,Z2432⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R (R Z5275 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z6886,Z1735,Z1735⟩,⟨(R (R Z2480 u46 46) u64 64),Z7572,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨Z997,Z5495,Z997,Z997⟩,⟨Z1903,(R Z7037 u75 75),Z1903,Z1903⟩,⟨Z2682,Z7777,Z2682,Z2682⟩⟩,⟨⟨Z461,Z4783,Z461,Z461⟩,⟨(R u32 Z1193 32),(R (R Z5794 u60 60) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2079 u100 100),(R Z7196 u75 75),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3018⟩,⟨⟨Z635,(R (R Z5040 u60 60) u124 124),Z635,Z635⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z6759 u75 75),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2257,(R Z7386 u116 116),Z2257,Z2257⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,Z5311,Z905,Z905⟩,⟨Z1770,(R Z6906 u75 75),Z1770,Z1770⟩,⟨(R u121 Z2538 121),Z7619,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4274,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,Z5576,Z1049,Z1049⟩,⟨Z1937,Z7073,Z1937,Z1937⟩,⟨(R (R Z2771 u119 119) u125 125),Z7799,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z487,Z4867,Z487,Z487⟩,⟨(R Z1230 u96 96),(R (R Z5833 u60 60) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2128 121),(R Z7258 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z680,Z5088,Z680,Z680⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6793,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7438,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,Z5375,Z948,Z948⟩,⟨Z1819,Z6960,Z1819,Z1819⟩,⟨Z2596,Z7667,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z341 7),Z4619,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,(R (R (R Z5700 u60 60) u100 100) u124 124),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z7114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,Z7827,Z2839,Z2839⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4892 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1280 121),(R (R Z5862 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7281 u75 75) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3341⟩,⟨⟨(R u7 Z722 7),Z5150,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6838 u119 119),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2413,Z7475,Z2413,Z2413⟩,Z3551⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,⟨(R u28 Z975 28),(R (R Z5417 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1835,Z7009,Z1835,Z1835⟩,⟨Z2655,(R Z7717 u119 119),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),Z4745,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R (R Z5752 u60 60) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,(R Z7156 u116 116),Z2047,Z2047⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),(R Z7850 u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨Z583,Z4951,Z583,Z583⟩,⟨Z1358,Z6732,Z1358,Z1358⟩,⟨Z2232,Z7326,Z2232,Z2232⟩,Z3386⟩,⟨⟨(R Z806 u79 79),Z5229,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1694 65),Z6865,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2439,Z7516,Z2439,Z2439⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5252 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z6872 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u79 79),(R Z7538 u119 119),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,(R (R (R Z5452 u60 60) u100 100) u124 124),Z980,Z980⟩,⟨Z1842,(R Z7020 u116 116),Z1842,Z1842⟩,⟨(R Z2663 u116 116),Z7727,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4761,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R (R Z5772 u60 60) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,Z7163,Z2054,Z2054⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4969,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R Z1390 u75 75) u92 92),Z6740,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2240 u75 75),Z7349,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,Z5292,Z885,Z885⟩,⟨Z1756,Z6892,Z1756,Z1756⟩,⟨(R (R Z2501 u110 110) u128 128),Z7597,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R Z295 u69 69),Z3979,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5506 u60 60) u124 124),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1919 u69 69),(R Z7047 u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2691 u60 60),Z7782,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z469,Z4803,Z469,Z469⟩,⟨(R u32 Z1200 32),Z5806,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2089 57),(R Z7209 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z650 u69 69),(R (R Z5049 u60 60) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6773,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2281,(R Z7393 u116 116),Z2281,Z2281⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z913,Z5330,Z913,Z913⟩,⟨Z1788,Z6924,Z1788,Z1788⟩,⟨(R u121 Z2548 121),(R Z7628 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4311,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,(R Z5657 u100 100),Z1058,Z1058⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7080 u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7808,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z492,Z4875,Z492,Z492⟩,⟨(R u57 Z1239 57),(R (R Z5841 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7265 u75 75),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u94 Z690 94),Z5108,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u32 Z1555 32),Z6807,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7457,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨Z961,Z5396,Z961,Z961⟩,⟨Z1824,Z6975,Z1824,Z1824⟩,⟨Z2613,(R Z7676 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4686 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1104 94),(R (R Z5715 u60 60) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2007 71),Z7137,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2851,(R (R Z7832 u116 116) u119 119),Z2851,Z2851⟩⟩,⟨⟨Z555,(R (R Z4903 u60 60) u124 124),Z555,Z555⟩,⟨(R u28 Z1302 28),(R (R Z5871 u60 60) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2198,Z7293,Z2198,Z2198⟩,Z3357⟩,⟨⟨Z771,Z5173,Z771,Z771⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6852,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2423,Z7483,Z2423,Z2423⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,(R Z6876 u116 116),Z1715,Z1715⟩,⟨Z2459,(R Z7551 u119 119),Z2459,Z2459⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u28 Z984 28),Z5467,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1894,(R Z7026 u119 119),Z1894,Z1894⟩,⟨Z2669,Z7769,Z2669,Z2669⟩⟩,⟨⟨Z440,Z4774,Z440,Z440⟩,⟨(R u71 Z1158 71),Z5778,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,(R Z7169 u119 119),Z2064,Z2064⟩,(R u121 Z2955 121)⟩,⟨⟨Z599,(R (R Z5010 u60 60) u124 124),Z599,Z599⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6744,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2244,Z7366,Z2244,Z2244⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z892,Z5300,Z892,Z892⟩,⟨(R Z1760 u100 100),Z6896,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7605,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4058,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5545,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1923 u69 69),Z7059,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u54 Z2729 54),Z7788,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z477,(R (R Z4824 u60 60) u124 124),Z477,Z477⟩,⟨Z1212,Z5815,Z1212,Z1212⟩,⟨(R u121 Z2115 121),(R Z7224 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z654,(R Z5061 u100 100),Z654,Z654⟩,⟨Z1484,Z6784,Z1484,Z1484⟩,⟨(R (R Z2293 u100 100) u124 124),Z7412,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z938,Z5339,Z938,Z938⟩,⟨Z1805,Z6933,Z1805,Z1805⟩,⟨Z2560,Z7637,Z2560,Z2560⟩⟩,⟨⟨Z334,(R Z4494 u100 100),Z334,Z334⟩,⟨(R Z1070 u69 69),(R (R (R Z5670 u60 60) u100 100) u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7092,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7816 u119 119),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z515,Z4882,Z515,Z515⟩,⟨(R u121 Z1268 121),(R (R Z5850 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7273 u75 75),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3318⟩,⟨⟨(R u7 Z707 7),(R Z5132 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1562 32),(R Z6816 u116 116),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2401,(R Z7466 u116 116),Z2401,Z2401⟩,Z3522⟩⟩,⟨⟨⟨Z163,Z3799,Z163,Z163⟩,⟨Z968,Z5405,Z968,Z968⟩,⟨Z1828,Z6988,Z1828,Z1828⟩,⟨Z2622,Z7699,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4722 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1113 94),Z5739,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2018 71),(R Z7144 u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,(R Z7839 u119 119),Z2885,Z2885⟩⟩,⟨⟨(R u28 Z560 28),Z4930,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u94 Z1331 94),Z6716,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2213,Z7298,Z2213,Z2213⟩,Z3375⟩,⟨⟨(R u32 Z777 32),(R (R Z5188 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6857,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2428,Z7490,Z2428,Z2428⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z5266 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z6881 u116 116),Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),Z7558,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R u28 Z988 28),Z5488,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1899,(R Z7032 u116 116),Z1899,Z1899⟩,⟨Z2676,(R Z7774 u116 116),Z2676,Z2676⟩⟩,⟨⟨Z457,Z4778,Z457,Z457⟩,⟨(R u71 Z1169 71),(R (R Z5788 u60 60) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,(R Z7184 u75 75),Z2076,Z2076⟩,(R u121 Z2962 121)⟩,⟨⟨Z621,(R (R Z5034 u60 60) u124 124),Z621,Z621⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6756 u75 75),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2251,Z7379,Z2251,Z2251⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z902,Z5307,Z902,Z902⟩,⟨(R Z1764 u100 100),(R Z6900 u119 119),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2518 57),Z7614,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4182 u60 60) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,(R (R Z5570 u60 60) u124 124),Z1046,Z1046⟩,⟨(R u54 Z1930 54),Z7064,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7794 u116 116),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z482,(R (R Z4857 u60 60) u124 124),Z482,Z482⟩,⟨Z1224,(R (R Z5821 u60 60) u124 124),Z1224,Z1224⟩,⟨(R u121 Z2123 121),(R Z7242 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3069 u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5070,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6788,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7428,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨Z943,Z5367,Z943,Z943⟩,⟨(R Z1815 u100 100),Z6940,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2576,(R Z7658 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4614 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1075 u69 69),(R (R (R Z5691 u60 60) u100 100) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1986 7),(R Z7105 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z7824,Z2830,Z2830⟩⟩,⟨⟨Z546,Z4888,Z546,Z546⟩,⟨(R u121 Z1276 121),Z5857,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R (R Z7277 u75 75) u119 119),Z2177,Z2177⟩,Z3325⟩,⟨⟨(R u7 Z716 7),Z5142,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1592,Z6833,Z1592,Z1592⟩,⟨Z2407,(R Z7472 u116 116),Z2407,Z2407⟩,Z3546⟩⟩,⟨⟨⟨Z179,Z3822,Z179,Z179⟩,⟨(R u28 Z972 28),Z5412,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1832,Z7003,Z1832,Z1832⟩,⟨Z2634,Z7705,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z370 71),Z4735,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1125 u118 118),Z5747,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2041,Z7152,Z2041,Z2041⟩,⟨Z2897,(R Z7845 u119 119),Z2897,Z2897⟩⟩,⟨⟨Z564,Z4944,Z564,Z564⟩,⟨(R u28 Z1347 28),Z6727,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2221,Z7303,Z2221,Z2221⟩,Z3382⟩,⟨⟨Z799,Z5208,Z799,Z799⟩,⟨(R u1 Z1672 1),(R Z6861 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2433,Z7505,Z2433,Z2433⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R Z5283 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z6887,Z1743,Z1743⟩,⟨Z2485,Z7581,Z2485,Z2485⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨Z999,(R (R Z5497 u60 60) u124 124),Z999,Z999⟩,⟨Z1905,(R Z7038 u75 75),Z1905,Z1905⟩,⟨Z2685,Z7778,Z2685,Z2685⟩⟩,⟨⟨Z462,Z4785,Z462,Z462⟩,⟨Z1194,Z5796,Z1194,Z1194⟩,⟨(R Z2081 u100 100),(R Z7198 u75 75),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3029 57)⟩,⟨⟨Z644,Z5042,Z644,Z644⟩,⟨Z1447,(R Z6760 u75 75),Z1447,Z1447⟩,⟨Z2260,(R Z7387 u119 119),Z2260,Z2260⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,(R (R Z5312 u60 60) u124 124),Z906,Z906⟩,⟨Z1773,(R Z6911 u75 75),Z1773,Z1773⟩,⟨(R u121 Z2541 121),Z7620,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4305 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1050,(R (R Z5582 u60 60) u124 124),Z1050,Z1050⟩,⟨Z1951,Z7074,Z1951,Z1951⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7800,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z488,Z4868,Z488,Z488⟩,⟨(R Z1232 u96 96),(R (R Z5835 u60 60) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2131,(R Z7259 u75 75),Z2131,Z2131⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u94 Z681 94),(R Z5090 u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6800,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2332,Z7440,Z2332,Z2332⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,(R (R Z5380 u60 60) u124 124),Z950,Z950⟩,⟨Z1820,Z6963,Z1820,Z1820⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7669,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4642 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,(R Z5702 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z7116 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,(R Z7828 u116 116),Z2843,Z2843⟩⟩,⟨⟨Z551,Z4893,Z551,Z551⟩,⟨Z1282,(R (R Z5864 u60 60) u124 124),Z1282,Z1282⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7283 u75 75),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3351⟩,⟨⟨(R u7 Z723 7),(R (R Z5155 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6848,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2415,Z7476,Z2415,Z2415⟩,Z3564⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3830,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z976,Z5424,Z976,Z976⟩,⟨Z1836,(R Z7014 u116 116),Z1836,Z1836⟩,⟨Z2659,Z7718,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z4747,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5758,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,Z7158,Z2048,Z2048⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R Z7851 u116 116) u119 119),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z585,Z4952,Z585,Z585⟩,⟨Z1378,Z6733,Z1378,Z1378⟩,⟨Z2236,Z7328,Z2236,Z2236⟩,Z3388⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5232,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1695 65),Z6866,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z7519,Z2441,Z2441⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37055 ok37055)
