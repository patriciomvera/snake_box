import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s27919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150404808059149271080) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 9150621006130030886998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14966989007) (lf 1144046262452601006)) (node (node (lf 80999653353768227677749252) (lf 1053942375476805676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 5903651732698609958920) (lf 12819226795) (lf 12819226795)) (lf 52232775720983) (lf 3318163)) (node (node (lf 1243008891726479364) (lf 9150539923744552026166) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 6493947550754970746902) (lf 1564735) (lf 1564735)) (lf 53332690001951) (lf 3277145)) (node (node (lf 4228112407) (lf 1117021358502264890) (lf 4228112407) (lf 4228112407)) (lf 15503777987) (lf 125909316706469) (lf 131948911886364))) (node (node (node (lf 1597575) (lf 7896161319033439420456) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 8855473103149164445786) (lf 2751766537) (lf 2751766537)) (lf 14027448525) (lf 2023651)) (node (node (lf 1433745) (lf 1008923970718318636) (lf 1433745) (lf 1433745)) (node (lf 1080961229026295952) (lf 972852293282758664) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 122609976533143) (lf 3326223)) (node (node (lf 12282224791) (lf 9371927874227233570870) (lf 12282224791) (lf 12282224791)) (node (lf 516145) (lf 747687705076613156) (lf 516145) (lf 516145)) (lf 140202699612367) (lf 819747500218302504)) (node (node (lf 15100813457) (lf 9150666036628746534988) (lf 15100813457) (lf 15100813457)) (lf 118761216065732) (lf 127008828350631) (lf 139646432919580))) (node (node (node (lf 13221568645) (lf 9371909852132142661672) (lf 13221568645) (lf 13221568645)) (node (lf 96768365985928) (lf 9371981940512506298464) (lf 96768365985928) (lf 96768365985928)) (lf 1728595) (lf 7986798647)) (node (node (lf 3288604689) (lf 1117019159478976556) (lf 3288604689) (lf 3288604689)) (node (lf 11946721428) (lf 6125012663782550487052) (lf 11946721428) (lf 11946721428)) (lf 14564384981) (lf 3211559)) (node (node (lf 14563942537) (lf 8855491097756464660534) (lf 14563942537) (lf 14563942537)) (node (lf 14161633475) (lf 7969849217236121141290) (lf 14161633475) (lf 14161633475)) (lf 53332622901280) (lf 1008922873824018516)) (node (node (lf 1351717) (lf 9150593983432754987092) (lf 1351717) (lf 1351717)) (lf 120410416439491) (lf 13282160193960349040680) (lf 1053967664244621340))) (node (node (node (lf 9740061023700435124228) (lf 8634112146776456478760) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26391299309604) (lf 9150666050922397696102) (lf 26391299309604) (lf 26391299309604)) (lf 8043744303020015894674) (lf 66528373178456)) (node (node (lf 1812111379) (lf 7822338321638029361206) (lf 1812111379) (lf 1812111379)) (node (lf 855784546461073558) (lf 8191210129628363997196) (lf 855784546461073558) (lf 855784546461073558)) (lf 51683154083914) (lf 3178821)) (node (node (lf 18143888236565) (lf 1035945568885194810) (lf 18143888236565) (lf 18143888236565)) (lf 15369674949) (lf 15772459235) (lf 1080990361923141643)) (node (node (lf 56628540203047) (lf 8412697199984778100822) (lf 56628540203047) (lf 56628540203047)) (lf 114912724082885) (lf 16175161519) (lf 981877083783659560)))) (node (node (node (node (lf 155659) (lf 1026913080728567848) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 9150666042126304673878) (lf 1384489) (lf 1384489)) (lf 1695947) (lf 62129454063665)) (node (node (lf 13691388045) (lf 116553870164012) (lf 13691388045) (lf 13691388045)) (node (lf 1564847) (lf 6494001586253917896712) (lf 1564847) (lf 1564847)) (lf 52232641372183) (lf 3211529)) (node (node (lf 14295408773) (lf 8412679167994082541622) (lf 14295408773) (lf 14295408773)) (node (lf 8523341883) (lf 7969714100451206758426) (lf 8523341883) (lf 8523341883)) (lf 105785658223678075989245982) (lf 3318163)) (node (node (lf 10805829783) (lf 8265105227498765598796) (lf 10805829783) (lf 10805829783)) (lf 127008023044291) (lf 125909249589412) (lf 954863182198259740))) (node (node (node (lf 873787397950718084) (lf 8486457129393218813992) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7046832169) (lf 9150639022727563657306) (lf 7046832169) (lf 7046832169)) (lf 16174948559) (lf 1859763)) (node (node (lf 1695879) (lf 1117010363385823276) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 6051198665889813790732) (lf 1466419) (lf 1466419)) (lf 8191327264458147414166) (lf 3162391)) (node (node (lf 118209782145171) (lf 8855446061760190873654) (lf 118209782145171) (lf 118209782145171)) (node (lf 4161142816) (lf 7969786163542802956324) (lf 4161142816) (lf 4161142816)) (lf 9371954918371161194702) (lf 954863182198259719)) (node (node (lf 2885984291) (lf 8265105231896812109908) (lf 2885984291) (lf 2885984291)) (lf 118761216065672) (lf 135805189808295) (lf 1035944469373550620))) (node (node (node (lf 11074183301) (lf 9150566937645734903848) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 9372026976508780085344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6107586627) (lf 16712130743)) (node (node (lf 10805715085) (lf 1144050653250650156) (lf 10805715085) (lf 10805715085)) (node (lf 4228309015) (lf 6125039685380314759180) (lf 4228309015) (lf 4228309015)) (lf 16711885015) (lf 3326247)) (node (node (lf 118757323341960) (lf 9372026953419035902006) (lf 118757323341960) (lf 118757323341960)) (node (lf 55531042086981) (lf 8191210149419573297200) (lf 55531042086981) (lf 55531042086981)) (lf 123710025113761) (lf 1008923973335646294)) (node (node (lf 10773348921001831055364) (lf 9150611997831264501844) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1053955576194228418) (lf 58830516477995) (lf 1080990361923141660))) (node (node (node (lf 1188972292932182022) (lf 8855491090059883266088) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1433647) (lf 9372026982006338224234) (lf 1433647) (lf 1433647)) (lf 48384216547396) (lf 2089087)) (node (node (lf 10134659219) (lf 8412634131997808754742) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 8191327223218675843084) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 423388398255423514) (lf 3227975)) (node (node (lf 17594132414484) (lf 1026943867054456890) (lf 17594132414484) (lf 17594132414484)) (lf 117111747289221) (lf 15504007363) (lf 92361929850908)) (node (node (lf 88859811120685952419553286) (lf 9371927891819419615318) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 114362968260748) (lf 17114734799) (lf 1080956277062205480)))) (node (node (node (node (lf 548883) (lf 1144006672785031208) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 8486511200076538052698) (lf 26940786663433) (lf 26940786663433)) (lf 1712209) (lf 16174948529)) (node (node (lf 647185) (lf 139646432919596) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 8191147077034557440008) (lf 62125695672361) (lf 62125695672361)) (lf 122610110881991) (lf 3326217)) (node (node (lf 10256632915856606773254) (lf 9150548930943806783542) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551833775) (lf 8191147086930162090010) (lf 140200551833775) (lf 140200551833775)) (lf 123710025195679) (lf 3309929)) (node (node (lf 12819095707) (lf 8486529206778466173004) (lf 12819095707) (lf 12819095707)) (lf 13356277897) (lf 56631493189671) (lf 1026920777309929500))) (node (node (node (lf 2483101701) (lf 9371900844932887904296) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 8486529217773582450784) (lf 92919941079177) (lf 92919941079177)) (lf 132506252353741) (lf 8523817079)) (node (node (lf 927837191354318982) (lf 1026943867054456876) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1466531) (lf 7010429357724455305228) (lf 1466531) (lf 1466531)) (lf 9076798001593970114710) (lf 3326231)) (node (node (lf 10134659209) (lf 8634103147273783115830) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 972867686445547556) (lf 5033746499) (lf 5033746499)) (lf 9371954918370892693662) (lf 981884783385329718)) (node (node (lf 12013838499) (lf 9150548947436481200212) (lf 12013838499) (lf 12013838499)) (lf 99739700883462732043010058) (lf 57731273498665) (lf 1035945568885194780))) (node (node (node (lf 188423) (lf 8634085125178692206632) (lf 188423) (lf 188423)) (node (lf 128654538793122) (lf 9150621013826612281444) (lf 128654538793122) (lf 128654538793122)) (lf 14698586323) (lf 16577781975)) (node (node (lf 11879456905) (lf 981884780365168694) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 738667311682322444) (lf 34638307581975) (lf 34638307581975)) (lf 1777877) (lf 3260715)) (node (node (lf 50031738724379) (lf 963886874261880890) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758931139) (lf 8191246185913173721150) (lf 13758931139) (lf 13758931139)) (lf 1013431976446263456) (lf 1080983766396960858)) (node (node (lf 11342749829) (lf 9150621005030519259220) (lf 11342749829) (lf 11342749829)) (lf 44535388921925) (lf 58830449360938) (lf 1117021358502264860))) (node (node (node (lf 1187977) (lf 9372062974519473537064) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 5682227753418909384712) (lf 3154468903) (lf 3154468903)) (lf 117112149942421) (lf 17114783967)) (node (node (lf 10403111059) (lf 9371864823832450269238) (lf 10403111059) (lf 10403111059)) (node (lf 991273) (lf 7305604288900155785236) (lf 991273) (lf 991273)) (lf 122060489244826) (lf 3162443)) (node (node (lf 1302559) (lf 1144037459110920250) (lf 1302559) (lf 1302559)) (lf 56630687883331) (lf 8634112179769926238370) (lf 954855485616750620)) (node (node (lf 127004935774371) (lf 9150593984532266614870) (lf 127004935774371) (lf 127004935774371)) (lf 5436465227) (lf 15772475567) (lf 7527091329569755938856)))) (node (node (node (node (lf 1335429) (lf 8486421100596199784488) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 8486529214475047567450) (lf 57727112241161) (lf 57727112241161)) (lf 12396644407632502292496) (lf 974899)) (node (node (lf 647215) (lf 1035944469373550636) (lf 647215) (lf 647215)) (node (lf 132503030849705) (lf 8191237149027105013768) (lf 132503030849705) (lf 132503030849705)) (lf 122609976631495) (lf 3211535)) (node (node (lf 84023517546408279781031942) (lf 8486484158687564480566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650796011678) (lf 792721502327144480) (lf 139650796011678) (lf 139650796011678)) (lf 140202833862863) (lf 3219847)) (node (node (lf 14966841503) (lf 8855473095452583051340) (lf 14966841503) (lf 14966841503)) (lf 14564335813) (lf 531481937547149350) (lf 1144014369366392860))) (node (node (node (lf 4630683653) (lf 8486466136592473571368) (lf 4630683653) (lf 4630683653)) (node (lf 96768366002340) (lf 9371972933313251541088) (lf 96768366002340) (lf 96768366002340)) (lf 15101206673) (lf 8523800679)) (node (node (lf 5435957261) (lf 1144037459110920236) (lf 5435957261) (lf 5435957261)) (node (lf 1466533) (lf 7674512144379207122956) (lf 1466533) (lf 1466533)) (lf 66526963769431) (lf 3293467)) (node (node (lf 14563860617) (lf 8634112154473037873206) (lf 14563860617) (lf 14563860617)) (node (lf 15235326147) (lf 972868785957175334) (lf 15235326147) (lf 15235326147)) (lf 53332690018337) (lf 1116992772206690358)) (node (node (lf 15235080355) (lf 9150566961834990714964) (lf 15235080355) (lf 15235080355)) (lf 120410416455883) (lf 66528037642341) (lf 1117012562409111580))) (node (node (node (lf 1237127) (lf 8486529186987256873000) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 9150666049822886068324) (lf 26941055131685) (lf 26941055131685)) (lf 14430134467) (lf 2039929)) (node (node (lf 14027202705) (lf 1053942375476838454) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 765688909446594572) (lf 105015642742935) (lf 105015642742935)) (lf 2040025) (lf 3326257)) (node (node (lf 120407194820755) (lf 1117009263874179130) (lf 120407194820755) (lf 120407194820755)) (lf 125908377182403) (lf 7181475939) (lf 1117015860944044043)) (node (node (lf 1026913085091496068) (lf 9150666041026793046100) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 43985633099844) (lf 129207784521898) (lf 819747494782402600))) (node (node (node (lf 221195) (lf 963870381587218476) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 7969624018563054534664) (lf 11879702695) (lf 11879702695)) (lf 117112082825364) (lf 3162371)) (node (node (lf 14161240211) (lf 8412670160794827784246) (lf 14161240211) (lf 14161240211)) (node (lf 34088820293674) (lf 792714905257377812) (lf 34088820293674) (lf 34088820293674)) (lf 1826911) (lf 3211601)) (node (node (lf 6375612447) (lf 1144039658134208570) (lf 6375612447) (lf 6375612447)) (lf 12027736550504854511622) (lf 57181383442500) (lf 1116985074618007580)) (node (node (lf 100617059360931) (lf 9150611998930776129622) (lf 100617059360931) (lf 100617059360931)) (lf 6375989323) (lf 17114652847) (lf 8412535045109425029160))))) (node (node (node (node (node (lf 155653) (lf 9371765736944066543656) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 9371981935014948159574) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1712335) (lf 1144046262184165550)) (node (node (lf 81000834017446539126980612) (lf 1080963973643681836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433771) (lf 6125057697579801018376) (lf 1433771) (lf 1433771)) (lf 48934106488855) (lf 3326211)) (node (node (lf 1220755) (lf 9371900852629469298742) (lf 1220755) (lf 1220755)) (node (lf 4228341815) (lf 6125039693076896153626) (lf 4228341815) (lf 4228341815)) (lf 69825364451415) (lf 3342681)) (node (node (lf 6375596055) (lf 1117024657037197370) (lf 6375596055) (lf 6375596055)) (lf 14430101703) (lf 15369781444) (lf 136347495268380))) (node (node (node (lf 1335443) (lf 8043735271623384268840) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 9150621008329054142554) (lf 7046766629) (lf 7046766629)) (lf 123709085573325) (lf 2023635)) (node (node (lf 1695889) (lf 1026938369496236076) (lf 1695889) (lf 1695889)) (node (lf 131953275027600) (lf 5534689831825006821388) (lf 131953275027600) (lf 131953275027600)) (lf 135804653068439) (lf 3195157)) (node (node (lf 14429708439) (lf 8412724203990356328502) (lf 14429708439) (lf 14429708439)) (node (lf 516129) (lf 7969759141945038684196) (lf 516129) (lf 516129)) (lf 140202699612319) (lf 1035920280117379083)) (node (node (lf 123156108132496) (lf 9372026965513663807564) (lf 123156108132496) (lf 123156108132496)) (lf 972891882010476680) (lf 16577781959) (lf 1035940071326973980))) (node (node (node (lf 10000375941) (lf 8265123222106065813544) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8855491120846208843872) (lf 1400875) (lf 1400875)) (lf 5839167571) (lf 17114800375)) (node (node (lf 5436088337) (lf 1117021358502264876) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 7231817308207136849932) (lf 1499191) (lf 1499191)) (lf 14564384981) (lf 3227943)) (node (node (lf 87970997764232) (lf 9150639002936354357302) (lf 87970997764232) (lf 87970997764232)) (node (lf 15235375299) (lf 8191210146121038413866) (lf 15235375299) (lf 15235375299)) (lf 53332220182560) (lf 1035944469373550603)) (node (node (lf 55528357404707) (lf 9371954912317672259668) (lf 55528357404707) (lf 55528357404707)) (lf 129207314800843) (lf 13282196222757368004648) (lf 1080989262411497500))) (node (node (node (lf 1188959098322862084) (lf 8855473075661373751336) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26391299309580) (lf 9372026979807314968678) (lf 26391299309580) (lf 26391299309580)) (lf 48933972369477) (lf 16712122584)) (node (node (lf 3422724115) (lf 7896125297933001785398) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 855760901994168332) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 51683154083866) (lf 3195205)) (node (node (lf 18143888236557) (lf 1080981565829988410) (lf 18143888236557) (lf 18143888236557)) (lf 14295801989) (lf 15369789635) (lf 1117019159478976523)) (node (node (lf 88858040197222780681601030) (lf 8486484176279750525014) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 112713566560397) (lf 17114734823) (lf 1008898681950535720)))) (node (node (node (node (lf 286731) (lf 1035920280117526568) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 9372026971011221946454) (lf 2751782949) (lf 2751782949)) (lf 14966972615) (lf 7584153680)) (node (node (lf 13691363460) (lf 125351036928044) (lf 13691363460) (lf 13691363460)) (node (lf 1450033) (lf 8191102041038283653128) (lf 1450033) (lf 1450033)) (lf 4353854988144777773078) (lf 3227913)) (node (node (lf 1745045) (lf 8486466144289054965814) (lf 1745045) (lf 1745045)) (node (lf 8523341879) (lf 6494001596149522546714) (lf 8523341879) (lf 8523341879)) (lf 123710025195735) (lf 3342687)) (node (node (lf 12819112095) (lf 9150548943038434689100) (lf 12819112095) (lf 12819112095)) (lf 8486466157489704943750) (lf 15369535652) (lf 963870381587218460))) (node (node (node (lf 1089541) (lf 8634031081983163662376) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 9150666044325327929434) (lf 57727649128457) (lf 57727649128457)) (lf 15101206733) (lf 1728691)) (node (node (lf 1433759) (lf 1144031961552699436) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 6124985642184786214924) (lf 3959873587) (lf 3959873587)) (lf 9076798002144061571222) (lf 3227927)) (node (node (lf 118209782210711) (lf 9150593966940080570422) (lf 118209782210711) (lf 118209782210711)) (node (lf 4765294659) (lf 792723701350400036) (lf 4765294659) (lf 4765294659)) (lf 8265145767599913156766) (lf 954863185621057590)) (node (node (lf 2886000675) (lf 8412679184486756958292) (lf 2886000675) (lf 2886000675)) (lf 118761216049288) (lf 1108012517094375590) (lf 1053958868151468060))) (node (node (node (lf 13221666949) (lf 9371927866530652176424) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 9372063005305799114848) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6107586579) (lf 17114783975)) (node (node (lf 11879456909) (lf 918834384642457654) (lf 11879456909) (lf 11879456909)) (node (lf 7986470967) (lf 7231844329804901122060) (lf 7986470967) (lf 7986470967)) (lf 1777879) (lf 3162411)) (node (node (lf 118757994446984) (lf 9372062982216054931510) (lf 118757994446984) (lf 118757994446984)) (node (lf 11953868503918561476612) (lf 855780693203468336) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123709958062288) (lf 1035945568885194763)) (node (node (lf 11342749859) (lf 9371972926716181774420) (lf 11342749859) (lf 11342749859)) (lf 1053962173398221003) (lf 7181451338) (lf 1117019159478976540))) (node (node (node (lf 1122437) (lf 9150638995239772962856) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 9372063010803357253738) (lf 3288719403) (lf 3288719403)) (lf 48384216547348) (lf 8523792478)) (node (node (lf 10403094675) (lf 8486421108292781178934) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 972854492306014220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610245066955) (lf 3260743)) (node (node (lf 17594132414476) (lf 1035951066443415610) (lf 17594132414476) (lf 17594132414476)) (lf 125908377182341) (lf 15504007331) (lf 819747494782369820)) (node (node (lf 88859811120685952352403462) (lf 8412724221582542372950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 112713499443340) (lf 17114734767) (lf 1116985074618040360)))) (node (node (node (node (lf 548899) (lf 7822338313941447966760) (lf 548899) (lf 548899)) (node (lf 57727649128487) (lf 8855446081551400173658) (lf 57727649128487) (lf 57727649128487)) (lf 62128917192783) (lf 16174940336)) (node (node (lf 253963) (lf 1117004865827602476) (lf 253963) (lf 253963)) (node (lf 7583703085) (lf 792708308187611144) (lf 7583703085) (lf 7583703085)) (lf 122610110881943) (lf 3178765)) (node (node (lf 10256777031044682629126) (lf 9371909859828724056118) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200551833759) (lf 792718203792261146) (lf 140200551833759) (lf 140200551833759)) (lf 123710025162959) (lf 3285391)) (node (node (lf 14966579355) (lf 8855464088253328293964) (lf 14966579355) (lf 14966579355)) (lf 14564335815) (lf 65427854647335) (lf 1053942375476805660))) (node (node (node (lf 4630585349) (lf 8043744278822639026216) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 8634103170363527299168) (lf 97318121824393) (lf 97318121824393)) (lf 123709085556881) (lf 8121147495)) (node (node (lf 1187857) (lf 1035951066443415596) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 7231790286609372577804) (lf 1466515) (lf 1466515)) (lf 1777753) (lf 3195163)) (node (node (lf 14563860629) (lf 8855464076158700388406) (lf 14563860629) (lf 14563860629)) (node (lf 13356277955) (lf 7453277330577507614758) (lf 13356277955) (lf 13356277955)) (lf 9371950412022486253726) (lf 1008906381149601846)) (node (node (lf 15235063971) (lf 9371909876321398472788) (lf 15235063971) (lf 15235063971)) (lf 99740291179273090748661770) (lf 66528037642343) (lf 1053959967663112220))) (node (node (node (lf 319495) (lf 8855446054063609479208) (lf 319495) (lf 319495)) (node (lf 15704899755) (lf 9371981942711529554020) (lf 15704899755) (lf 15704899755)) (lf 14295916739) (lf 16577781943)) (node (node (lf 14026940553) (lf 1008906378532044854) (lf 14026940553) (lf 14026940553)) (node (lf 65425170161703) (lf 6494001588452941152268) (lf 65425170161703) (lf 65425170161703)) (lf 16711950553) (lf 3309867)) (node (node (lf 50031738740763) (lf 1008922871206674490) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295802051) (lf 999903577860980798) (lf 14295802051) (lf 14295802051)) (lf 123709555343520) (lf 1144034161180262490)) (node (node (lf 15369314469) (lf 9371981933915436531796) (lf 15369314469) (lf 15369314469)) (lf 44535388921869) (lf 15772442827) (lf 1117024657037197340))) (node (node (node (lf 11342585993) (lf 100059450884140) (lf 11342585993) (lf 11342585993)) (node (lf 4228243499) (lf 5903588682303826657288) (lf 4228243499) (lf 4228243499)) (lf 118761551708356) (lf 17114783935)) (node (node (lf 12013723795) (lf 7896161326730020814902) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 6125039689778361270292) (lf 34638576115739) (lf 34638576115739)) (lf 122060489179290) (lf 3195211)) (node (node (lf 2214846491) (lf 1035953265466703930) (lf 2214846491) (lf 2214846491)) (lf 12027664488512300269574) (lf 1876069) (lf 1008898681950502940)) (node (node (lf 100617059377319) (lf 9371954913417183887446) (lf 100617059377319) (lf 100617059377319)) (lf 5436465223) (lf 17114685647) (lf 7822239234749645635624)))) (node (node (node (node (lf 1597573) (lf 8855355982071061905448) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 8855464095949909688410) (lf 3288670245) (lf 3288670245)) (lf 12396716465226540220432) (lf 811091)) (node (node (lf 81605370723245044590002182) (lf 1080980466318344236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030800529) (lf 7674755336560062316552) (lf 132503030800529) (lf 132503030800529)) (lf 122609976631447) (lf 3244303)) (node (node (lf 10671546515) (lf 8634058111277509328950) (lf 10671546515) (lf 10671546515)) (node (lf 139650795946142) (lf 8191210140623480274976) (lf 139650795946142) (lf 139650795946142)) (lf 140202833862815) (lf 125351036682247)) (node (node (lf 1318945) (lf 9150621000632472748108) (lf 1318945) (lf 1318945)) (lf 14027366537) (lf 531481387455791142) (lf 125351036928028))) (node (node (node (lf 4630814725) (lf 8634040089182418419752) (lf 4630814725) (lf 4630814725)) (node (lf 792726454291169416) (lf 8634112177562782056544) (lf 792726454291169416) (lf 792726454291169416)) (lf 16174948497) (lf 8523800663)) (node (node (lf 2214731785) (lf 1035953265466703916) (lf 2214731785) (lf 2214731785)) (node (lf 1466517) (lf 7969660049559096819724) (lf 1466517) (lf 1466517)) (lf 66526963769429) (lf 3195173)) (node (node (lf 10805747849) (lf 8855473083357955145782) (lf 10805747849) (lf 10805747849)) (node (lf 13624729795) (lf 7969786166841337839658) (lf 13624729795) (lf 13624729795)) (lf 53332689952801) (lf 136348502523962)) (node (node (lf 12013887651) (lf 8412724220483030745172) (lf 12013887651) (lf 12013887651)) (lf 120410282221763) (lf 62129454227497) (lf 1026943867054456860))) (node (node (node (lf 1368199) (lf 8855464068462118993960) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 9372026978707803340900) (lf 26941055131661) (lf 26941055131661)) (lf 14430134419) (lf 8121147497)) (node (node (lf 7674638256168252833928) (lf 1080963973643714614) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 7969786150348663422988) (lf 135802505322663) (lf 135802505322663)) (lf 1794139) (lf 3244351)) (node (node (lf 10604470418) (lf 1144030862041055290) (lf 10604470418) (lf 10604470418)) (lf 14295867589) (lf 7181492323) (lf 1035953265466703879)) (node (node (lf 1368103) (lf 9372026969911710318676) (lf 1368103) (lf 1368103)) (lf 43985633099788) (lf 16175161575) (lf 92362869407784))) (node (node (node (lf 352267) (lf 1008906378532012076) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 5682263782215928414216) (lf 12819243183) (lf 12819243183)) (lf 118761551593620) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 8486457137089800208438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34088820293658) (lf 8191210134026410508308) (lf 34088820293658) (lf 34088820293658)) (lf 53332690034775) (lf 3244369)) (node (node (lf 2080595991) (lf 1117019159478976570) (lf 2080595991) (lf 2080595991)) (lf 98531217821735768159698950) (lf 57181383442468) (lf 1144006672784883740)) (node (node (lf 127005875298467) (lf 9371972927815693402198) (lf 127005875298467) (lf 127005875298467)) (lf 6375989319) (lf 1144046262452797646) (lf 8486322021404397453352))))) (node (node (node (node (node (lf 286725) (lf 954855485616898088) (lf 286725) (lf 286725)) (node (lf 8486322024707362447494) (lf 8855491115348650704982) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13893198023) (lf 1144042963649282222)) (node (node (lf 112709673787525) (lf 1116992771199516716) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 7969732104954111623176) (lf 12819226791) (lf 12819226791)) (lf 52232641470535) (lf 3350935)) (node (node (lf 14295408787) (lf 8043744286519220420662) (lf 14295408787) (lf 14295408787)) (node (lf 4228341807) (lf 7231844337501482516506) (lf 4228341807) (lf 4228341807)) (lf 105784551419033653416149022) (lf 3162463)) (node (node (lf 6375858207) (lf 1144046255204073530) (lf 6375858207) (lf 6375858207)) (lf 15503843527) (lf 15369781412) (lf 100059450884124))) (node (node (node (lf 1597587) (lf 8265096200508301541416) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 9371981937213971415130) (lf 57727112224777) (lf 57727112224777)) (lf 132505178595533) (lf 2023603)) (node (node (lf 1302663) (lf 1035945568885194796) (lf 1302663) (lf 1302663)) (node (lf 1080961229026295952) (lf 5682263784414951669772) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 135804116066455) (lf 3227925)) (node (node (lf 14429905047) (lf 8486511180285328752694) (lf 14429905047) (lf 14429905047)) (node (lf 4228259873) (lf 765702103586127908) (lf 4228259873) (lf 4228259873)) (lf 140202699579599) (lf 1116985075625295912)) (node (node (lf 1335331) (lf 9372062994310682837068) (lf 1335331) (lf 1335331)) (lf 114362498449544) (lf 16577781927) (lf 1117004865827602460))) (node (node (node (lf 11074117765) (lf 8412697174696010661928) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 9150639026026098540640) (lf 58827831877675) (lf 58827831877675)) (lf 6107603027) (lf 16712130791)) (node (node (lf 5436219409) (lf 1117024657037197356) (lf 5436219409) (lf 5436219409)) (node (lf 4228309043) (lf 7305604284502109274124) (lf 4228309043) (lf 4228309043)) (lf 15101272279) (lf 3260711)) (node (node (lf 972865490509791368) (lf 9371999931821271629878) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8338874188302428700867) (lf 855777394668585002) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025179345) (lf 1117009264881107028)) (node (node (lf 55528357437477) (lf 8486529211176512684116) (lf 55528357437477) (lf 55528357437477)) (lf 129207314768067) (lf 13282196226605860028456) (lf 1117018059967332380))) (node (node (node (lf 9740061023700435124228) (lf 9150620980841263448104) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741830492172) (lf 9372063008604333998182) (lf 24741830492172) (lf 24741830492172)) (lf 46734814781461) (lf 2040054)) (node (node (lf 5570207763) (lf 8043699250522946633782) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 7453367388276404027404) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 51683154018330) (lf 3227973)) (node (node (lf 15944730714125) (lf 1117010363385823290) (lf 15944730714125) (lf 15944730714125)) (lf 15369543813) (lf 15369789603) (lf 1144040757645852683)) (node (node (lf 88859811084653856798556166) (lf 8855419057754612645974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114362968260804) (lf 16175128783) (lf 1026913080728453160)))) (node (node (node (node (lf 548875) (lf 1080956277062320168) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 9372062999808240975958) (lf 22542605918217) (lf 22542605918217)) (lf 1695943) (lf 7584153648)) (node (node (lf 253969) (lf 131948912001068) (lf 253969) (lf 253969)) (node (lf 3288719405) (lf 747672311913824264) (lf 3288719405) (lf 3288719405)) (lf 4353827965996922093590) (lf 3260681)) (node (node (lf 14295408773) (lf 8634040096878999814198) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705591) (lf 6494019610548032061466) (lf 69823216705591) (lf 69823216705591)) (lf 123710025195727) (lf 3178857)) (node (node (lf 14966595743) (lf 9150566957436944203852) (lf 14966595743) (lf 14966595743)) (lf 14027382981) (lf 1892455) (lf 981884780365135900))) (node (node (node (lf 872488965) (lf 8855392010868080934952) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 9372026973210245202010) (lf 7046766601) (lf 7046766601)) (lf 16174948557) (lf 135255098540210)) (node (node (lf 1695903) (lf 1035947767908483116) (lf 1695903) (lf 1695903)) (node (lf 3959840803) (lf 6272559594774731063308) (lf 3959840803) (lf 3959840803)) (lf 9076770979996205891734) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 9371954895824997842998) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 7969849213937586257956) (lf 5033730115) (lf 5033730115)) (lf 9371954918371161194654) (lf 954863182198259723)) (node (node (lf 11208532131) (lf 8486466160781729382484) (lf 11208532131) (lf 11208532131)) (lf 1663051) (lf 62129454243941) (lf 1117009263874179100))) (node (node (node (lf 13221798021) (lf 8412724196293774934056) (lf 13221798021) (lf 13221798021)) (node (lf 129204361715875) (lf 8634112179761805312100) (lf 129204361715875) (lf 129204361715875)) (lf 102157552558725185994768402) (lf 17114783959)) (node (node (lf 14026940557) (lf 954863182198292534) (lf 14026940557) (lf 14026940557)) (node (lf 3691307031) (lf 7305631306099873546252) (lf 3691307031) (lf 3691307031)) (lf 15101272277) (lf 3195179)) (node (node (lf 118757994430600) (lf 1080976068271767610) (lf 118757994430600) (lf 118757994430600)) (node (lf 11953940561512599404548) (lf 8191264192615101841456) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 123709958062240) (lf 1117010364392734806)) (node (node (lf 125905424130211) (lf 8634112170965712289876) (lf 125905424130211) (lf 125905424130211)) (lf 1053962173398212802) (lf 7181451306) (lf 1144040757645852700))) (node (node (node (lf 11342520453) (lf 9150666016837537234984) (lf 11342520453) (lf 11342520453)) (node (lf 3288719399) (lf 9372063014101892137072) (lf 3288719399) (lf 3288719399)) (lf 46734747664404) (lf 8523792446)) (node (node (lf 12013707411) (lf 8633995060882726027318) (lf 12013707411) (lf 12013707411)) (node (lf 450601) (lf 6125012668180596998164) (lf 450601) (lf 450601)) (lf 122610245001371) (lf 3293511)) (node (node (lf 15944663597068) (lf 1080987063388209210) (lf 15944663597068) (lf 15944663597068)) (lf 8412670172895966150788) (lf 15772442819) (lf 92362869375004)) (node (node (lf 96218610196643) (lf 8486511197877514797142) (lf 96218610196643) (lf 96218610196643)) (lf 114362968211596) (lf 17114685671) (lf 1144006672784916520)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896125290236420390952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 9150593986731289870426) (lf 2751782921) (lf 2751782921)) (lf 62128917192781) (lf 974947)) (node (node (lf 385055) (lf 963886874261880876) (lf 385055) (lf 385055)) (node (lf 7583703081) (lf 7969849198544423469064) (lf 7583703081) (lf 7583703081)) (lf 135804250415303) (lf 3244301)) (node (node (lf 10256777044238822162438) (lf 8265123229802647207990) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015575691422) (lf 8191210137324945391642) (lf 105015575691422) (lf 105015575691422)) (lf 140202833862871) (lf 3252619)) (node (node (lf 12819095703) (lf 9150611993433217990732) (lf 12819095703) (lf 12819095703)) (lf 14027382921) (lf 531481937547378758) (lf 1080963973643681820))) (node (node (node (lf 1409392645) (lf 8265105207707556298792) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 8855464099248444571744) (lf 97318121808009) (lf 97318121808009)) (lf 132505178579089) (lf 8121147479)) (node (node (lf 1140957193) (lf 1080987063388209196) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 7305577262904345001996) (lf 12282388643) (lf 12282388643)) (lf 53332287348821) (lf 3244315)) (node (node (lf 10805764233) (lf 9150611981338590085174) (lf 10805764233) (lf 10805764233)) (node (lf 13624713411) (lf 792724800862027814) (lf 13624713411) (lf 13624713411)) (lf 1843297) (lf 1035927976698888203)) (node (node (lf 11476983971) (lf 8265123246295321624660) (lf 11476983971) (lf 11476983971)) (lf 99740291233317385788735498) (lf 62129454243881) (lf 1080981565829988380))) (node (node (node (lf 581639) (lf 9150593959243499175976) (lf 581639) (lf 581639)) (node (lf 15704875170) (lf 8855491123045232099428) (lf 15704875170) (lf 15704875170)) (lf 14295916691) (lf 16577650871)) (node (node (lf 11879587985) (lf 1026920777309962294) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 7453232280287582666764) (lf 105015642841255) (lf 105015642841255)) (lf 1843417) (lf 3178801)) (node (node (lf 85231410240267290920763402) (lf 1035944469373550650) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 15369543875) (lf 1859683) (lf 1035951066443415563)) (node (node (lf 125905424130181) (lf 8855491114249139077204) (lf 125905424130181) (lf 125905424130181)) (lf 42336231399437) (lf 15772442795) (lf 1144046255204073500))) (node (node (node (lf 1384585) (lf 918834384642424876) (lf 1384585) (lf 1384585)) (node (lf 4228243495) (lf 7453115184498247565320) (lf 4228243495) (lf 4228243495)) (lf 118761551708308) (lf 17114587327)) (node (node (lf 14161207443) (lf 8043735279319965663286) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 7231844334202947633172) (lf 34638576050203) (lf 34638576050203)) (lf 120410617757850) (lf 3342667)) (node (node (lf 2214846487) (lf 1080989262411497530) (lf 2214846487) (lf 2214846487)) (lf 12027736546106338197510) (lf 57731139264581) (lf 1026913080728420380)) (node (node (lf 127005338443943) (lf 8486529212276024311894) (lf 127005338443943) (lf 127005338443943)) (lf 6376005711) (lf 17114685615) (lf 7896026211044618059816)))) (node (node (node (node (lf 1204359) (lf 9150503887250951602216) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 9150612001129799385178) (lf 26940786647049) (lf 26940786647049)) (lf 12396716473473078771728) (lf 811059)) (node (node (lf 1187975) (lf 1117009263874179116) (lf 1187975) (lf 1187975)) (node (lf 97318457376912) (lf 7969930263337716285448) (lf 97318457376912) (lf 97318457376912)) (lf 118211661586583) (lf 3260687)) (node (node (lf 12282159251) (lf 8855419040162426601526) (lf 12282159251) (lf 12282159251)) (node (lf 1144019320927797406) (lf 972865487422292000) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 140202699612375) (lf 125351036682251)) (node (node (lf 6509830173) (lf 9371981929517390020684) (lf 6509830173) (lf 6509830173)) (lf 14564237449) (lf 15504007367) (lf 131948912001052))) (node (node (node (lf 9463472261) (lf 8855401018067335692328) (lf 9463472261) (lf 9463472261)) (node (lf 92919873962120) (lf 8855473106447699329120) (lf 92919873962120) (lf 92919873962120)) (lf 132506252353681) (lf 8523800631)) (node (node (lf 3288473609) (lf 1080989262411497516) (lf 3288473609) (lf 3288473609)) (node (lf 12013838485) (lf 8191020978444014092300) (lf 12013838485) (lf 12013838485)) (lf 1549304248956297302) (lf 3309861)) (node (node (lf 14563942549) (lf 9150620988537844842550) (lf 14563942549) (lf 14563942549)) (node (lf 14161600707) (lf 8191147095726255112234) (lf 14161600707) (lf 14161600707)) (lf 53332287299617) (lf 1035940071326973963)) (node (node (lf 15235113123) (lf 8486511196778003169364) (lf 15235113123) (lf 15235113123)) (lf 129206375243971) (lf 66527500738601) (lf 1117015860944044060))) (node (node (node (lf 1630343) (lf 9150611973642008690728) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 9372063007504822370404) (lf 24741897609229) (lf 24741897609229)) (lf 14698569923) (lf 8121147481)) (node (node (lf 1204243) (lf 1116992771199549494) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 792710507210866700) (lf 135802505322647) (lf 135802505322647)) (lf 52232909840411) (lf 3277119)) (node (node (lf 14631026843) (lf 1008923970718318650) (lf 14631026843) (lf 14631026843)) (lf 15369609413) (lf 7181459491) (lf 1035953265466703883)) (node (node (lf 56628003282983) (lf 9372062998708729348180) (lf 56628003282983) (lf 56628003282983)) (lf 42336164282380) (lf 17114734827) (lf 954855485616783400))) (node (node (node (lf 614411) (lf 1026920777309929516) (lf 614411) (lf 614411)) (node (lf 1450159) (lf 5903624711100845686792) (lf 1450159) (lf 1450159)) (lf 1761367) (lf 3252619)) (node (node (lf 1220629) (lf 8634031089679745056822) (lf 1220629) (lf 1220629)) (node (lf 34088820228122) (lf 7674755343157132083220) (lf 34088820228122) (lf 34088820228122)) (lf 69825498701915) (lf 3342673)) (node (node (lf 4228112411) (lf 1144040757645852730) (lf 4228112411) (lf 4228112411)) (lf 13893165251) (lf 55531914428452) (lf 100059182366748)) (node (node (lf 127005875364007) (lf 8634112172065223917654) (lf 127005875364007) (lf 127005875364007)) (lf 14027448523) (lf 1144046262452797614) (lf 8633895973994342301736))))) (node (node (node (node (node (lf 548869) (lf 1008898681950650408) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 9150639020528540401750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14966972619) (lf 1974385)) (node (node (lf 9664831620) (lf 1144014369366392876) (lf 9664831620) (lf 9664831620)) (node (lf 1433767) (lf 738665112659066888) (lf 1433767) (lf 1433767)) (lf 65427317907527) (lf 3178761)) (node (node (lf 1220741) (lf 8265105215404137693238) (lf 1220741) (lf 1220741)) (node (lf 4228341791) (lf 7305631313796454940698) (lf 4228341791) (lf 4228341791)) (lf 105785658228184424395685918) (lf 3277151)) (node (node (lf 10805829787) (lf 1144050653250650170) (lf 10805829787) (lf 10805829787)) (lf 15503909063) (lf 125909249589412) (lf 918834384642424860))) (node (node (node (lf 1597603) (lf 8412670153098246389800) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 8855491117547673960538) (lf 3288670217) (lf 3288670217)) (lf 15101206735) (lf 1859795)) (node (node (lf 1433735) (lf 1080981565829988396) (lf 1433735) (lf 1433735)) (node (lf 131953274978448) (lf 5903624713299868942348) (lf 131953274978448) (lf 131953274978448)) (lf 9076798002144061571270) (lf 3277077)) (node (node (lf 100615985488019) (lf 8634085132875273601078) (lf 100615985488019) (lf 100615985488019)) (node (lf 401441) (lf 7231916400593078714404) (lf 401441) (lf 401441)) (lf 140202699579551) (lf 126450682658827)) (node (node (lf 2617548835) (lf 8043744303011894837332) (lf 2617548835) (lf 2617548835)) (lf 118760544960648) (lf 15503777959) (lf 1026937269984591900))) (node (node (node (lf 13221601413) (lf 8855419032465845207080) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 9150666047623862812768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6107619411) (lf 16712130775)) (node (node (lf 9731940489) (lf 1144046255204073516) (lf 9731940489) (lf 9731940489)) (node (lf 4228309031) (lf 7969687071156861091852) (lf 4228309031) (lf 4228309031)) (lf 15101272279) (lf 3309863)) (node (node (lf 118757994446996) (lf 9150666024534118629430) (lf 118757994446996) (lf 118757994446996)) (node (lf 1613893) (lf 972870984980430890) (lf 1613893) (lf 1613893)) (lf 123710025179297) (lf 981902375571374166)) (node (node (lf 88255274378863047984037892) (lf 8855464092651374805076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 981897982156300482) (lf 1925227) (lf 1144039658134208540))) (node (node (node (lf 1188972292462395396) (lf 9371981909726180720680) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26391299260428) (lf 9150666053121420951658) (lf 26391299260428) (lf 26391299260428)) (lf 48933972254741) (lf 2040024)) (node (node (lf 1812127763) (lf 8265060179407863906358) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 7969930265536739541004) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 50033282596890) (lf 3162439)) (node (node (lf 18143888187405) (lf 1117012562409111610) (lf 18143888187405) (lf 18143888187405)) (lf 125908377247941) (lf 15772475619) (lf 1144050653854679160)) (node (node (lf 88859811120682653817520134) (lf 9150566962934502342742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 936861435992506508) (lf 16175128751) (lf 1035920280117411880)))) (node (node (node (node (lf 286739) (lf 1116985074618155048) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 8412724223781565628506) (lf 3288670247) (lf 3288670247)) (lf 1827023) (lf 62129386946608)) (node (node (lf 385041) (lf 136347495383084) (lf 385041) (lf 385041)) (node (lf 3288703017) (lf 7969759126551875895304) (lf 3288703017) (lf 3288703017)) (lf 119311441748167) (lf 3293449)) (node (node (lf 1237015) (lf 8855401025763917086774) (lf 1237015) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 7453250302382673575962) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140202833862875) (lf 3228009)) (node (node (lf 10671579287) (lf 9150593979034708475980) (lf 10671579287) (lf 10671579287)) (lf 14564253893) (lf 57731273252903) (lf 1008906378532012060))) (node (node (node (lf 1409359877) (lf 9150539916047970631720) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 9372063002007264231514) (lf 97318121824421) (lf 97318121824421)) (lf 14027432081) (lf 2023543)) (node (node (lf 1695919) (lf 1117012562409111596) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 6493920523659648335884) (lf 1499315) (lf 1499315)) (lf 9076798002144061472918) (lf 3293463)) (node (node (lf 10805764245) (lf 8486529194683838267446) (lf 10805764245) (lf 10805764245)) (node (lf 5570601027) (lf 855774096133701668) (lf 5570601027) (lf 5570601027)) (lf 9371954918371161129118) (lf 963870384875814966)) (node (node (lf 11476967587) (lf 8855401042256591503444) (lf 11476967587) (lf 11476967587)) (lf 58829979623499) (lf 66527500755045) (lf 1026938369496236060))) (node (node (node (lf 73735) (lf 8486511172588747358248) (lf 73735) (lf 73735)) (node (lf 11678343330) (lf 8855473108646722584676) (lf 11678343330) (lf 11678343330)) (lf 14430150867) (lf 17114783927)) (node (node (lf 10805715081) (lf 963870381587251254) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680295) (lf 7969732107153134878732) (lf 34638307680295) (lf 34638307680295)) (lf 15101272277) (lf 3244331)) (node (node (lf 1269787) (lf 1117004865827602490) (lf 1269787) (lf 1269787)) (node (lf 11953940565911115702276) (lf 972874283515314224) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 123709957996704) (lf 1035947767908483083)) (node (node (lf 15369281699) (lf 8855473099850629562452) (lf 15369281699) (lf 15369281699)) (lf 1679437) (lf 7181254698) (lf 1080992560946429980))) (node (node (node (lf 11342585993) (lf 9372026945722454507560) (lf 11342585993) (lf 11342585993)) (node (lf 4228259887) (lf 5460866824533992112136) (lf 4228259887) (lf 4228259887)) (lf 48384216432660) (lf 69826907979838)) (node (node (lf 14161191059) (lf 9150503894947532996662) (lf 14161191059) (lf 14161191059)) (node (lf 991287) (lf 7231817312605183361044) (lf 991287) (lf 991287)) (lf 122060489244874) (lf 3342663)) (node (node (lf 17594132365324) (lf 1117015860944044090) (lf 17594132365324) (lf 17594132365324)) (lf 1630279) (lf 15772442787) (lf 918826688060915740)) (node (node (lf 100616656707747) (lf 8855446079352376918102) (lf 100616656707747) (lf 100616656707747)) (lf 1695823) (lf 15772475599) (lf 819747495050919976)))) (node (node (node (node (lf 1204357) (lf 8265060171711282511912) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 9371954915616207143002) (lf 7046766631) (lf 7046766631)) (lf 62128917192721) (lf 974931)) (node (node (lf 647199) (lf 1008922871206674476) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 8191210127429340741640) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311441649815) (lf 3162383)) (node (node (lf 10256777044239291965446) (lf 8412697182392592056374) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 139650796011694) (lf 972862188887408666) (lf 139650796011694) (lf 139650796011694)) (lf 123710025162911) (lf 3187075)) (node (node (lf 14966579351) (lf 8634112166567665778764) (lf 14966579351) (lf 14966579351)) (lf 14564253833) (lf 531481937547378726) (lf 1116992771199516700))) (node (node (node (lf 2483134469) (lf 8412679160297501147176) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 9150612004428334268512) (lf 792726454291169416) (lf 792726454291169416)) (lf 16175079633) (lf 8121147447)) (node (node (lf 3288473613) (lf 1117015860944044076) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 7453151215494289850380) (lf 12282388627) (lf 12282388627)) (lf 66526426882133) (lf 3277083)) (node (node (lf 14563942551) (lf 9371972910223507357750) (lf 14563942551) (lf 14563942551)) (node (lf 14161584323) (lf 8191210143922015158310) (lf 14161584323) (lf 14161584323)) (lf 53332690018385) (lf 1053942377423388726)) (node (node (lf 12013854883) (lf 8486484175180238897236) (lf 12013854883) (lf 12013854883)) (lf 113813212455107) (lf 66527500754985) (lf 1117010363385823260))) (node (node (node (lf 1122439) (lf 9371954888128416448552) (lf 1122439) (lf 1122439)) (node (lf 128654538793122) (lf 9150639028225121796196) (lf 128654538793122) (lf 128654538793122)) (lf 14698602707) (lf 9372063017957162926262)) (node (node (lf 14027071633) (lf 1035927976698921014) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 7969759128750899150860) (lf 100617327796375) (lf 100617327796375)) (lf 16711950553) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 1080980466318344250) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 117111747289283) (lf 6913040483) (lf 1117015861950873696)) (node (node (lf 15369281669) (lf 9150639019429028773972) (lf 15369281669) (lf 15369281669)) (lf 44535388872717) (lf 15772246187) (lf 1144050653250650140))) (node (node (node (lf 106507) (lf 954863182198259756) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 7674476113383164837896) (lf 11879702699) (lf 11879702699)) (lf 972894631594852500) (lf 140204243140798)) (node (node (lf 12013756563) (lf 8265096208204882935862) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 7305631310497920057364) (lf 32439015923739) (lf 32439015923739)) (lf 999919527894007962) (lf 3178833)) (node (node (lf 4228128799) (lf 1117018059967332410) (lf 4228128799) (lf 4228128799)) (lf 12027736550504384708614) (lf 57731139018789) (lf 1080956277062172700)) (node (node (lf 127005875314855) (lf 8855464093750886432854) (lf 127005875314855) (lf 127005875314855)) (lf 5302214727) (lf 17114652879) (lf 8264961092519480180776)))) (node (node (node (node (lf 1335431) (lf 9371864816135868874792) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 9371972930014716657754) (lf 57727649128485) (lf 57727649128485)) (lf 12396716473473078755344) (lf 64877763379250)) (node (node (lf 1302673) (lf 1144030862041055276) (lf 1302673) (lf 1302673)) (node (lf 131953275027624) (lf 8191327221019652587528) (lf 131953275027624) (lf 131953275027624)) (lf 135804653068487) (lf 3293455)) (node (node (lf 14429642899) (lf 9150566945342316298294) (lf 14429642899) (lf 14429642899)) (node (lf 1144019320927797406) (lf 6494001601647080685604) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 122610245099679) (lf 126450682527755)) (node (node (lf 15100813471) (lf 9150639015030982262860) (lf 15100813471) (lf 15100813471)) (lf 14564335753) (lf 15504007335) (lf 136347495383068))) (node (node (node (lf 11074084997) (lf 9150548923247225389096) (lf 11074084997) (lf 11074084997)) (node (lf 96768366002312) (lf 9150621011627589025888) (lf 96768366002312) (lf 96768366002312)) (lf 8855446076609906966672) (lf 7986798679)) (node (node (lf 5435957257) (lf 1117018059967332396) (lf 5435957257) (lf 5435957257)) (node (lf 1351829) (lf 666609717644263436) (lf 1351829) (lf 1351829)) (lf 123709622509781) (lf 3162407)) (node (node (lf 14563844233) (lf 9371981917422762115126) (lf 14563844233) (lf 14563844233)) (node (lf 15235342531) (lf 792726999885283370) (lf 15235342531) (lf 15235342531)) (lf 53332622901328) (lf 1080976069815566412)) (node (node (lf 8338730055520019054755) (lf 8855446078252865290324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 129207314784459) (lf 66528037642281) (lf 1035953265466703900))) (node (node (node (lf 1122313) (lf 9371972902526925963304) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 9150639029324633423974) (lf 26941055082509) (lf 26941055082509)) (lf 14698569875) (lf 8121032793)) (node (node (lf 1543675923) (lf 1144014369366425654) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 7969849200743446724620) (lf 135801968320663) (lf 135801968320663)) (lf 50033349713947) (lf 3350935)) (node (node (lf 14631002258) (lf 1026938369496236090) (lf 14631002258) (lf 14631002258)) (lf 13758931077) (lf 15504023779) (lf 1053968763756265483)) (node (node (lf 56628540153895) (lf 8265123247394833252438) (lf 56628540153895) (lf 56628540153895)) (lf 43985633050636) (lf 16175161551) (lf 963862685005742120))) (node (node (node (lf 42334217805837) (lf 1035927976698888236) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 7969669054559328321544) (lf 11745452199) (lf 11745452199)) (lf 52232775721031) (lf 3260675)) (node (node (lf 46731190509587) (lf 8855392018564662329398) (lf 46731190509587) (lf 46731190509587)) (node (lf 32438948806682) (lf 972858890352525332) (lf 32438948806682) (lf 32438948806682)) (lf 69825498701911) (lf 3342675)) (node (node (lf 6375596059) (lf 1080992560946430010) (lf 6375596059) (lf 6375596059)) (lf 14430036163) (lf 57181383196708) (lf 125351036813340)) (node (node (lf 6715398561535624495238) (lf 8855473100950141190230) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14027448519) (lf 1080992568866095278) (lf 8855256902879259574312))))))
set_option maxRecDepth 524288 in
private def p27919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeca1b9c05506e50dee02a837a86f301541bc41e780a6079a0f5c05303d5079602981e483d3014c0f4411980a20462089c051022504560288114822f014408b411180a204421d8c07d07610f6620a83d8849701ec12543b580fa0ed2384c7150e1d1a9638a86a48de31c5c61546df8e2e1bc2226c6df08991c1e36f870a8e071b7c38146fd8dbe1bf2380c7090e211af638486bc8dff1c4c38346e38e261c0235dc7190dc51a0e38c86ba889b1bfc22640158d06005233fc67f002931260298c48979b039c0288bcc981b016c6064b6380b62d8a0ffc05b03fd081e02d82068407016c101420180b60802102c05b040904b602c812c96b7016c5ad4c7185121b3235bc56d0051132626486470cc5055603d817d05ea1adc0aa4c1782fa014c1688c16871701741c54bb7831a14ca5b9c21116e51ade35b824a8da3115c27a46b78da21ada5b9c0bd17891b1e5b986c68db70b345e246c384ea05f417a8bb7061e1b0c38a86da8deb1b7c37a4c6f885a0f92636c02506d931ae075802898d306240584c67823a03ea632c1ad03b1318e09184ac98c30e1c25646998d32092a34ec91d05de28aa26fc4df0c3d026e34e809a98bf13542a94c5d81b20ffc0584c5b81b21a1620080b081071a140414c5986161e12629c40d01611aae21b85528d4f0344058469b8e261a9a34bc04f0136013c34b869b0e2e1c5434386ab00c2314c0884c57886e184a62ac7db06121fb2629c209058607fa628c07b17dd313e3738686989b13542a54c4b819a021a624c271176d311e06c8c468de71c643794c4784ee02c2032c04f01361a5c38b868700ca00145dd4bdd81362f740894c4585b20c7a621c05b04f202c261cc17d00f230e2620c535083130fe022808a987b14d420e4c3b85a22f1261cc0e705a22fba61bc42f016130d601680828cfb02f41fb867c97db0fc40278bec9867013c1ba4c318506095a031c04f000e018a350c6a10135011e0238086985f013c0894c2d8a761a8a33ec22b009e19f2340c48907f61a041bc4c2b8d2e026a034c04f00d12eee5dd81e498530c243f74c27809e08340188060976b2ed40344c25817608441368bc49847013c0314c21809e00cc0314be78a7610725e2c04f17ce1c2436381e3001e00145e24be7809e1a3c3578be68dbb1c4c36e46d38e121b4a60fc19505c5307613e86048dcb1c5437246ef8dbe1bba5b9c7090d711a16342809a8d47026c20e8b730d2d00be017804f0176058403186a30201306e04f829c98331a2c34a4c1781ce0442123c2f5048d305622384fb09c5304e27d8a38975f016c5d74c1183222f1a607c27905391b4638986d097b3032c5ec444b836a112a606c27903fd302e262854c975f09e45d7469f8d3e026a604c1f305c5301e0fb82e2980b18ec27f866e9807064418f4c0185120c6a5ffc0c917651a8e35187190d112ff6222861e97f7065418d46cd880602c2063c40f0a5d00f6063803c8d33026c34c86cc8d971c5c3654bf98a8a12b25fbc7150d851a2e38a868a97df014404d8bdd02311b5636a829697b3011404346bf8e321b32349c05317dd1a1634b87170d2500f601e80868d031bbc04d86850d4119ee35f86c70cf61a0434386ed17b11ba634d809a8cfb026c34b869b0cf619f434386e917b32f640324bf58e2a1ba25f9c6c70e121bb25f8c4070a652fbe0d581e497db0cc41ba4beb866212241bd4be980a202f4113809b0d2e1a6c33d867d0d0e1aac5f3c061000604425f2c18b06352f8e1fe80b097c32f7404d4bdb97b6026a5efc7150d552f7635587150d352f6e34e8b8902211b5e34086d697b3001c1ba46a98e2e1aa25ebc051006202ec5eac061176b026c5da868697a71c4c35b4bd183220c6a5e7c28106352f065e086be979b05ec0884bcb8e2e1afa359c7190d652eae04f8baa8dcf1c5c3734bc981361acc34cc7190d312f1e13d831a8d5b1ab438986c4978b04440308bc38d522f0638b8686977f1a043634bbd850a0b9a5ddc6c701361a0434f4bb98502094a5dbc1ab03c51b5604d86d5176b1c5c34b4bb38086021a5d8c05b050a2ebe0d681fe975b016c14281ad04012eae050831a975318c433643198816152a18bc31901560c5a5d3c4030c092e961ad8472974706dc0dc862c974304941734b9f82a205a25cec6310cdd2e6e0cc831b015e14c25ccc1b100512e5e31e866e8c8b19143324b9581aa0a72370c023004a15c233cc281049d112e13f825086971114225834b002a1b8438b867897270efc1f24b91835e0a041284b8f835e093a257c33b095d2e36202833b079926464c88b8d0b5a16e44cd4b8d934216bc4cc4991932a264c2d9899097171bac5c4c7130d5902a60548028836306c40d9862c970f101c1e64b858c2609f45c1c40f01612e06077846096ff188431384aa96fb063429547058e2e1c125bdc09d014a068a5bcc0ab03452dde06a82a296eb1b9c5b9c7170ded2dc613e8602895f10141e344a9895e188c254452d83a6162a294c52d015a14a25b7c3fd078d2db60eb81cf00512dae1d784e096d30a0c1294b67836a093a5b2c3af09cd2d8e2d38b5a937f109c21c80b0935f26bc4df84b713dd26be25c84bb135d2d86229845500512d7e149860e96bb0aac18182f896b706d413f820696b30bbc17887f709721fd25abc2ef05e21ffa5aac29304c1) (q (ReplayFast.packedGroup 6 0x1c2e27e84e2805b00b46118c190e1534fe222846a9a7b09fc0da82009a772f0c0884d3984f206b41178200837b091417c41bb837606f43164d378a8e14c269ac0d9087d34ce07387649a6305b41e64d2f84ea06143744d2d8a6e141a693c6390cd9345e06a8ceb831602c2673c0d5031a02c2549cce71526085459a4ce78452083c1138a8c989b01646264cdf8ab215f21e9c3d307a22aca669c5570ab624c2666cccd06e5313602e84a88193035c0648ab897c30fcc669837897bb169c1034ba5817e0fc43b24b97850202c206fc0df01ce2a923b2c05117b91d8e02680288ec315a43afc6530c59092613581a904b209223aec18f01e204b23aac17517c2045a3a7c191054f0a0418a429f854e028414f473d89aa153238fc443096a11aa324c5570af5135e1858b9687b71924332416d88ae13c20b5c0eb02b501de38f807900fa01dc0b5819b02da33ac3aa8553082210ac1ed873c82db1c7c0b68ce70ea905b60b684d70ec51d0e1ad847a8e6b11445d2472788a211ca391c283171d13a6310858489cb18a42c4416d82da1cd43a184e5096613a423a44e58e6a1d0c693875f0e4e1d740b684e50eca18c433085b90ec21c8c3aa84cd086e1aac23a874b0a96113c0c685df0a651c8e393875d09ca1d9431886610b7a1c8c39a874302da134468b819b0e961d3c27e85408e97114423a47359a5e1cf427287650e9631343aa8d2d0e4e1d7427287650c6219842de8723189a1d5403a85b90ec210b4693875f02da132c39a8149075213e427e849d1a0a1d3a626c7270eba13943b286310cc216e43b0842d0cd613e4626474b9a5e1cf4693875f00f201f425d84b70eaa1d2c6608cdf0e9d33061df8cc09a5f1c9c3ae807d00ee0d241ee4d2d8e9634ae27f8c051a530c8c2a04d278e4e33a43ae4d25899a11d2274c4e50eca01e403e844108a2113c3a7874b0a0613a2691c45108f134860e982c09a3f1954258473589ca1d94318866f06020bbc39a8d1d855e341a67bc65505c91c9e67b84b3099613443a5874308861c9c1a384689a1f0d84227847699ef33dc687816d00ea05340a48189034603540e9824099ef135467b871e9a370d8423d4cf799ee05b40a680751a1d346627c866a9a2f05b468ac0750299344e22784749a230abc1604d0f85e21c8a393c58b038201dc03d82650e4d34361df84f49a1713342394d0986ce1622683c655024a0b920b6c0fd00f201dc0b6871e85fb0c2417e4d05877e13ba681c0750755340632a812519ff132c2554cfd8aca158c0144cfb88a213ba67ac19102b5139638f84e519d61d5421b8cf499f317ac0584cf599d61d5467a854f19ef066c03c807702d533d603c807d09f2143c28a874f0e96111c2744cf1851217fa272c4e50e9e33c439e8ceb0eaa143c03c807d00ee0f6c208871f0a9e066c0b54cf199d61d542878cf519e213ba67acceb0eaa143c3118677051233d41df83b90bfd33d667587550a1e13cc311867719e7064465c4cf1877e1d7c2e7c07d00f6173a272cceb0eaa01e403e8cdf09ca139c3a184f90882111c3a5864d097e129c2a58cef871a11ca676c5610b0933ae673871e99d301f403d8ce299cf01e403b8ce5833a05aa671c5590ba1338620485fe99bf11142734c038502300a66ec0530dda2fd45df86e90016079266dc0c901610c3e17a830e99b30f2c1e6833507d9326e06b8c9a99af0cc466ac37519a7313c0304cd1831a035c342471780a2122438b8b8b0231333e01980bd04560182666cc4f1845332e13e8611080617fa664c18f01e2056a663c2c90221331626a85509987060416881109983115c28584ee997f04b4249814c997b03ac65dc18702b532e60ad815d01f213ba367c27103560bd416886ce996f13142a54cb58902046235bc56f0d6d168e2ce85a30c5932ce2b8862c99630cfc19e862c8d3301ec13982f50d31305e1688c170d5a078a657c215189132b6018806699570e7c0a346cf8d9e092a613c1a7184e2f040f14ca988160e2a653c059032a02c2652cbcb1939328e32685150ced32862b08582993f09f414e4c9d858e3122634c05918d1326e2a481a2993309ec0cc8c5a8d4b06643524c978982113c5d24c9586560dca649c5df016132463438068991f03a40964c71832a01646384c8d83ca004c1ba4b83881e3232352c28917051a562b085d88103020408086a50d29323633a8c8499170b345e64c8983620762643c4890231321614486028d370b0c18a467f8d3619fa641c333071530965df868f00d11b3e61286ce99030a2418a4c7f8b1e0cac1ba4c7d87fe0e2a63dc65f097931e61448c5298ef0d742c14c75885a184a639cbf70df5317633a8289063930e619c83370c5930d60bf86f0986701845e18bcc985f0114615c0c9010d05560b28154984b2fdc62442e983c62efc347806082ab03840aa42e185c218941744beb83d22fcc1ba4bbb8d16018234bc05b0d2d020e03b80828893014c5dd434b88920d2a33ec07d0cf919ee02a867a97af05d45eb415584e60552361c0530d85091e03d824697cf0fd45f3471984ea30e238bc3f917d500be070802e8e2b017462e471382ea30ba388c17518491c3e1f98c328e1701dc61a4061809e0182033c04f00cd078e02981e2849301ec124415780f2055a1bbc05506ed0dd602a8374810301dc04043b380fa) (ReplayFast.packedGroup 6 0xea2739c4bb124539c620483ca9cdf122455e4cc5886e3312736c4ff0cd539ae31186769cd309f43094c1d983a184a733c65305cd39961d68e3e9cc710c42a74e618862152a72fc29b053202c2253c651070e129a6fac6530cc902160428df489a7190c2694e5d888611aa65bc341196d396e0e08d329cb312dc25d89ea9caf036414e4e498516392272ac4090161394e20483c887bb0d2403f83dc9ca316bc6bd4e4f868615c2726cd670b05392e1fe83c89c9310443094e47838215fa11dc0750475391621b854a9c8713fc2a04e41867610141e44041874201041d44e3f8ab2172a71ec9810fa205445144e3b8c9a18b271cc63b0a0619ba71bc3cd07fa0fb2635c47308ea0cd463549e189fe278271ac2ef124538ce17789329c630bbc4984e2f85de2502716c459005138ae0928de09c5318f4185866c9c4b10241418e249bd337a42e84e278ca60b8a712c257004e0f32711c45b005138862d98d7a9c3f189c31084a69c3b0d746b64e1b86ba162a70cc42b0a95385e6a283cc9c2b155c2d685789c27156c2e84e118c7219aa05cc2750db5020e05c8082934f13f427f89a689c311142704e0f88b618b2706c50313d9382e22d81291a3d38260ce85409c0f10b41f64e059b96052a4b1c30912c5380e18489769c030c246024dff8c7619ba6fec2ef11f137ee17787908eab01443aa4df9833a150a6fbc147073a050a0b4c19d02d137d6217835f07d937ce14186009be3061c0d14cbf832e32fa34cc17d0d3136ae2048daa80c702fc03146db842a1b6a6f7c4571a0134be0298d2e9a5b0fd46964be1817e2f8238bc1830e2d0c3e139830e982f09d460b4b7384da2dca246c6350919361e0bf8d86996b060c65a4d1784f6345a69bc18d1a6d331e0c08cc6848f09cc1234be781862f9a1d8c3f1076136a60c98da8897f193425f4c45832a31126f6c5ad0c912f761438bdc98bb066462e4c9b831a326a6f5c281171d2d9e13f8b669bd3186c2734de7881e379614180b09bc718ec3354de1899612a26efc5b1038a19226eec2790409376e13c80cb053937660d682029baf0b8439c4cd599aa079a6eac6290b55374e05e867a9ba32f0c6114dcf8c560b9a5d7c22f175d373619583769b97323c0a64dc988120a0c2eb85fe8cf7335433d4dc7834e082c0f1452f881e066433a852e9b8b14740b64dc38b7216cc4b94a4d8b7216cc5264dc18692337a246c4b7088612326dfc63f0c6a18ec53249978c9215ec2ac89969b7b032c1514dbb93a20d244cd4db98a7a10726dbc099012e078c35681169b6b06bc0ec4db388a213c26d8c19302d536be3168c391b5b15ac01443b1865a0f441d84dab8bae34c21a6c03b0aee0d326d4c40709da14ba6d3c05905be0b5c5d1862d068600a22fec1ad040d17ee2fd80af0bf91a8e13780c50c121a8a6d2c44508d11d3e161874e9b4711843164da18306367e24481129b3b189c23c4d9b85a21c426ccc24516b9309e0d584488d2709c43494a9b841a309a53bca9b07aa29da699c55f0b092c1e313862109592b362ab8578958b09d461d4a8182ea2a8a53eca7d160e05945664a7d82ce05845624a7b86122e72539c17b1a6529c65388a7d14de058c53d4a7194e229cc0b28a8094e3059c0b08a7099ab004c0028cd48ccf110c23444d989b2199a6cbc1eb0d5a04626cac6430cc9364e02d8059055e0b9a6c8c55f0b55018e34686eb00c60dca6c7cbc3022d19ee33d81e48f771ebc25c87ba97772eec37d4021803600840138b6108ed31161428c449b1b028c05086750c09362e19a83c69b132e8c0ff4d8789ba055a073c17b01ce04626a2c459196f0d0c3164c4d813a0cd40258028981713b425747b581ea1274096473f8c6e1ed4651851505121cfc46d83130ea1229e0d0854e8ea313142a58c4d137d1cfe319873f0f921ed465186330e7e351451083010c32354239fc7b519461cfc6a283010c3217b45138d510f9d1cfe3da8ca30512145439f83150316302a39fc7b50a2a1cfc2018cb68e7f1ed46518515051235141898d870e7e36242a5473f8f6a328c144873f0162145406b8d890a991cfe39f88a70ea1362626387b49b0f32dc21980b1098e31326a2c7b50c5e115c28a816d098a35126a5c4090ba60d0c1e44d458a2a33be66484aa897f145425f854b089e33bc25347b58c6618d431789ff0f6a27942878677060217b44b18a050c32185417d85cb029e0eb427948a78c2a352a3dac6350c3218cc4ff85ed12c628143da8d45114d361666c83e88f6b05443da4d83875a172a6c0c059016135fe02d80b09afb01fc0b74d7b8c6619826bcc44f1aef19543164c7d874e31f41d54d758ab215e26b9c18b172d35c6318866088cb186c232857c8e471c8c34a4d6f877e0faa6b6c55f0b050f7e03f83de9ad7195425344e189fa13826b4c55b0b95359e1aa8365005131b600b8c6c9acb071414782669ac7133c3a54d61838215ea6afc07504813576320855b0c3d0c36155830d0379356e2ab861e8cc7105429f44d389a6198a6acc0750291355e27c8b9c9aab134423a4d5380ea132c1c383a69aa3054417d4d4f80ea052a597c4bf1a252b8e571825d165d35362ac857a9a8f05446a34d4b875e172a6a4c559048a0ebc2e84d47848a0ebc5874d45848a0bfa66bc3f719ad350e2ad8d41848a173260cc5150a99))) (q (q (ReplayFast.packedGroup 6 0x7fa7dcca31138a12ec5284fb7880a0cec1c54fb599ba0dd47d9c00d002611227d8c50f09e13ebe14382049f5b04940a54fab89f615027d4c3f108353e9e03a8dca9f4b074c6994fa38ad20e242d54fa1888612dc2354f59855e3d647a34f9f8b723e763308f9b8c2a15ea7ccc1d3039a14b42c282c10672012c08180289f2f189c27884f5068619fa7cac04d1e95374e1368dd29f27013c5ea42039746080a7c8c231035a07fa1a6c3d1069932be1668cae9f1f0fec64a468581a6015c0cc86849f1b0fdc19883729d6f05ec0894c878306321a6f9c5d71be530561808eb68eaf02f403047498d1a308a3a0c2450ba11cce0a88c14814f1d043a487570e6619546c940a5814e029402d8059055e0b84173864f06351d5e26c82ef0ead1d067c68741027a3e3a3a0cf8d0966016402b814301fa042c72e87409f1f016402b8b7b02853e3602c805716f6052a7c5c48900c53e263298f5f0c520baa7c3c34708220e927c2c2830376095a712c5a71e450c3e0be830e96e70b345b94ccd8bae38925edc05117b5018e0318b890e2600440018ccc94e701e45394b99807e2e626e5c38709960ea262fc583039a359a321c4d312860bc43fe84d518be100c321843700ea3e140a5864b0c9a372c05585fe9f0b01d421c814b029a31c40818ca30cee146c0964c5f8c86317a39bc0d70d99190e32187371f0719dc0c58c808e6f1454486850f1236111c3c9873711b3054446c4737923613e427146438e6e190c4a0819f034233e2321c6230c5e193432189430c9624e42d9866109663dec08584749f030a4c1944cf98bd233e27bfc27d19cd3df6287854e9ef723f425b890c9ef301d409284cb02913dde7928f2e9eeb04741734f738c46189407d4f718ac60d642c14f6f97a20b827b6c6290c420b927b5c1ef037d3da62638b069ecf0b8c090831a9e0f18c47834f658b4a18b27b1c19906353d865f281429ebf194c2d549f18246052a041c037010526a64f889a914293d761d78e129e1f15942c24ec38caa3b0a6dfcdbf1e1d3d6e27f853e9eb306b45d04f57855e1d8217ec24505f93d56285816c9c1f0ebc6b44b2986b2114c23c4b238ca2383a56dc2ed11092b3e5678b3b15b609745944acf959e096412f8ad6959f2b3c12d8b2290e70c2c18488729ea709dc1294d7788ae35da7a7c0af1e9d3d4613b824e983702ac60d429d975609ee13d829c993f3c9c64f4f4f81460a7212ac1af04a93d3612282609e970cd40144f49822600243784f3f86820f1a764cf3f1e5e3b2277ec09f1df93c1e6df8f069e8f04945d08cf71e8b0a141004eab9d5613d27a1c2890c093cc679888c89e83261c181894a9e7f0abc6bb4f3d85e20bbc4014f3b8ca63c943164f3986663ca2614c30b18513cde1738f3581ea18b2799cf2505c53cc65358245130d3cbe32a8e0e9e5b1764795c5e1049d3ca615882b300513c9615a8f249e4f028405186049e4b0adc0144f23850e0802790c287040d0a06173828105c526a627f89e6934f269c4d4428185022fea78fc65508b60adc3164f1d8242051278dc62b05c53c66184830b119d26d625d88cc935326a428189b4953709b454d4f178cae18b2549c30b06122372544ca93045a08a410b8a8881db03b4077862c8c7b18c431e4f1583561a62789c3091a4d3c4622f84f09e1f18cc5014f0d88ba0f2266cc40b07510ede1f48cd9076e2e1a785c37f07513c26318863712913c1e31c8a009e0b028404f831c9e070e1c26283a69e030bbc47d46ab89aa1aaa77fc07509aa0eaa31ec63b0c7a244277ec0a30a653b7e2158c5e886716b476f44238866108c0584efb9cb23be625c89aa9def182436a4ef58ca218b46d6c5691b5931be1ad8c6e9de715ac0f885aa93e712dc4f94ef19d1a00a242bc5bd10ad3bbe1ab8478912b12e425d88949ddb12cc1a3847a9dd718d431b89049a2713046894ee9839607440144ee78ca607dc2b483810b553b9617787f2974319545d04ee388b21d82165c5b91dbd0b1619482c50596187a770c075074d3b7e6a6860d04b23b6a750c4471d413b762dd860c93cb13f427f89e49db715642e643b98a420ee42794ed98a4a0e0c2544c37881232dc1e64421884230da76bc05d18a53b5601384609da70d243334ed199620e2a767c2871b113b3605185309d970bc44104ec988b22db2763c4591c753b160e9858685230a443064ec388b218b2760c2930c193afe1b285869d7b0d741f2467f880e0f22080c67f020134a66948b9c9d770e1c1d44eb98abe161a75bc4f90ced3ad65af88fe9d6711142714b65888a2d92758c61708d11d7e2af875e8e17111438541d583aa162a757c6370c6623ea756c40107720f92755c4070a613aa602c805702913a9e31886370c6624fa752c55b0b993a8e2d581f50c012e9603e8ba49d4313ec5b54e379c6e0faa74fc27704a13a7631a8637120d3a6e19a83c89d33134423d4de38a06378a74bc3ed007a0e9274ac6310c6e2512749c4b30e953a46268874a9d1f0a6411b49e189fa2782746c6531d1715ac3164e898086032c04349f18a0613f44f84e8780ea0e924f5c50313d507362b281cd0b093a16318863313393a0e6b48a5099cb01fc6724e818ca218b273fc6531b5d39f6228804d009211e273dc4450886279a73cc19b065115d62ba861e9cef0d242344e7580ea) (ReplayFast.packedGroup 6 0x345c0588c69157a2ac40c38aa301be0b2464346e38dd61b8c2078abd08fe14dc63d4d4f818a182420e4cff8a6e2af40c680b104d20a0c1438aad155606ac2c7821303c930ee2038fe0984f04841724c0b80a61a8422486f500260ed25b9c07b184d2d061f08e9a965b0fcc3428ab895d313b45c64ae7872a2ad256fc2c306392b1e554894d9bd62ab220fc58d031a102c02e85a715562afc1368213083e33440588ab9019e29bc563894d156d2b1e03e83f100c9253655f80cf14de169c55582130b1a06345638ab115be2a8c4a682d115663c6c5e08cce95bf0e1c109858d151e0b0c78d8bcb15af1a1c7e44ac7870e06342058675034214c254fcb731545107e55f85a71556084c136858d050617e42f88aad00f606ac34984490d921bf40c6840b070e14c429a8549157218241f8841f156e0f3c7204a9d811a06045518135152b01a4537494d8666169c5558abf00ba3dfc55782131546253433f8c0b0b8e175c54a86ce929b169c555805d157e3dfc557826d079e0f8455c80c50c122a54558818112992a560c68289152719d418d494d80ba3dfc5578abf0b4e2aac1098335031a101c558894d154a13b460583cd152617c454280b1019e29ba4a6cab100ba3dfc5578abf0b4e2aac1098335031a2a54549867f0bb6175c55682f512992a56542839114dd2a4e2ce805d066a0d7c1ad8387151e3cec07a84eb08c12a3e09687b501e6168a542cc3b154529fe1928ab0891f0c9c5534205842e2afa041c29b0c26034c120406d8b4e0a1c206808300da0e2c7db8027067e081c2ec83130c0901b604181950316027c2d38287081a0814189860514fe189c24784570bb212bc216806d02960e4404383ec80db10b400c835f1c4a01b41d54a7f810608140cc82db032a33fa102c0830b4e0a1c10281950316235e2658d4e912320c41848804910f25f4181893e90e724dc18189788d330c2c18488d48bfb0c2c18488d6892b1254247862c89c321cc44383031121126624c849f174504ae81b8204810740b456382870b4e40b47db80830032081c09582af19ed020e14385a7205a0cec7db840d1fba18142e384c9075a05c404f805b1e522b5c5ee82050bfa0694160808701fa132c0918075029609040cd818d030e067c145861102da0eac2578347079e020c34c84e1165a2d0412e8ade89c3138453cca931e811386270846f12b52346177893689c30bbc1849013119a1384468469986521a6445cca930612404c18589b48d33256c7a084bb05de24b2041c0830d3221cc1944699919222e425d889e81071a6454e8a85152a2a3c54f8a7f14f209cc1fa805101052b5e19d9032958f169c7db8c970982113c25787270a3e0e442788187031e052a34cc04f005a2ba45738adf15ae2b1c05f8698a06f17f41205035894a18b2819c12b20633c9467b502f82460522816c5a7081a40b41c5833f0bb240b42d38287081a0e2c01382070c0a193c33b819715fb0abc172459b8aae18cc2cd43d5a05e2bf41ea8ab8a05f0f5c1e88ab69f530bd41254bbb817e2eec7d4469987ea1a62816c5a7050e10347ee86050bb218a40dc8207025633da815c027037216141b65029881a38942d380270715409e6dd8a50a04b05d4811c483022d36e61f98db8816b01341b6402d816a00b27d4c3d11f5140863468066a03f04740a4501d85ca406e0c880faa03328042de88389643064c07d4a8d80220dca541ca8d164208b45414a8d8442088c5465017833e154280ac19f0a99404e184830b11a5404607b815a92b7240c181895aa01f06745cf500d871a160a805c13f048140262668d1aa00f0c243365005833a0ca2578c1f7047d2b260b28ac894fb29f45784dd58c4a37522bbcaa90aee2aca27bc45709ed400e216835d07da162c5ec8c74a003041408f84c3029136761b38d9d1a113a2e3258e8a9fff009422e8fbb89ea3eec2774ffd8b6618327fdc4cb1a2911360d3820d03cd005622680149ff3081c11b4ff785de1e527fac19f0a2e15327f9c5ad13a13fc6143823e9fdf271c2d789ce9fdb0a640f9823e9fd710ec3094fe9850e02c27f3c5e70e6d3f9621c8fe38342154a175c65305d52d561228b549fc30d0427583cc980f0abc6034fdf89ea36c66d884ee8087010c0454f779eee00a27bfc40f1efd3f7632685270ced39fe7928e7e9fb713341b64fd98fba0a5444d4fd78b721efa7eac44f1fa7195409284ac9fa318d43304fcf899e11ea7e6c5591f470d242bc4b6b888e2daa560c43107c9059e1638f1a82c3059c0b08ac09e3709d40f44bf383d22fcc6e64beb8c463c6a59ac58f04ea2faa58fc6511de63e8c0144b058bf617fc207867695ef2bdc1148223042e2c7a57bcaf70416086c59a4af79656083c5904af58a96035c2a64af38b7235d24b1c96314152b2e579816502c22b2a579cac302ce2c12578caf115692bb65768aaa95df2bbc0b18af495e32bdc0b18af095db2bb40b18af29f97218c7e5885d10da16b443248639f9a218c42d85b310b1218e2d785b910c53f362db85bd0b7e293a7e5cfcb14b216d45284fcb8b6216ec5304fbf80623efa7e4c22b00d13f1e0188c229f8b0a243004fc384fa316a0ddc1bb049d3f060dd86789f7f08740304fbd81ea04b274dc3fd1d350bee15582fa9f77064c0ad46cf95622a8c5528aab0d9e2ab213fc1b504fe)) (q (ReplayFast.packedGroup 6 0x10343568aad04e206ac6c780b118d20634073c18b030e2a8c55e8ab1154a1b3c24082d101ce1b0c2e3858d0cd218126c7c28904fa30f45584cb5873a2aec55f839b07222ae41b88ab498f3197c2e14c53872a2ae25f9caab18a62abc5f98ab5081a1b6606780570db202c41448cfe97e72afc1098141157609b41b8858f15720e6c55981351546120c1668bf298a709f45ca4a8d850a062c0678057157e314c0588ab508062a32629c057019e062c1428c528db3062c67f46ad881a033c02b8d7305062ac40588c6904ea06340c38aa3157a0b4406f86ad0d5e2efc6e38aa90db230f61908aae8db308d45ca46ad996a0e5c55d46838b1e31e455a41eb85ea055a005c18100a20b4400586e917de2fdc00781ea801700240058d9681cf07ac35680e6841b05d40bb81c795460b6455841a980f6169c55a8055157e02cc051809f014206a453780d3019e1a9c55c8aa7155e0fcc304826b04b2087c36a82970db21bf481c8db9157506a60d481c10b4e2ad455f858d0166028c018822500c2335c34386890d1e2adc365820d0d061b5c557826b04b209240e382970b8e15dc304833515720f841e4420d81b22ae410683f30933169c55a420d81aa2a9c06c8ab90166027c35486e70062163403d820d156a2f84387847d0022126404a82731562167c2d28a8f154612240888abd05863172547c2d9025a03cc79a4499809e2f5c3788aa302e605dc5528ab105b21d72106c0d9157200c463d858d0d0e2f2c10684958b4e2aaa106c1a904e208340f242e981a229bc01880d9157202cc04f809907e20fcc1fa8ab7156a2af42508fb7151e169c161822105d22aaa0dbc0d114de00c406a8aa701b22ae405980a102ea40b455581b707e20fcc8268ab7156a08041038fb704120b0c23e8d8f00c106de05980d114de0354553902d155605d4018807b0146028424a8ab5036e08041038209058601845eb868704e61aa4558811705aa0b6c23e8ed0892b035455380d114de05d402780d9157202cc051809f00c612247e3847d157a1a4434586fd160a2ac45c186750c0e30f429841b78166034453780d915720354553902d155606dc0dc802702ea013c051838b092a11f424c8abb1f8e2af429e86870d161aa43828b05022e141c55882c30cd23c12826c3f107e60fd455b8ab5157a12647db502d82ea09c436d4f1b88fa122478d4e0b830605e45518aa7026a40b45374d8d850a008c07b8d8d0c5a3cbc32882069b1b0374011847d050a016c2cf8201040e082416181150d622e24377868d209a2ad470586a51b1a174c7c68ab6a09b064420680b1152b01c40598a94a0971b9c354904b05860b6408b8aa2a0972d8c5ad8ab5209316341bc5047851610440cd807101b541162508abc985b0fd4616504381662ae40698a6f207b3f2455f42a783320a9a7f4c6db15553d262e382569e671bec37b8bdf1e911b7e8198cd48d4f015c35343d386462ac21d8c0d91572035455380b30146027c55983d318421a1c34886df0dfa0ec420c84db0a6a14ec2958abc989f08b41ba8c25989e01a2582c07b04e61ba220fc12100b20b0c1f78f3314de2c1420f8c251fd22aaa582cf3314de024404c812505862c1455c83f307e22ad455b838f1f6e2acc2c685a718422aac3438215179607a2582cf3314de0fbc092812100b20e4c55a903d07f60fdc55e8ab70a8a410c298852b1556193c27582d7050e18b40588d4b0ba6167c21a8b04a087104409082c3207a2ac481f805901923092623c26d04e22abc6238aaca083100c33a85450a6140f6092812100b20fbc1fd8abd0cea1a942988545083d3cce09a8f33157240fc5588395156a0a243424f33824a01641f983f1156a2adc19d8fb7207a194c2d3806b1e65107e092841f00e2053220fc091012e032406a83f307e20fd45578ab5156e2af420f8fb6984b024404c83ef01620a0c13e8aad155e06ac1088c2503c540fe1918aa6a07b0fd455e80710d491d8e61c8762a077016c7df8061155200ac0d68033005230e4559503982ea04e4551503782722aea819c58f157d40b655780c5043a00c403086870dce103c2048abd156e3e34244847f15463d0609b8aba9e3704b45514c0f835a06d45548f41157e06e41c885870aee303c5568aa9155e096478d4f41837206d455681c101a22abc12c8391157e161c2bb8f1b843e1f92737c0cf01a236de5538b2d864e2aba3aac6a51cdd1b160d682310401023610d808c8d0b0fec5968abc811b1b14555808d0eaa09ac5568f8d156e175c225408d8dd61bbc5c48691204a045408b8aa7000602340c0818300c22ac455e8a6f050a1a1455f8a8d8dc62ae23aac6c515561d5453780bd1f7e1a1c3548115022e004404b83728eab2a341f980c506e600343aa8aa706e22afa546cab9151a0fec55e8287165a33fe1908ab0951b32541cd8ab28d8b09b416681a71b8e36dc36286c917121bbc546811498f702fc03046e386e21a8e0a08aba86e3033c02b83f300aa33fc0068331156e1b8c2048f1b0b1e0dc45558287016205c40c6818b157a2ac429b86a3155e31ec358865f0e0612f278dc3f306f2120c74dc135154533fe06783f30dc60dd41b9858f090611fc5558aa3157a0a1c0c4840f1b011b8e067805707e61bac3768bf517122efc37d86e318f62abc67f8d4e98f7033c02b827d1efe) (ReplayFast.packedGroup 6 0x29cc0b7800f1572059c553800b1562066455e853b07e6030c0318a6f001a2aec00f8aab02e202b41388aad073a0de455986eb17ea1bfc37d85070832107433483d50c0e37ca0b7c01f20662aaa005c00f1572059c55383f30186007c55582752066002a0b3c00f15720fcc00f8aab019e061c0c6818b14de2a9455e8ab1017e122438c400d801e2ae41f9801f1556120c0068aa7019e061c0c58a6f154a2ac405f8718801b120c0078ab907e6007c555805302e2030c29e81670d622f7c37786fd0e060dcc1bc8db9097a0034374826d1ff9003e00f8aab157e085c0074167803e2aac81286a302dd003e1a78abf001e29bc00f8aab073e2a8c0ca8ab10d12059a1cfc39f001e29bc046810f028d0e7e007839f14dd0d3e36486ef157e003c537801f15560e7c1ca839b15762ad4559858f1b9a11fc241834f15791a262c78ae6869f065c551400f957e007c5558219001e02ec5538189030e062c5518aa515620b445968c1717120014810400f801e007c555821902e20d3c55a858f1f6a09d455883710d450d3e1a78ab700fa007c555821915ae2af400785c315761a2461087548d1301f400f8aab0d0e1a2c3548d2f156206540c88aa319162a922e1c01f1556086456b8abd00d21a1c34586a91a5e2ac40ca819115462a9424080df1d6d0d3e00f8aab0432003c1c68ab300d200cc344868f0d761c042bb827104da2ab455785d7069e332a2bbc01f1556014c0b88bd500f22a940c781910d950d3e1c3858d071a2acc1c98abb1c820f3c2158e1d179a06bc2bb85c31cb20d3a5e6c0ab04ad003e00f8aab0432024456b8abd07f62ad40078c9095af007c5558171032e06645518ac515611b2e5428ab082df0b44558400f97961aa404c801f155605bc2c6869303ca07a455681a5001e1b2c55182d11562062c0cc8aa7157a1c4c240839315751b2e0558197157a0fe42c3cab70bae095a0b7c6a90d96024400f8aab02e2161c558816f157a065c5628aa28b0f062c0ca819103322a9c55180df157a1c4c1fc847d1f6e2ada0b7c0910132007c5558171015a13e41fc8ab706763edc542818f154a34c46d585c7155a06ac7d4401f82de161c3548ad7155e08cc00f8ab1207e062409a8b2c8183030405e876d954e0234537401f8b0e1aa43b68171032a06443518aa301be2ad4089801f17b92b5e1938321154e062c55846a382e206540c881991546037c6cf8abc8b0f05bc34386a30b0e29ba351cabf02de1a8c56b8aaf045e32b45544ad7817a3f223b6c16f0eda29bc5f9822f155e2afc05e8ad702de2fcc1178aaf05862f325f9c76d14de0b0c3518aa90062019c34386a9166a2ac416186a9207e2cb60c4818716592f363548cff166b06540c88b2d979a2a8a3b6c16f0b0f02345968aa682df371c0b7437197121a34034416f9b2e2a8c35181b9035a05bc59a84cb073a0dc455f85870aee20da0b7c16f17e62a8a0b7cd97154e062c5588187154a1a8c0da8aad05ea05bc3b64bf394de1a8c05d8d97035a2aa401880610d0e1aa41e981710322007c06f811286e30e5c55a8489157a06641b88ab0966b02340a346a381563a6c59a8f910d452cd674d8bf3166a2a8a5f9cfc717e63a6a7e3c209015607fc0d686a297e73f1c0fd810f157e2fcc1148aae9f8f02ac36286a38d462aa274dce9b157d0a861508aae9d3708b45374d97815608047128ab503fe0b0c2c681711d362af41fd8dc7154612246cb4dc7832a06246e34f8f957a3a6e0cc818d1b8f0f4c5534d97822e363e35886ef1ae712241bc4cd598f22a9a663c6870d52331a596c23316592f365e68aa4996b0e345594c79864a2aba3aac38f1565007e0da8aad035a2aa400f8c790b4e06a43aa8ab498f306d455681ad155211f4013801f18a62ad42448483157a2aec20786a50cea06640db8d372082036a629c40d071530f606c84031885303e10c858f19a92fce551808d154e08341198279058608042c681471bee0e7c1cb8ab315722ad419583f306ea1bac5c48bcd022e2a942448abd0326103c3534b35811a2a9c546c2d907a51b8e1108aa88db300c463d86910dfa1a1c3738409081e2adc55e8f8d08fe122455d8aa30db22f9c09b8aa68db3028c13c860705451b3e55186c385b233fa356c08d091d1a8e1118abe86e340fc046cabf0d462ad43718ab9011a0dc209ac2c915450236067813504622aa465a8ab30d462ad455f86e315722a3455880571d360b240464371873e2aea09acabf0d462ad435681411576033c5468ab10cbe0dc409a8aa309060b2440084c90fe90dc655f814115761a8c55a837115720e6c55980cf151a2ac402b82c30d862aa474d808d8302120c811808d0d622abc37782791f1e334455e46c385861a8c55a8abf0d5a050455d80cf151a2ac401f81ad026a076455185730302408c357870118f2163479146ad8d462ad40678abf0412088c1148aa9155e00fc0d68d390dc6076455c839b1ad91a8e06786a3181e3892351c0cf151a2ac41198c3c81cf0e5c55a40cf8d462fcc1048aab157e033c02b8cb515661ab455c84030d862ad419580e7155a35cc1418ab119a231a455e8aa307f60b4459a40e78d5a2ae42018bf30412033c02b80e704fa1b6455746c38d5a314a073caab035609c412184030e6e334463480e68d5b2fcc1048aab157e033c02b8371156a)))) (q (q (ReplayFast.packedGroup 6 0x8c198843d04ae181455686690ce20bd4187862d02ae0b4c167855509bd10f6029800b0b8e0ed426d85470c5a175421e45478ce2128c299451f84e603c45528079011e05f40f08aab00a6009407980f5003a002c058841d0d421bd420c8bd301ba008c55e851f156e13746c382f5155a095c2ea85c70c5a0ed41988ab5094a314a28fcaa5093212f627883cc8933014c2e385d7087b3c54556441d883a2af41fd83f9156a2adc1a6cc53069a40d220ec00b09022ad41f98ab9083a0fdc55b441d883a10d421e867f1a96177431684a30a6112062508c52883309cc0788aa502fa0784555805300f203d4079808f003a002c346809b07de02c420c8abd09020fcc1f88ab5156e12842d18fb689031a340788aa502fa01e404781e11556014c139809b003a002c1f780b108322af455c80c918b6335220ec5ff0c06174c338862c88330fd455c80d920862aba139c01d001602cc05f80b108062ae2134c5c704ae2ab20f0c11d03c109462d085a90c59078607a80f300460d3c10341a99e920ed2047c02304d209440f08207011e2a8c07980f5069d023e134801d001606a4011825103c2081c2f780b10bda07fc1398ab5012a0374047807307ab002c6d08113157a11f424185311576151c0ee408f84d2002c0d4802304a2078410385ef03fe08242f6858d04e62ad404c808f004a005c3588b890dde1a341ba8d7306f2001c198832b157a11f42418061156e2acc2998531157629bc27584ed1a1a3f6c7c88d32864b2ae406c80d3155e3f2453741e184e62ad40d482510132037400582c3056e07842c6859f0bda17bc1a78f2f01ea117c5518533157a363c64341e18586094404a808f04d20374011820104120c94557826f15620b6455181e10d5a29ba192c00b1a7208cc5548a6f022e30f455c42df804a008c5ee85a70ba60adc192427384a20b7c15b827315620b6455180250b4e314c22d8d8d01f509ce15b81a904a200941398aad0b4e1754192cf2f18a50b7e128802317b9046619281188353094413480dd004606a4206840f08122ad455e8ab707aa081c16182df15461224643832597163e3216fc02304a209a41ea820701ea0b7c16c8ab11f0a0c921eac1a90bee16342048ab7081e2af42068ab504a209a406e80230016095c556827315620c7c62282c307671c5c55141a984a202640478269004a005c00e8023001602c412b8aad04d609cc5578ab10d4e29bc1cf858d0b3e169c0d48abf156a2aa45d782c31e760b64627822d01f22a8c0038c3315490e7e2ff829b04010d3e2cf8f6484a32aac1368aaf001609a412886a714de09d4558801d1a2e2a9c1b88ab904e22ab404c808f004a008c12b85d5062a2f3c15b8f2f0cea0d3c2f68abd01ea314c5518f8b156909465558275156209a4005831b04e22ab413480230be609421b8c00b0806311a1a7c6730baa18b21a6c4090ba634c20f0c3710221045e0188209017e017c005811700c2310c34380d50e0a07840ee8aa283c32a9c0f083d2864b09cc55641e1850e002c16c8c5d1e0a2af4334867307ea05e429d850708fa2a3c0dc859f040d0776087814282e30c8c06a8aa6822f103436c8ab48023060402880bf02e2063c343868b0dce1aa408b811108fa00448148ab507e61c3c582858d1a7a2ab20c7c0bf184505c60c08007000600c40888aa90d6234e4377858d0e1e12620b7c2110ead059e35383a481cf1bbc55980bf01862ad41f98db906563254303837508fe163455e8b8314fd030e29e80c3157a0fd4067cd4f157d030e02e83251562411c35240bb881a002c05cc27d0d4d019613e86cc803f02ec611400f80f6096436a400d98422aca005c00f1572002c1fa8f8e8017003c55c817101722a9c00f8ab1032a06440cc8aa301be2af429d800b1576120408986b10e061c1c25e8ba91a59002e0068a6f0016039a00fc0b9207d00360078ab9017e007c555800d00f200040048aa5031e06445518ab11ba2330a006c00f157202fc006801f155605c455f821900ca09d4558819503222a8c55280690d0e1aa464540b9801e2ae405f801f155605c40678189031629bc55180b9156102fe05f80c30ed900362c6800b156a003c55c80ad0156059c537808d154e0e441cb8abf15662aec29e800d00162ad40078ab9003e2aac029817102de3edc23e81dd01361bc437f86f708320f3c25784db0a3e141455e41dd80162ad419d801f155609d41388ab1155a06440cc8daa82df003c55c801f1556014c0b880ab156e0f5419684190df61be437b86e50de61bc41a683b304e22aa42e38aad035e09420b3c167003e2aac13a81e103ba2ac41b88b3482cf163400f8aab02ce2aec55f82190b8600042bb416780162ad400f8aab02e202b4055838f157e2acc10c80331f26003603d807d00f22ab455b8aa51f6e175c0c88fdd0c09002e0078ab9003e2aac1f9800b154606540c48ab1154e09d4061800d14de40cc33d806384322afa006c00f15720fcc0058aa3031e2a9403c8171003e2aac0298189154e030c0ca8ab104ea026c37f86e917ea065c55e80ad015630b4303800d157611fc69683790cd21634301400b801e2ae41f9801f155605c40b38aa70186002c2448abd0332064c5588aa501be09d4168807917b500361ce8abf18fe2aca005c00f1572059c55380c307e6002c5588191154a) (q (ReplayFast.packedGroup 6 0xb0c0884113800a2ad400e800b07f60fcc55e8ab9050e1cdc62d8db6801b053c0028ab500a60074011800b001a0a14139811303fe0b0c15b80fb08be116c06183ef07f602c455e86751df9044e0898ab9001a0a141398053154605ec03c8005156a014404780dd003a002c2018abf01620c9406986870d521bc41fd83d50cea2af2089c1f7001a0a14139858d00a62a8c0bd8079000a2ad4028808f07e61a843778d7318ba2af2073c2c317b5030e0298aa300f205ec033c0dd011e2f6a006cab1000a2ad400e800b050e00341f783f301622ae406480d9154e29fc557400d80a60a1c1398aa302f601e4028808f01ba026c5c4813502210016006849500a62a8c1668004801b014c55180dd004a039c1c5847d01862ae41ca8a6f00ce025c048811317860032033c02501ce030c55c839514de0e34559803300a62afc1c5847d1546037400e800b02e62af40c1811302a62e2405980bd0d1a02c4557806704f20864555417381862ae4073800500a62a8c00e800b02e62abc64c80d91562310c1688aaa82e7030c55c839514de014c551801d0182054c0ba8181154e2ac406486a481870094073838b08b6001416180531546023c00e8173157a124424f80c302fe05d40c0817b154e2ac45528d1701ee2abc31682a70aaa2ab45378abb017e104455f83ab1f92182411583470d1e1b5c380829704b2197c2be85c482ff0094073838b00a6030c53780bf08fa2a8c04780dd0226054c5d28b89156e1a340bf806900c62aaa061c02501ce0e2c0b98abd09222aec23e8053154603740468aa702ea044c35880bb0dfa030c5574173817e104401280e70716116c23e80531546014404780dd09f2060c1fa815314de02341cb8aa7157e2aec25585510eca3ccc5f385390c8e01dc2d9875882a70094073838b08fa04560298aa3011e037408981730ec9039e00282c300a62a8c01180af040e0b345554005881a04545c4868d01ce29bc0028aab02a62abc060903c801b0e34006417f80a6008c1fa8abd17ba0b7c15b8ae91fc203ea0a9c023001605fc13c8c430e2a054c55c400581ce29bc08a8b890d1a1abc5df808f03520014557809102fd039e08a86b10dfa02341ca8391072e2a9c55c8abb01ce02ec5574005811e018c0028060835308440b78005800a078a08ac053154600940d4817b154a03dc07c81ab00a62a8c06e847d022906ae2d1838a8353014c55180dd022105fe13e80531546023c06e801d001602c435380b301aa29bc553817502222f6c0b9cb8900021d220a9c3f1156e169c16f839e826b014c09a40f18d721b4c35a8bf703560b44123828f03c5014e04780dd004a03c407980f5154a01e40a9817304fa0a241418287155e2ac45568aab01820bd402981a902fe2ad42408abd069a2adc6c383f9179105fe0a9827d155e0a1c555820f05122ac41418aad193a054c1438aab00a603c4552828915620a0c55682f5035609f455780c102e602bc03c808f01ba00943608bf70d7e1acc374824b02ae0fdc2e3817e8353054c1438aab05062ab40d5827d155e03041448ab1015e03c455280f501e6023c2c685a3156a2afc109830f0d8e07920bfc4db079a2ada0bec28519fd05ce0a980a101e22a9400e817f02fa2af43528ab082a70b7400e800b035202c405981eb15620784555805301e22a9403c80f501e6023c012825703d2171c1678ab702e609a420e862d0baa0c7455682c3025206ac62486c117ee1afc37986e90496054c17b4269801607ac1348ab082e7002c07980f503d62ac40f482cf156e16342d1817315690b3e2e982690c5907a612b82dd003a002c0d480b1016607ac55881e1155603d407980f1011e00947a186010b1a168c3038ab502e62adc25e83c9079e10d462e8ab905860fcc20d8c7303d105ce16e801d001606a405880b303c22aac0788aa5011e0fdc7da8173154e023433d8a6e84af0b7400e800b035202c405981eb15620784555805301e22a9403c80f501e6023c01280230cd219cc33a862d157a05fc1678ab707f2137404d869f0d421bfc5df86f50a1211f417b8257155a1a6c62442f78b8e159c1da8c5306622ad216ec1a903c22aac1698abe859f174c25e42698ce60b7418e41a983c22aac10281a9081a2ad20d4c1e1155609cc0d48aad03560fbc02980f1154a01e404780dd081e102455e8ab702fe026c374844917a62fd42c885931b0e3e3417b84850c3d06a60788aa5035205fc2078abc83530fbc0f08aab00a603c45528079011e1a8437a83ef004610342078409156a2af455b84dd066206a20f5c1e11556014c0788aa500f2023c06e802302fa09cc20c8bd303d60fbc206840f08121a8455a8abd156e1bd426e8d8706620bd413483b483d710645e9827301e22a940be81e1155601e407a80f3011e008c00581eb0b1a168c55a8abf05a60c3c5568257059e171c2eb8abd156e0fec26e8c0a861f05f404780dd004a06ac17a8b730d26055c1fb86c109b62adc35f83cd0b8e092a169c00b0426086455786a714dd0b3e12b85d50bae18b427a854683d7007400580b108322f4c13980f1154a05f40f08aab01ea03cc06e80250046107428f82cf156e126412b8b87155a136c0f542cf804a147c2408ab504e603c45528079011e05f40f08aab00a603cc07a801d001602c420e86a10dea106436e8bd301ba) (ReplayFast.packedGroup 6 0x23c55c417f811a05fc5534113957e023455380570016181c0328aaf0c1206ac55c406580ca09f4152405580ca2afc0468aa700ae002c1438faf1a7a1b141068aad1552044c0588403157201543038609054101560468aa708062ae42078abd017e01ec05d8ab500aa0194616826b1e9e2aba089c07b01762ad402a8abf016603440698aaf157209ac12c821f07e63bda05dc0bb155e044c0698ab9011a411c5534179a08a2a8a089c40d00ae002c058808d154e0a2455880bb18f101963568aaf0016015c08980bf00c9044e3568aaf046a2aa41198aab034e03441048abf011a2a9c02b80050016044c35383ef02f202541b8827504e22ae45588aad017602e42078683156a2adc55e83310a760dd437586ed0dfe2efc0f382c31e36141c282866909ba300c5524179957e002c3568aaf02261a9c1f78233155608240468aa70176103c55a8abd0b1e05e47da41138d5a044a0d5c403016205fe1448a7e82e709b41f9858f1a9e1bec5fa8bf7191902e620480b882af0234553853d206d023e55a8aab04da02fc1f78409081e2adc55e808f20663ed2047c17903062a9c551808d011e29bc6128f8c801f0a2c2048ab7081e2af4198807d00aa02fc1f781db035a06d45548aad04d6382c007869f0dd218243698bf504920dcc1ba85c9090e165a0a9c183030a071a08bc40d0229017e2058115022e2aec205805b00160a1c02f80b0822f102c1c7849115663edc0198ab7157e0454557822b0c122eea08ac00b188603c669c8aa901b22ae407881171bb903c606a8aa701e22a3455140f19a722aa406a8aa7036e2ab419181b50cf22ac202fcaaf00be12cc050812b06422ac416c8148803f00c4059801f00c22a9c10e80d5155d037e002800b08fa120c55182d90259037610880c10d1601a2063caa303022a12061c5610b11024654f8a6e811f11fc7a0405384f2389455a82010656014a033c22d157d014e2c6805b00162afc0298065803a2ae2029c0bf07e6313a028c00d157a0fec55a8393021e051200ec0d900c900365378091012e026400e800b1f86003200ec05b1fd100365538aaf14fe2a9c537801d15560fbc005800d016219d402880531b522adc1fb8ab50b4e10ec642405380160fbc33a853108fa0034048800501be1c4c18f8b8905aa0b6c34682272075014600589be803b024404b80990db5003614382891556366c5584005804a001455a800d154a03dc07c801d07de0fec1fb83f3157a2adc55c84ed079a0f1c2e9862d0ce210ac6d4401d822a030c55e80c701e2019c0298aa3011e037400e8153154d00760028ab500a22aac00e80c3157a3dfc5578157011a29bc8198dd282af014455580c3157a00740ab8aa7011a3dfc5378211155d055e08a80c701862af4078806700a62a8c04780dd02a705d43b24115822a019c0288aab00a62a8c04780dd05120a0c5588aad03020b4462841158182044a033c0c3157a019c06080f1022709f45574067800a2ad40298aa309062aec23e80c3157a054c0298aa300a22aac16680531546023c06e8067018e2f6a033c06700f60a0c556406780a6019c5514051850e030c55e800d154a03e407b80531546023c06e8023001603c4028834f018e081c1618bef03022a4c55840e7841201a2028c0c3157a03c40068aa501f203dc0298aa3011e0374011805114de02345538175069e031c073820680a3001455a80531546120c55d847d0226030c55e80f1011e0374011811500a2054e0ba8181154e2ac409ac40f0cea34da08ac0c3157a00345528025001601f40008ab71846101c27683c70d2214ac1e786fd188101460288bdb0d421a5c16186ef000e081c2c6870e8227030c55e80f1001a2a940028ab500a62a8c028808f003a002c55c8cd108022a9c058817501a629bc08a847d09062aec2a2852b09da2adc03e86f10d0e0c9455f40f1803a002c05980bf0162100455c40c381862abc0298aa30306001455a8489011e037413e82730eca031e011807b00fa161c55640c380a62a8c0c18005156a122404780dd01821d94011807b00fa2ab455b85d71861026e66e8fb306f500360028ab500a62a8c028808f00f205ec09a8aaf01e203042c6800d0d022af2006c0c7156204d4557809b003a002c0608113016200345558053000a2ad4551867501860fcc34280c914de2a9c56f87108187031c5588675026a2abc04d800b15be04d455780c10185031e09a8aaf001a2aac0298aa305a2031a09ac00d1556014c551817b011e002c13e827302261a9c36d8a6e8227014c551817b00f2001455a8051011e0fbc204840f0d422adc55e86ef066212241b940f180a62a8c0068aab059a2abc04d800d1556001455a80531546007400580c7156203c41f783f30d0a02c40648a6f0e222a9a078caaf018e2ac40608053154605ec03c8005156a023c06e800b17de11f42448483157a2aec5c190410c25031e04d80c1001a2aac0618005156a014c551801d00160fbc1f980b11572034c0648a6f1b362a9a04dc0c1001a2aac029814f1ee62a8c0bd8005156a023c06e8025001602bc144828315622ab416882f501e2030c0ab83fb07ee0fcc26d8abd156e2ae41e685f50a66031c22d8bf8801b0074005800d016602fc0608ab900ca2aba006c07900a62a8c0bd808f00a20034089809b171203740118287040e))) (q (q (ReplayFast.packedGroup 6 0x331c0324067800e028402a8a6f041208440ff8aaa80cb001c059805500c229ba009cab100aa29bc004800f1546060400380b305920192008cab100260044555406582222f0c7df40118022002400082c3001e2a8c0c08007016601545378d3b1845004600880071572032406c8cd48023003c551818100aa29bc161801117d22aba00fc1ad0ec50046003805514de003c55182c301e207dc0084013801e076c170400f801e0494009800f000e0154537801f155603c43288066803f001c00980d5001e0154032801f0dce001c00980d91572003c23e83f320660de2033c01f0dce001c009800f08fa028402a8a6f01e22ebc2c68aa90062019c6c48c0d093a069455a82e906f1019e003805514de004c078858d01b22ae406a800f08fa08245f08065829a125c55a401f801e001c02a8a6f0026019455580f10ca21a1c059809d000a007c6108aa915662ebc0d682d70ec50196343805514de085400eca95000d004e0078013156a128455e8497157601545378aaf003a2aac06e86fb00ca2ae41fa8537019d0196557800701ae123a009caaf003a2aac136805514de0844007847d00ca1a1c3738bcb20660794009837680cb01545378aaf00ce00760078125003a2ad424e84a517462f7200ec00f024a2abc00380b301420154537801d0d0e3efc55481ad01ce07fa00ec6e7001e049423e801d157a015400380a100ca1634095406587f61b9c1bc401d801e11f400380a100aa001424d84a3197e2e8c064820707e64122007c005001604b400e8aaf001e1b0c555400f801e2ad4819801d155e09b402a8a6f0422003c55a8005001604b420f8007016619ea00ec00f156a0014005812d083e0b0c00380b300aa29bc00e8ab105b22aac10a80690d0e2f2c36f401d82e2001a007c00f026e2a9c1e980050016003c02a8a6f025a107c003838f026e007406d83b1156e2afc1168fb70b1a2acc0598c210d0e2f2c16182d9155631242268ac6803b0e4c007c00700aa003c064814c801f001c02a801d001e2aba00ec05514de2aec2088005001604b420f80070166028c14580db0342089c03486910dfa033c29b8abd0a6219d467f400f81aa0532003c007156a10340038ab500aa29bc0078aab00fa007455181811562002c02e8b97155a02343438bcb195d00760328007156a017400e800f155601545378211000a002c09682c3011a1a1c5e58c491bca2ab2046c05514de0074007806795560844060806880cb0234558807d000e2ad402e80651546060c3528abc80cb019455c8067000e2ad40078aab003a0154537849709422aec55e853701ba1bec067408d80fa001c55a8181030a05e203ec091155a019c0038ab500ba00740078aab04da015453780c1009e002c04686e900fa2adc2028de48123019c00e800f155609b402a8a6f0182013c03d86e9011b0154537801d001e0374555406580ce001c55a805d003a003c555826d00aa29bc060804f00160ffc55f80b105062ab403d80650dd21a2c0464065800e2ad402e83ff001602c41448ab105062ab402a8a6f003a003c555821102ee01945538c4917822a72033c091157a00740078aab04da030402a8a6f0422019c0638ab1000e2ad402e86a4812300740078aab04da030402a8a6f0422019c0638ab1000e2ad402e800b07ea0fe455c8ab705122f8a046cccf1969019e0038ab500ba0154537801d001e2aac10880c1000a002c20f812d09422af41fa83f915722adc55f8be31f9231c41418687156232945564007800a002c0338097011a001c23e841f0259019e0078aab20660074136805514de0844060867a800f023402c806707ee001c55b4067803a003c555826d00aa29bc10880c12066026a003c0671572002c5f1801d001e2aac02a8a6f04222afc141858f155a1a4c3648bcb0dde1a1c1bb800702dd023600e800f155601540484067803a003c555826d00aa29bc10880c107e640cc33d4065801e0b1c555400f801e05f400e400f801e2ae402d800b0d99003e02d801d00aa29bc0058abf045602c4032840d156a003c2078409040e2af455b82c302a61b3c24481191f1a000c05c4065957e01941c28ab480cb163402a8a6f003a03042048ab717da1bbc3488fc8803b2abc55f805514de002c032858d00ce02ec555805b022a34e455480bf156a007404640bf80aa045c53740bb80ca002c2c78ab504fa3b5a032c06500aa01640058143029213540d140b98dde1a4463d408f97460802046c6d91571019602a8a6f0016007413e8ab9016202fc1f7840d0812103c55a8ab7157a2fb403e86ed17ea2efc032806719ae00c45548d39155634bc349894d1561019e02a8a6f043208945558d3915510196005801d157201545378409156e103455a8bed0dde1a443768bbf17ea01f42078abd07de02fc13e85f700ca2aac2d2808d00ce0182046c05514de0014001803300622acc5548baf035a1d8c16182d70765019602a8a6f001634bc6078adf15610156005805700aa39bc3568aaf04fa01942f280b080ab02ec55a8abf011a2a9c02a8aab0b1e023c05080a30166034406982d3155e2ae40b9826d07e6055c5408fb4811f02ec55a8abf00aa2aac2c7808d154e015c0058113011e2abc00e827d01722ae40588ab707e6103c1988abd06ea2dd45f3408f955602ec55f80570016084c0bf80b10806) (ReplayFast.packedGroup 6 0x14746e28677056a0c4418984ef081233241a18d4b0ba6056c68f80230b3a15c480185fe85b7142c73042d788ae14746e2864d19dd0b4e0c8815285a3291c0ce87d2859f352c27742c79756068a15ac4570a3a371432686771c760a9e0c89010854b124c664816c85431a6443942978bb6314a07bc0f702bd09fe31b8631122509d6177890884e726a45174109820a04240144271823a39fa0eac0d703a9037e32880de84df18ec736426d87763ffa108c4d1042109ae21c88a680cf14d4033416f84f205ba002c0d9000909a62618fd484cb10246f9425f8982343a12ec6691e0d092632c824884af015c5cc424b856e3cda124c6311b7d091e15a8e8c846b17642068de4846713b45c3422b8c46373a113c42b1d7908960858d1284433ac405f421f89a2346a10ec4b91fa1086621d82138756320c1d44211821208361b18476841733f42c1420583f606fa0f5cfbd191e11d20f4c35308e5079e0a884e283cb0c8430641e389aa38620f0c727168233ea0eec19102b907562018008838f01d41c386511b96100c75141b790a20bc452241af88a239f464441458aa60e6c0a241ab945a05443ea41a980fe099a0d3c56118ed063e2ec82830c0506167bf861283070d24237408f85ca0b9c142808e8303054417d417f8aae3e8a0bec2af1d9105ee231861e82f3147422b8d0482ef003c3138d0c82eb12d476940cf8d6e1762064c0cf019105ce31482b7056a39320b8c05d1e7105be119820082af192c33b4153990219da09ac4af16de0e8a08cc18b0346028418a41178b0a3f2a077c0ef1c59045608584750c56114c22a8ee90581044e1578f571de104466d886d081e3117c22e8b6c81cf3ca431640df8996318206ec9a91495033e10b8a8281932a0c10a820b150d031e01380c18506093a05fc4bb0cc102ee2b7800e8173008c00b81d88167132c770409d98be073467e8d6703a9026e2f08c928133157c75f4097855e041c1604095812603f46b08d108127185c2354091855e341c2638ff506350236024803f029101a61578ba080cf18c40338069142d01ee1c38d9080d318c43198a250c6e248431a89e90ea60abc09284c700d22e840d081fb0b3e051c761810300f501f65d58ca680f7041c0144069855e04942638ba11a0e169c35284a880cf019c034807b0a5e18dc48a86351a3a277a03dc63500ce01a44ef83870c6e38ac48a40698bee17e431b80690e623bac28a8ca3070e1314254819500f6329a034c0690a2a328c3178387098a12a46b582d90c4e16aa034c5f90bee18d43a380690cea0c4c058807b937e229a034c6370c6a241431782f1180e20ca033c6350c6618dc48c8a1113c60196651828919460c4c28a875080c7231445b84151125018602d82871ca9001e0038add15a2096456c405f88560fb202ac4fb1415014e4f184ff1421014650989e51459013e311862b05c9007e02d801e806701fc13240318b7a20d2015c4b71da500761a381c119bd004e42b8a3880230664298400f877e1762006c3e518960faa005c6290c420b8a004c28919d5001e0038b3f04ba2caa003c25f04b62c92002c27d0c220a8a001c5fb0c0610242ec4001801e2a8c02a81dd0002001c02a8a6f01aa2abc136826f15562ac40028003043a002455440058002001c06a8aaf04de2ac41358aad04da2aac04c8095001e2a8c0028ab5003a1a1c825847d01be122455d813515790016000826f156209ac556826d1556026404a80070166028c02a8a6f000a169c5b182d505b63b4423e903b20961a1a000c00f1546001c059805514de000404b800d00160322006c00100aa003400380db001e0144551400d8002025c0078aa3000e02cc02a8a6f01b22ae4005cfe900162ad402a8a6f07ea2af42d3805e8017003c551800700aa0fcc1fd8ab90192003455e4009800e02840d682090402194c04e805514de001416a8763044e2acc0298aae8003001c04e805514de0014008801315560004104800305aa0b6c1138221155e2aa40d6801f00a62aca001c20900aa29bc5d886e2800300040078aa302f62a94008800519e900060088013155600040318aaf001e2a8c00380b300aa29bc0278bd50056000c019803117b62acc55482c300f900060078aa3000e02cc050805514de002c04980010012018434386a90d360442009c2050022003c55180070142002c032801303062a4c55e4013840a004c0034065801e2a8c00380b300aa29bc03d807901262ab4552874f1789018e0078aa3000e03545538175002702cc02a8a6f009e2ed2008c00f1546001c059805514de2ac40c080111556018c5624011801e2a8c02a8a6f000e004c55780d5154e004455880b3175e2aa4018806517ae01840048cc680cb01545378baf155200c4003800f1546036455c81810166013c104827f155a2c14345818e8027004402a8a6f002608741088067155206b45554013800e02cc02a8a6f009e003c5518ab10302004c3748bf70de21a1c0328aab05a206a2032c011001e2a8c558818100aa29bc02780070166004c378868700ca2acc034802b00622aa403ec1ad000e028404e805514de0014103858d00523d2c1998ab7156a19f455f4069801e2a8c558818100aa29bc02780070166004c5ea406580aa29bc019806480270044558800f154601ec0008009155a004c55481af00ce)) (q (ReplayFast.packedGroup 6 0x1b7e2d9865f0c9e17b43df819d11760a4c36dc541182a0ca21fbc07d12ea196c178885b00ea1b6436e86db14b60c241bb866f143613e41fb845d1a011b6e03a86dd0db217bc15787c312ea193c36d862709da040c08e82c11ef22bf46ac814301f637ac18984d10346057405180d71da20e9463685371a091b760f781cb04791b6e31685c5083a124c4e389f71436151e0a885468db3074404b45ef8ca6159c0fb8ee704961a0c11e407d946a1b642df85b3109a28c40fb86530bde17c415782e700fa0b8a36cca350b6617b451846d78f8616fc3ba46a381de3a0222cc4590d45045626781148dab10c42a946d38216358a368c5ef0be202c2295c52b02a51b3e1d7844709cf0544273451b8a364052366c11d09291b2e35082c08d93091476d46c79fc602c2362c10b08ea11ec31583471c8e0b02361c64b0d4a18b2360c10b1a211afe2aa84928d77111c0f346b981422de235bc52501611ad653b83d107ae29d2359c51b0ced1ac634282e68d5f09f4151443d832a12c2065c1ef00510226065808880af015c21e46ad80ae379a24dc0570935124e02b849288bb015c22e431f80ae0c7a1fdc05707f5107602b841c88ef015c23b449180ae12421e9c05707a5042602b81088767015c1d9432580ae0c92138c05704e108d602b823483ab015c0ea418580ae0612354c0571cbd033e02b80ce822b015c08a417380ae05ca078c05701e103be02b80ee8d4b015c6d646a380ae3bd2073c05701cd044e02b81128137015c04d46a180ae1d8a34dc0571f29002602b80088d33015c79d469780ae33f2349c057163d1a4602b8fe68d1f015c39b468d80ae3e62345c05719f1027602b809c8d13015c7a5417d80ae05f2343c0571e51108e02b84228d0b015c792442180ae1082341c0571dd11a0602b8c6a8cfb015c6d7467b80ae359a339c05719cd19c602b8d168c8f015c66d461d80ae1a922eac0571709172e02b8b6c8163015c05845c980ae26fa014c0570051171602b8b608b8712cc23745a98ada3b1a2cec19d1f55165e2878d048b27143c7d88f0d09e516460a78dc48b1b09140524587997213ca2bbc6150cc115d61a480bf0c2a15e22a3c4fb1d651516023808700362e1a29ec2ab1ab914ee0118ed48a7309f46de4537801e159c5c1451f877e33cc27945098a1e189c2e984ee8a0f18b4276c0570d6d13ae02b850f07f5138e0d08f7c89bf015c0e58ee90ada124a17cc1a31c09029e287854c814b055c18082f90c3a173202ec62b08f1016e0e98cec80b3110c2ba846880af029402e82ef09da1cac02c8057014e017417780a505e21c84754805b00ae0afc11e40a789aa132c0538b7b0e5e050c07e871e80bb136402e84df0e99017626584e300ba01646f0805719360ea226fc4d909be1d9c31d85070cd9137e26c805b00b2015c26f873905da1c9411e823f0516142425984d10e8a110c275851f0a6b39e40a1451f81fa11aa284c2bf1d51141e02d805906020c2c6eb450589aa3912276c4d102163aa2275c05b00b20c04170873906061cea271c05900ae132c0a544df8c9e364a26ec4b70ccd0a0e31486250c563b3c2d541bb8bb20a0c0dd43ef87de182a26dc565035a1612261c3131fb912f644a88a1096e225a252ca33048a25a2251c4c7202d127e2c181d8880f13ac2038f3e893b2c6456e81631625126e32a84ad160e18ac20e4497851e0a54462427f8c6a09fa21ecb6108f110767618f76846308c417782ed107d08c63fa82f11221082e20e8231007e125c21e8231035a00fc02b8dd9023a082c0ec4497883a08c401f843d092d12663298afc892f107411881ad007e37647a28f6d0b06319223bc10908ed12560ae80fa892718b422ec45f08b9124606f84591c45117622e8028891f123c49a82f10ff1123e17782ed10b912264a383031305121624282ed05e21e5a242c76b05de1de2226c3411ead0c7e313831e887b35b4632441d846206b4791843d083a015c0d6839b073a01c42268653007e0d546b38f250909121e25b84bb1069121608182e5028e1a942a5818b0345120e4a382ed10d9113611881ad007e015c20f81d9023a359a224c86d05261faa21ec231035a107e14381fe883b08c401f8c64831b154c0c6854a883315842f8818e880b11c45c04401886e0e821fdc6770a9a07542a543f9935e291c50484b513b10fde51a89f709fe296a1f9cb6717720b8a198c45f01f501e603c8c34861f0cc418787a087e327ac51c43ef87a2172a1eac457095503864648d27118102061e18080816f299453685ad14b9020628684f2806b00d405b825b01c2059404043d39efe19da1e6c7f7100212ec3f943bb8862184c1f480cb008d0ed60e2857a808f0fa402383e483c7143c0f143b389aa10dc35581850a950ec6327850f0ced0e7e2688742872f18e41c9c4fd0cdd0e3e22281511d6611ac29c8b9e86f7049446b437983163f7207bc0f702ba0644683437789fa2e721bac64d0a2a19dc60c818b02a50dce181818086e330041704269870e09a21a6c4a916fe40321a1c6290c4e04a407d4333809e0a1411543259e4a0c92198c30f18b10cae2638ff4864b19545de9030863f03ec6d6431d89861d2a17dc30305f50c3e18483030f310bde28e8dc50c9a19dc15a82d285d30efc1f442df807e050a16eca3f1c22292a15ac65508ae) (ReplayFast.packedGroup 6 0x4c01b8269006201040cc85e306d10106018801309a217bc1348041020a07ec81482d903aa0e840c583530212051a082c041006e004c01885e70bca13440f086bb07523d7c6ea86a500e20474082868101610786009803109a20e040ea818b03c20e4478e810908e2091a0f0c01303aa04841c0804109a2194c1d5806b0d61075601b803101d7179c2f1831a808300dc2f7801304d200c42ed85e70bca1344216843b03aa07841e58ca7008207ec2cf90290d76052c0a385c507360d140844041806200dc00985e7085206442f2843b194e134402086bb1ebe375435281050419010601b80130062179421d85e7194e13440ea8395029500c600984d1006e17bc13485e3008217942f38031032e0bac7c486bb03f6167c2e2869f09a210dc21485290326114427a87270e96084408286888083004c26880370bde09a4298827102420bac02083a11f120d4c0fd859f01d509c601b85ef002609a429885e50bce1344058807107520eac1c0902905d60d8c5f582708a63176c2f384d1085a10a40f08e7102420bac7c481fb0b3e1aec2e2853101d51aee268806b06c60e9a175c38120520bac31582110d091a7e1d0804106a61a62298c35306890836313820d063d03ae2e28698802700dc07580130bc614c40cc83698bca0da2298c2af0ca6178c57e82e3032e07f42f2803086d3179c018c5310a6602c426a81a10a21004e01b80eb0bde194c2f182af006214141b481fd03f640a42f2859f0d3e0b645d580090d761bdc379801301fa041c178849310221dec1c7884a8d77194c018836903fa00dc2f780eb2052179434f83010bc61aec336469f95fa048405880710df10da601b85e30bce0da2018c0370bde03ac01885e30d7610b437f83010cda1a7c37982f1103e3b4c42f46f78dee344237fc2af0ca62bf4171812103fa10a237ec36f09191be608e82af074a0ea400f81331a2110a6214843b01611bde10581428deb0e0423082508063141401846f3906216f44e5403180621bbc2de86f19df226ea377c82109722092289c12105c100c672c84b7097600c2075c387024a144c07546eb8172118235dc6310c6a1a7e4fd85bd10810da6157865305c62fec173435786d211d4239835702110da622985c502120da423d468183220c7a2d0c6270b4212c21c1c4311cc2061436a40378cb20e0c7e5803706ff049426580750db201dc36e837f09350e0e01b8513070514be1a98028870700dc1c3812501d7037c71584570a5e3472030c4691f0e150a01bc0370b7203ac2d786591f9601841c18115139d0e0e01b85af0b7203ac4ff8443096e018432c84d51f9611a473b8347132210ac68140eb8bde00dc2dc85bd107a01843bb80eb105a1a7c08586e7108e20341c1850310dd03ae2dc85bd101a110c2dc85bd096e0abc73b881b0dce21bc36b81fd01d6211c2818a7a81d710ac26a8edf031a152c0d0850d01610296075815e80c300dc2d785b900c228f432c8fcb13fe1f2403a84b9033a1b6436e8541014a13e427d89cf144213442e28db30d0213ba052c5af0b7227fc22184b90cb2150c2348e7708220d1c4c883e51f6e0e92030c061006e16f42dc85ef10a6029441e438389a21d2c35d8846814b00dc2de85b9014a21bc60283091019029625c819d006e16f42dc880d0fd217b44348541048a13e40524061806e16f42dc85ef0eed00de32c803700c21bac7e5806580ca131409280751f5a06840cf838303e60b845e3823e870713142e480b1070639d2376c1a100111bae01b851300c11b7e28a83fa8a27049406f83870c4e38ac7af85170a2607f405885c900e2372a030c6590dbe3f2c01b84d500ea018432782af00ee1ba661c86ea80ef01d436e86d900ee1ba401446eb99620e9a030c06114b625d418480610dbe349c52746e98206356236fc0610bde1b7a030c0370b6601843748a530c9e27d43df84d509d628642238dc303ce13e41fd46e98b6601844fa865f0cb23f2c03a803709aa16cc08a88bb138a0a4c221846b01fa05346e1819b06120ca2030c061006e1b9e2fc86e58bee1b1e26a851b0b921b1a288c5530a9a14442e440618b7e01842f7883684d7194c0fb82b70db2044a030c5ef00c216fc42f88450a0637fc184880880c300dc26a85bf10be1b940fe81fb00c20b645e8831b17ca06640a584f100d61172030c4990242202466483091bfe13e4135806109e51b9615786d78ca60b8c17386bd8242300234fc4d508a2358c39382470abb0d4c084416382c6098a1fbcefd04d50c9613e8b76856f0adc7ba43078d4a124a0e4c45d022501f60948682806f197c19285bf006e218c36b884d1012194c0ce8df91c12182427c832906020c2433b885e806f17bc01b407780ea1b641fb4037864a16cc2df865f00fa2934518875b00ee1efc6e1819d1bf21824209841711760ca41228f4d060a0c1c13185cd0d3e00dc2ae86bd03910c964ba807d064a1b7e178885a864b0c942f7c65303ee3b9c15780750db20b9c1fbc6dd023a00a2192ca55149e156c52a8d41117901f603e83f70b7e0c9443186d71012159c2f7885f0dbe20dc1578d771af2211441386e382a21c2a36fc65b1cd917be2f68862864b01f41fb86df00ea17bc2b3856d0dc6132c0928d1d0db23eb41928be48bdf01d415786d90bde1b7420e86e38b66196c5298e6d13e9))))) (q (q (q (ReplayFast.packedGroup 6 0x75c70e85c900e2068406d45b78d2a0ab62f983c682fb004c163864f055e05f415685b70c5a075c0e785c101ea07822dbc1d70b0212921b2c6270b090ab600985d102fb004c15782c70ebe05f469980f1055a0c040eb81cf003e1104377864f1ada17041a38355080a03d4234836503361bdc37c436586520bc47ec829310590ab600982af058e1d7c69981d7039e193c2e0817381ea0b920b3c6c70a320fea00fc17d058e193c00985e30bd617a41578ed102e6073c0eb8f2305aa007c18980410c261a9c1d285810495007e2f1864f0bd23b442f5867703c2007c0cb8d810852059c7f54173858e004c2f185d0803f193c2c081730c5a178c0f080f5003e0b8a0bec37f02f90a363548feb016105f60098709055a0a342db817c855b004c3808365055a04a4386c6970b090ab63848013055a1612384c2c70c9e004c2af83871e3e36440fd867b1d72082c26583a68e0f18a40474705810602c237dc5150a9d0cb61968012858f004c19682c68de7161408186968d6712dc4f6439b8b8a1aca163c6f3002617440eb81cf058e13542e084a5020604746fb814903420e6c105854b0c3a0b8209ec13d0a951bce009855f0b0a075c0e78653058e160c26a85c10722040c80f46bb896e20e22f3c82d096e20f22b1c13104550b1e00986f3039e0b1c01f86bb0bcd11de01386fa8633158c2b28108858f11dc1638319053e2a2218cc0130e0a073c35d83190d761c147ac84770e0e0c0438485b310ce213c6028838894b12942c1470b88420fc41d2470990a621bc137883c8e0f0b1c009800b0b051c1616384770d76004c32c8703855e045c16084e90aca0b9c074867b0b151c062c58012858f1aec37981ad00260c6435d82c70de51bfe01285c08df7009400d85c08de7004c2c580130d760d94252858500250b1e0d682010156004c2c185630c420b1a36dc0a1015e10fa35dc0130d76157c32986db07221612377c9af0b7e121e24386ee8db7004c35d836506aa1a1423b86530db61bcc37cc2b70b951bce3298d91070a33b47e28e268db7194c009855f0d760d941aa81fb0052047407686db058e12640c586f68db734cc00946bb9ada004a163c5cb023a040c57e82c7028511de1d984768d67042469246b1833e050a34fc19d1af91a0625d84b7131111de009832d002611dc2e881d7039e179e2528583063319ec08e8103063117462c280970949170633d86970b0516de09482ac86c3162c787867a85d70d8426882ea863337dc18c86b91bee151e5f282e08a8310ec1cd8399029a052435c8c68894b0ab408e869688ef004c2f38d6d06aa34cc32985cb020604746fb8be515f9106e4a884b912a50e461c8820b1b210fd64e184b913650fc67db83e680df051c0a4806f1be10cb6157868c8633080410586b902850bae7b885830c4e159423b42ad8c520ab216ac6970d42160a156c62103c10a362e5856302f9078617382e509b63d12032c0a3015a068a01cc64f06261aca01bcd830775004e01b803903c2004c0328100841b0c2471c4101886e038e26a8e751a060c646414065807201940f040c584160e9a03cc469135901de7db8e968073078403b83f1041a00dc009803914621774519855b116212942e6403987e200dc10680790c66177406287a70e3a1c6c3e084bb0ab616dc3d784430efe1e6c122846908d6187c2e88039055a038c1968100818b00dc10683f103c2004c0ce85b71df601d432785410a8613e420886770bd20c4c3548c75047e090416a8ed105d60e9203cc3f1041a193c01b81e10412004c30386590eb61efc7dc819d1176170438687090df615042a186db018a0a341fa841b00f233921f8c3f10b5e004c01b820d0bba28ec45986c912d5036e04580da87e30fc42a345b7806e078410684c30bd21aa4309843b0d1515763708f1e8a8f08340f0837f002600dc2d785310a8e1ea43d88443055e39dc234846b0f460d1c07e842d18ea0fb45ec82c08a8f067432785b68a6312e425d89ac88e313443a5855d0e4d083610683f180ee0782106c3f1041a25a451c8309175228e2106c1e107e2083477d801308e225e44e589fb00ea1b6436e87c70a62151c50f45318f8e067422e853109f21502298c9fb088601847db84ee88e308342388633200e0fc4137895e841b078401b80751fda0832238c3f1002625cc1f8801314a628c4184863106ee19bc6028a1909f237bc4fa43f183c200dc03a8fed0b5e004c10683f114821f3400985af03c201d4238807713a511c62d78013033a280c25c8037088639dc4ce842d08d201841a38fb707c90fc60f0803700ea3fb410685af00260fc44b58309175101de2688021821601dc1a9802087e318c42d7801304de401c4b0420d80ea132c7d68be51a3907860f08037041a17a42f586c6841b0bc4009820d07e218c4803880887e318c41f841e1802611c4106853103c20bc432780370cbe1dd40ce85b79bf2392436d4531806e004c238820d0bba16bc2de880b10c216bc00985bd1db609143f3447185e2004c23888091e262162238c63100260fc62d785bd200e202a1cac02700360762134ccab02850836106826883c30784426436989a239d2175cc6d003d09c61f88a0e84d3217c2db8a52841b16bc2de886683c316dc51841d588a23f7a082c09f1d9901061898311085100c6228862c8027) (q (ReplayFast.packedGroup 6 0x35b20ffc28709b607fa04cc1d701310c160308fa5001203fe0098b5680c3004c32c858d0b72123c2c685b9002637ec2c685b9002601847d384110cbe17f2030c58d00120fd403a85b9002638c42a085b9002617f430485cf05de248c48484170826110c38f819d1c1203fc03083290a020dbc46a848d060a2f6a2fec2ef1bf2248a2c6c0090b1a0bbc2de458d8012004c7fb80090bfa3e9c4d78fa70012004c71782ef0012004c494890f04de38244a484f91106163446d454185de15022fec4110012004c39c82ef0bf91ce61778df912511c9e39385b31fad1cde32584ea8e6310546fc434d8e620d3447b4731897612e4479472f925212ec47f472b89a2340a393c7c90b5e1f0a392c4b713f91c5647d84b712151c0600989330b5e24ea1efc9930f860f7c45e45bd802624cc2de87fe8d9324a425c890e892319441c380b31de60d441af8029023e1242359ccf119451a2e47c84b7121112a621c8387194614542628c71095118064e384b713ed17f60098541097624a22c5c6350c6e243a20fc41f00f515960a680e90295150600988ff0b7223e2282cc6d0d4112fe201860087eb26bc2dc86f080d70d8c268806b075501261b1804908f507a62e284d108ea13440f4810886cb16bc00d436193c209c21a6c4b7120d09ee1fa84bb13e503ce1d483ab07020db200dc5fd110d002600d80090a0a03cc13d84bf020109ee004801b04f6028c191427b802603cc2828009003609ec19142d5853601cc095c12b047d09ee21d807309a20d94109401b8e2a0026282801b04f60024079810084f7141400d80090bd210dc079872509aa084a00dc01b013a004c079801b0a0a3ebc2f490030cb21214380871d069a0d8416081d7039e022c2e08025071609ec0388feb01aa050c6648a7d0b1e0586576816115922c0a13dc36105aa046413d861318e209a21b0c10702060d84297c1cf0b810b5638e85e90a5e184c34582d506aa150408185cb06c10b562c1858b0c4e18842b281d705aa19dc08d81031641154617787ee8a5f306c345434d8c9a132c1a6809f087601c47f580d50a5d0d36298827b0c2631c462e834c8a633f74345452f8752054c250814a803703cc282801b001204043644009886e14542f484c519462bd4004855080371b2428280f30026006c1b286f10b5e14c435989bc803703cc36485050026006c1b2852e8e43185c31b86331d5e1c84475452f80261c9c2d787030a5e0d244aa89cd11f6366444c472780260bbc38b88e9125e242447c879110fa24c446a8443033a0914709846907a2150a1b2c0750bd20de4354823f0bd604aa00dc5050bd21b2463a86a9053610b4079807506f2006c0438e07068e004c29785af1bfa0bbc43e893106ca2352297c52f0cce3c021bcc4cb06f227c2378ce590de11c963098e6918361a9a390ce77125d1c2631987088037006c629835f00d60e92029c05309fa383238ec62905620acc33d85828e2f004c38b471b89963c2a38cc4370c263074206843709aa39d464f4717924a16bc4914077885a325c1ad807718dd1c5617586c9802603cc32c86c88e27214425d882a8e030bc438046c9891e004c2d785bd0e011a3649284bb11f5141628280f300261a3438785af013a2342346c5050d92027604e82b30d191c3e177893e8d93004c0798ea70d9216bc150866c8d93004c07985fd175114be177890a8a0b03cc0098f3d00260bc43808c291a4d13de22b816d09de332472084a889c30d8c1a9868681bf048c06f44dd83ea10a2252c199032a12a20b1c651070e318a079c0f31a66074c2f180131e7a03cc69981d300260a0c2f1827f0cda0bc461440f38bc6058c0798013094a0bbc3cc44a581e618c4009865f05de1e443c9877d0f1e1e141878d291c020bf4122839309f21e2c0a78ce30f1a0eb427b40f381e6058e252843700260bbc0b181151f4e1354681890312260d1c26e416380260bbc21b81151f4e1354282838305423c6418488cb00562332079c4e10cbe129400982ef02c60c840798d5f038231d429740f380ea357c08584d104220c8c11f81cb03a2052404f85c5025a03cc1a744e180261294145865f02c50c8e03a810b09a205340a481890345058e17783230652067449688d3124e21ec17e824502c50c8e19182a109c21c3c4a286c911bd1c3e18490131c8637e438988ce8cb7042c74844a58bc6196c31880130cb2123c2de84a48a0b355c282465b80260bbc387452f802614bc5d489028a5f004c32f865b0a5e1c5449883491cee186c2be47159b8219b449b452f8cda23c2108c0750ca2113c1c39001042202cc779852e8e2710447d3407b8ca201ea388cc3906d91c3e40185bd126d1c2631a863712151c0e17788ea8e030bbc3fd46f788aa172a153c50f054d06ae0d58984854f0a9c33b45d1943e13ec4fd45cd90fa1e441ef88e8850734cc0e781d31ada01342af8651050618b422d86a0894b30a43364365848a11a430d85cc865b094411f428385060e24343401f835a0802009c01f05d6004a00fc32d003d0b3e313850f059d0b1e214861283c3028c151417d84fa08fa06dc313184d007e06d82c70026007c0e782af0c9e05f42c086a11e6a07820bec1d70949007e009801f01b60b1c32782af0cb20d9431685651e461c0a06dc01f058e004c14f817d0bf200e42fb80b11a66) (ReplayFast.packedGroup 6 0x98a0ffc1ff1a410cbe17787f3005a3aba12fc01505de042c19784b30e96097c3c788e710f6245446983af02a209146f4425f821612e412f8659013a08c2197c0090cc20894072c6350cb208c40168708802b0bbc004857705e20d3423e85790ab235346ba8ce9038200ec2a2836901fa0b04154858b005a163432e85270c3e1ca4470887701ca0cbc0e18d490029163639086608b171fdc3f885750fe50da617780090aee15e417883690b16238425d88e68b173f343c488f70d3e21da2bcc2ef001219642478541005a35ec497436985de00243308721012600b43f9434d869a0da22bbc2ef0012196408585490f22248c474848f10fa23540168ce5125e05446bd8e93122d15260858d4d1aea07041a3805d80ba0b021dac6350c2a0bbc00488790e1224241da802d0fe9151646688d311aa15d446545419ce623e2293c4bb08ce35d471a431982160c6228bc10b073d142e25b8660876f10b468142db898e1b5421882db1cc206842a283b689ef131c28a84f7086e405a27bc64d0a2a054a22ac50b09ed0f9e2158edf0a962ffc09d850f08aa0f9a280c89f096e22aa1aec9cb096e27ea113c4d51c3a0d74113842b00be3edc01e83a289bb2d7c45d44cd899a00b408044cd89aa10dc62b8e6918363d3c5ca86a71c0913067db83a288ab2e341d143f58bc604021b3c4cf08ea05340a48455033e04b218cc36706320fd437b84788433028c10c44a986b21a1a251cea511f50e5e47b88fb12060e5c47a44918a4e1ada12ac255121d12364998ec110f9114e0e98e1a840f09e410343199a120c646ce410f8c9a043a227c6210b4110e632686de87bf06b41ef41638c4a058a217c5170945101619b840487eb114c777422189760882088c45702210f7e00c902a86c70abc7a343058f563e843d942ff86a2017a153c3450c4616aa12dc1f1037d058e31582a71f6103ae61c80b380960db2016cfa5016600b4157865303ee0b8c173819501d502ce01683b3005a178c004806b04b601ac01683871f4e02cc2168c6d1f4e132c03a81631a2a40bc34841638ca20e1c7798fa70996041c077869302c6137213bc62b08aa114c34182c0838f09dc685407b86a20d7c073402d8bde00b40e382ff022a162c00486610dce0fd425b807a85ff162c004866105de1b220e3c02d00120bfc1828387038e3e9c0598555082210ac1a3857907bd0c166518515190212a425142ff844a00b4004842f06c60aa42468661087218dc4a0888311b606f412282ff060a0c840b28262885f002478483f5017e113a1b1c225005a12340048363038210ba246c2ef0e5d0fd61fa88fe889f22d4521892914920c344b644398cc2185c31b846b11fd10be32c82c105ee03f4330869d0c6e34fc47f4363801215dc1b144278ad23b1a1b1c0090af638ca1a9c131046d0c9608a88f285d71044307402d8bde00b20b8c6dd005103562878f831ef900b601680d5001205c4175842b1dfe3e9c1a3827f0cc20bbc3458af31ef50bae0048075005a13541758eff074e104421c84270702183c1458d5f047e072c0e881f5005202c40cf856485d7035401684d500ea0d1c192841105d50c96004860f0516357c0e0857f05de17320b8c02d01aa002432584d509d6182c2088eff1cea05c45c68edf0342011a0b8c07502e20bae07981d10096357c1928d1484b709fc1918660805b0354004836305d60d4c1a3802d0966198431a863704ab3b0443c402d879e01d40048d03082210bc307828b0482074412a8087089e2a845758b4704b600b2227c29309790d8e06a800906c612cc26583698cc218d431b8e9d11e6238c2ba890886c701d406a800905d60d4c1a38d03074e0e1421f809f01ae38121a9c3230cc2185430b86350af211a44d5432385de0d32175cfa702e3104430540d5822a01ae08584d100ea052468a81890646035406b8af1047e01ac3958fa706d23ef40b8825085071334215835b0e6a0e841d58b8d007a0f9a13bc36306a60e6a108c1cb00c101ce229810880c307c411c823d037e09dc03982a28013004c00485b30b7e0bbc1088061013a1fea030c06105d6084617780090b6616e4009892f00c2084417780090b7e004c2dc81150ff108461778009002616e42d9892f12460184141800900260bbc2dc89310b6624bc10889090216196c1cf89171d4223a2141c2ef001216e400984bb097223e411289088423113c64b84c1094e23a427c86628013002417782830b7a004c380848d12521e542c6865b0422247446d8733121d12361778009050616f4380811500c1105e0858b2e882701d4681871b06d90fd64ea89db11360c344ab42838026002404e8b5684eb296c2d78a6283ff18a415882b30cf63b12087c4c50dbd03fe223850303cd01860098061050603fc2df865f07e903fe009800900c23e945ab40618026018432c80ff0b72123a07fc00901fe018600980610012104c0ff84d50026002420985410b7201d4009865f021e09d2209c07509aa3c0c32883871f4e1244636842709523a8c3528f691c3e012c2a48cbe83ff018426a81fe860b1e543e787811b321e720ffc0750cbe0024009807b0a82043e7d0866701fa0d1c0a483a7021e1bf203dc2ef121d018600980611f4a0c140ff807a860b00240308fa50dde0c142df83f59f4a004c7728fa5002619641188667068e))) (q (q (ReplayFast.packedGroup 6 0x1bda390c5670be22e3c2ec411b82363324256471992ee091445f464799be191a2fec6b90bf91c5674482a301b20fb2387c12d02851c0e05780a300060a8c0da82368db71b6c4a746fd996202a476846f78d5e3c8411c45bf88fe1abc2df8287046d1bbe53c864704ea1b9e71f8a6a8db723bc4498d99133d0c364bd88c114be2994186893c8d9335d452f432f93ae0cbc4ac443f887e0ea2232c3a5087f1b6c364812a81a7034c21f439785de0e5a1dec46f08ca11a2063c0c707791b7e4b88303125915a60c780af0aa112fe25f83a488ff0284051860288730ea421c8240854f15b479641e18ad20a9a0bec1e1050e05f20f0c60303c204aa23ec47f08f91b564ed8f9f13951b2606c82a2868b0f141a246c59aea273470a89d486fb0cec1be818e8d6f0bbc38a4647802a29e4323469199be1a4234fc97714ba3c4c528469d9fde276200dc01b06ca192234cc2b1040d0c2e4ad83090616233213cc0751abe09e411e469381ae084a103c241040e08f2348c9d7133e3b4c5034667949628344d2817513b9139606e852916861394798464792ee24d452b82ab0c8d122e17785408593258c34e8051088e079c24582c911b5030606085d88c8f25dc0de88be8c3f030c34481ba8c1303742948b1515f62b840b287b70fae38e43dc42758c7a19b205bc275016d17f65bb82408bf30e1c00283a48bdf02ac04f85be838f17140e3436585420d9453c45d189da176c78b45cf94ca28fc27f8a0089af299426b893c84f309e415145cd8bb217c412745a18d0e031c2d045cb8156027c15145bf85463fe22dece7b08d516ae2bf8649069226620eac3c503a9168631483bd0d0d112e74f844b047d16561fc89d914b2060c4d0458b94ce353452c457984da00a22bbcd4d0afe265c3248349139909d613a85b30b72294a1b0c05106c216e44fd8c13143d0d8602885b906c1140e02885028aa3093c0014549878a3eea293c9470fa628ac0c089828a072e744c287d5145a06044a444e58c7a19ba271c0b10b920e141d444cd88de26c44ee87ad137203fc4ac443d9c7e3a0a0ccc6250c56066421e43bd877a176225cc39d047d12b675584f0894f268452c8a6102fe2762139c9a104e62964251c34913b1113e22783ee891b0d4421083a484e309c423f85ad13c2174223fc053144a13ec501427188fa16b4138447d80a62902139c9d91b4a28aa06ec9a901ba09cc27d8a0c88ab23145338983128e0c345364439880634d2218ccb109590856538821502c110967b885ca869b0d3443544238c2610d4212828918e2406c05844178ace0fbe591845900510f4e6c5818e876f094c0df43b581861a2434a43698e1219821b3c2b30259015609982e680a30154028434d903a0ebc424432f848a2272028c9ef1492140c028405593ca0154028431d81ae10fa16dc27d0bfd098e2d6817e84bf193c27542559cc210c4560818d17e105ee2ad8e1108fe165208cc0390a1e161c20483c90b2600940ad40e5807217dc2fc842309c602c2049c7610d4a1a6201bc0930cc1005601b82ef002a039201bc01505de04644768931006e190c74a800905e21ff408a802d11fa24e46698649159a07041a3817b05520bf208cc2ef002a24c401b8643128a00246b884b305e21b143fe88fd005a0d245668938806f0bbc00a803702320bc422987fc823300dc1778015124e24c428b88fd09760bc43fe802d1ca224e201bc2ef002a00dc072c2f1013a1ff201bc01505de23b43c98927001224c42ba88fd0216220401b831d12362364672403785de00540048927121a0ed412f40158232039401b8015001202745ab810f1e7a18c40f2866c8233005401b80e509ee131c21b87190ca235b469983911d75039608c803705de002407282630cc20bc412a809d0fe5098e2668014823300dc00a810b201100de01b82ef002a00241d9848c806f005401b84c702320bbc00485591aea35341a381c104c610e416d834d05fa0aa40bd86311d4e00b479e417b82f6198217ec2c1020e017c6158ede84c700246ba8015006e131c08c82ef08aa0dd4131834910ea2394465878711e2054417e426391c2233443b8d4911e900de08c82ef00120394197826301ca046400a82ef00121564330803706ce095625b825486cf0bbc1a6c8ff059621da131c0e502320bbc0048263065f1a2c330426385de039408c8015001215643308d7509660d1c178822111c21fcc1f788ff086e340a110c4b70692238a08cc0150012042c20b83670cb201d42a4848e802b00541778119065e088425d845305e21fda110c32f002a0464177800905e2198411086330fee00b4492422185e2088433083470c2e18cc23580fd04c638743fd426383a613946904119802a0bbc004865904c615e46ba8347065e0bc408c84b3079a12ec43d8ec1076e1cba08cc26305de15e40048d4d05e2070419786590cc235c46bd86170c5e039423584cb01fa0b043158f85023212143fd84a709f238243fb411989960bbc01680751a2a21fc387902f00ca1ae4323811907a62b3a197c26305de21dc46682f1048a1fcc01684a284c7145c00a425f8972198200ac01505de097c131865905e202741e6426380120bbc00a825f0cc218cc17882630fe200b4381426385de0024330861705e20cbc23580fd0c3207fc2a887d90ed609140de807f0642) (ReplayFast.packedGroup 6 0x35ec33086150c6a27d404a89ac81ef1b64157806901ee07bc20e84ed0c4e040c63343239d82222444c8f13113d0c2e68e806908ae07cc7b18d0080730ec401c850f062233842c34221877e072c06086d9055e137c22e811d1eda34147e0853682f3193c15780390a1e14242c384931b92072c7b5403b807604541b384b3007608840bc82ef0d1508861ba801a82f30d9c01d801b002a17b4259830b0d6e01d4566834702f210ac26083e482f312cc19182ef06d2088419288e110ee111c0bc83d11d690da647a84b712090d9e01d801b002a17b4185810f06d10d2e26a83238036143c27582d7202a188c7d8875d02d63562138c163014e13ac16081c38c4632f47d8403b802a006c2f6803a82f323d446684e70f1100ee050827106160c5c191848b0cba0bbc00d801502f219341e7868d00ea2b34324837902a613e41b3803b017e118c48a81e70f1d00ee01d88f50f1221dc396872903ce070c1a54367936a234a18bc30b0cc218cc31b887f1d8224ea187c36906170c2c17789330b6624ba185c5b90b5e0bbc49d414f85f6053c5ae42a1883612dc25d895c84e3028400d827f05ee09c432e865f05de150434685450aae0a847d188f511ee1e2443b82bb82a23392150c8e1017e239a138c65904e2163213fc7090cb20c8c330827193221c9c17787170e621c02050c0750141090e2708d2282d3143c2cb851f1cd5053e121814f02ed048e52b899514a2383c50e407b8fa205a452240379d4a275a017c9d7113a25646cc8900803701d400d81d31a660d8200dc02f076601d4050802f062e136400d8037085a31d414d804708121aa409182c9183a0d1c1af83510b42174c1df85d704e20afc11781f10cae0a84109852900f612cc220827f01ba2cdc5a98b510b1e135a13fc469072d09c6017807501420c3411e810300da39d426584610ba1048e0178037085a31d414d8047075a13642ed8fa7002a1bba01bc4d9006e09c40178075006e0c2c14d84d90142048c15f81cb057207c432b827518da1b2a13ac00505420e920f8c07509963fec81781a282470a6c03a8207047a2d6c1ef809b000a01b41d24037805e006c03a80a109b2176c13f803703960ae413a86510a0a354a01bc02f00ea176c26c80a1062e006c00a827f1abe08f47a981f1006e0aec13a80750bca048a15dcc6d0576041c1b68689066e11647ef84e4806f00bc2ed84d9061d006e26c8075014200bc53c80150bb600dc00d80fd03820c321b2c1a10135048e120828b0d52048c29a4361839a081a196c027054d0c3634c82c086173fc409542c9885a31d41f6829b007a2f641b2808685433edc629840d004e0cfc7968c1c83d72b8c5a2417d959a1b2207cc11b029900be017807502f902860858d1309a205340a4818903d500be03a802f09aa014413c82bf029a067c27181f50d5e08fa028c4d51fc900be322809d00a20d1c05081c1005e005422a8a790c8e29143e888c301eb06747c0402f81420ae40e881cb057e01ac03a809d00a21c8419a869b06da0f840178e75029a052435c8b7701ea0cb2017c06b01421c8404e81d100a20cd41b683bf07c6072c34d82b9082e159c15f81c10c8a01d41a3831709660b2401786b916ee12e41a7844101f21824164827508d21b52017c529062e050c66480f5005e18b406e862f06c21982050c64500d601d402882791abe08f4050809f01b22ddc0f88b671f4e381425982a105820d9c0a142a1820a027c1a380fd0096040c62686a50bb2161c00a84cc83db1a6c2768568821b0e74103405189b204342fd8075021a07b415f82b90396014426a81490616195c150856d18f90c2e26a81d1023e1a0c128c4ed06fa0e9a0f6c10d07fe01d415d81ed021b01d408641c782b213c2086c051038e043415c84d51a2a05242d183a7031208fc3da8250838f0afc03a810d847a09040fa85cb0b92169c1d24061821a071a028c06100a209c600a8a79061a349c13f405180ea0144030830b06d60ae413886571a2a052403286b918d23b44281c0d7074109c6030830b06d607440e580511a2a052435c811f09da1542028c52d00c20c2c18b84cb00ea0dac0e081cb03a20ae400d80510286046e35c8b770255014632b84b3199204dc150862709da046c294802f01ba01441388368805f2bec58d8b15005e2a5a150c5510c5a02ac7de401b80360a821ffc6f705810c2e03a830a86cb0064103430b857e0aec03081ed8b7e15bc38181ed031d00de1858a79006e12ec45c86de806f0c2c1b2803714f10186030801514f20c3e13f8d5304e909fe00a88c9002a29ac4c38d991295018603a806104fe0eac1d383ff1a2a052435c80d718d109fe030852d062e12cc2d281c10396074415c8721082e01d42d1823f0b4e0d3c1d2834108ba1044625868301ea03e40a182c90336182413a85430a0609fc33085b914710b2618782a114f23e7c13f82c88b47172c13e86af16ee03640a183a50f6a168a2d2c06105820acc03a85fd0482172c2fc870e80c3018415f8075002a29e418b8241047a3d4c2e581f50e2a0a8c051872b070e390427281050b0d018615f82bb0ace018403a8567048208f47a885d90206041c2d28cb700511cae1d28d35048112a62aa857a86d70b0415885be83db174c0f685be84cb0dac25441ed84ca000c0f681be8def18a415885510142)) (q (ReplayFast.packedGroup 6 0x7ac08082490cc21bc4150827b14f611f44d385571f461a020f5c1dd0492019c6888043018a004c005832706d60a8413d84bd0db201d418486dd08963fb411581ea864f10dc60e80ad0a1a10242c342ff8caa0abc36c8d1d024a3d8c20e80ef00520cfc258422b88ba04220eec067001617ac0ee85e909861c120eec067055e344432781dd05ce07a6098823c83bb019c00581ef055e3444081864f0db21bf407580751abe17a41d38d110c9e0abc09982e506261aa207dc22b01f60774170409b885a07440e582af0c260a6c11782410136049c11582e1182203ea07bc327163901f60e881cb055e195420e82e70ada01f2067c11d056e3dbc7b940c581ee031403380cf001607440e582ff03d2090408e82b71ee60b845d5819101350bfe1178c7483d3040c12040f780ce031407b80cf03a2072c0f482fe864b17146aa40f7855e3474034812501ee07cc081845b17a203ea17fc2ff057e033a191c45d06890a9e6298fb7054d0bfe06280cf03a2072c00582ff060a0c2e03a8275047d0c16636836d0d360a9a17fc0cf045e019c0058613041617840628013052e12cc0a68d59031210a2029c2af05ce307c0294297849219820b7c3a502de184a067c0671a220abc062800b0db2040c0d580f7019e0a2e276824103de06fc2168ccd0106011a120c4ed018e00a207bc6d9055e01a40f780f6819f002c0338d110216033c01381ef05fe02cc14b8e86819f019c68886d90206033a0eac0050481033e0ea8029019e0cd419d828a85ff001411c42eb9dfa14cc30e851285173a1c11dc0051abd04f609e854e83ab2d9c33c8f5106a60b820d5c4ed0502188c7ef83c5078600a40f781bf049a0424170813102421aa411b410997a23d8c27840c58bba002a037c5dd0035019e005801b0bba005201dc1d50211002e01d800b00ce00862598020801700ec005802d03ee194c2b3824b055e0b8c73381950bda014c773868280a70abc1718d11178e0da2005c03b0db2019c25982af00161954034812507c607bc24d8cb10051002e01d801300ce01bc062823b0356014c259800b038215dc36c83f702f6021c215835107e20e820bdc1cb0db200a415f828a801700ec009806700de031411d81ab00a61b641578d11001603f4081802900ea0fdc0bd808705fd06ae300835d064a0c8c25b89f482f712cc0bd860b082206ac1a386c51aea385439241ab8aa6152c1d1840b176d05ee124845503560bac0bd89630cd90bae5138305140a03fc4bf41ab94d228b44ed81ab16ca268a11dc06f0476072c01d86d900ce12cc22e82eb0d0609b47dd869b1c823b82175c4b302060a2e08e8d58847700ec062830b00de1b6403382af1a22040c145800b83de08ec2e58f53178e002c0df428b8966004c22e80291f7609b41d68e4107820cd4145860106ba01d41d18411064a1372145c01305d612cc009807500a20e8c20882a3015607cc0b5823709e20a2c27c860f08aa106c4638a7b111911564cc89ff0056273a20dc5571c2229a43a08984854702c40cf8510818b00ec15783e50c9e01bc06281cb03de34441b482a3014617fa062c03b00ce12cc32783e30db20abc1f28013005230e4658841b018a2e8417382e305d60654223c5c90741106e01d864f055e019c25983e30db200a46588c3907ca004c688816705d603bc7e943e3855e040c1f182c087cb193c1888c08864315c424940f789da1072037c06f057e106a037c41b039607041f2803b0db201bc03384b3002603dc1ff84ed00a6154434180ab015e031c299854b0822111c300835d064a0c82223c649064216ac4e743218c1e2d7c1908501115a38e4452441b87ca00ec36c806f00ce344408180f709da105c2a881ef07c2014e124827b05420c2469380530cdd105e0f9827d04750f9601d806f00ce12cc1f282bf03961b641ff840d839611742a4868287ff04741f181490c42082c2a8828905c10f9601d806f06161b640338013055e344408184ed0502188c7dd83bf078a3edc059802903de06fc12682eb07c301d402882a3046d0bae25989af097a01d414982eb07450a0624981ef050206fa037c06700761b6403783e103960afc1f240c5896603121f2c64f09660abc17483e3823a0adc105814887c31b6432782af1a22040c1e8806903de0ba21e8c64f079f13b4174862d004e2e021b4c35305cd0ba62768029196e176415ac5f5049d01be36c864f09660abc0bc82b504ee072c26f845d020604740378c6684ef01d436c82af1a22040c2768493004e07bc11b85390d5e028c06c838b07460ba41b6406780760abc03383690ca600b42b3862d021609da1b4c03b00ce0da40e08013044a0df21d8c27700ae18b437086ca873b393c7ef43978c9e171402b86a1023a319c172831302b90df67ce86610c6a18cc4fa436980761b0403343259e263b04445406780760abc192806703ee389c733802d175606543684067864a0df401d80131ae219841b48619049218cc0338d1d12fa1f341808d5086fb0c9401d830b04920dae0098660864b0c942f6802c864b0c941b4803b002635ec33086150c2e1cfc31a836b038215ec76088ba86d7344407e846b021e26b21b4c03b00260abc6bd86610c2a185c31a836701fa0b040e0857b1ef227d21b3c46b0f5226dc4aa900f137905e60bc8038864b00ec15a80958026) (ReplayFast.packedGroup 6 0x32c095809d07ea070402a82c1056201d43268f210bde08dc0a9852505b5032e02a80f9055e16a40bc81070206032c5d0417980aa0abc2d483e50c9a34440e581d1171e0bdc2f981dd078e17641a1802881f3035c02a800b0256016c6ca807509960b5c0c4841b01f2041c02180a502f216b41fd8413087e0e341fb4179801604ac6ca805500b6035c26582d70312106c5668063081503e603a80f88257089402a40d7821e01566ca80d70216040c083817900ea0154157864f0dba1bf404e80eb074e0e94099804105c901560bc80d702160154005844700ea0d8408d81d503820edc259821905f202ac056812b0c22084a0eac07501ae042c11e8207004e0f7c2f4838b03aa0e921b0c1d306c1111e08081798016035c08580fd02f2027422343d1940e05d4522417982f20d2e157864f07ca059a0bcc05501ae042c005809d069605e213bc97b0f96280451186cf133501566ca80d707a211642ee864f00b60abc081810b020e13b426f849304ee07bc02a44598bba0f4406b800b021602741a580fd088f1654225844708ab28044e8899b02ea28fa225c9f913921c7c51b43d181ae042c081810708960abc1e8444b8bba06ec06b810b00b6002c07e81890b2a106c223c5ad00c5106e4bd87cb14460dcc49e43b18762409c2ab83fb0af5102e25189a087f7409c4c885ad09450fde51587d3134223144c1807f02a22b0a1d8c57d0c36155c23689d0837717d42f986c6831325dc3e28181926a28740c08977060624d206bc00b01ae062415783e51a2234840dd865b1b2a070432783f50bd23b4401983f70d220d1c1d88e8687ef01d425983b1042500ce4ca87c5117e0e5c01943f5867e0fc61a290271bda299c4d08dc113b10cfe52b8a51072e3a920ddc1891a22072c1578d210db20f9432780d703760cfc2f48ed107621c4474343b18c9e0104613842886a7265452b89770f8a28741cb8151075e37a219fc1890c9e0abc1f2800b01ae36540b386d91a22072c0dd81c11a4209f42598d1500ca17fa0b3c4d502cd06ee69083b08313365406b81bb067e196c005835300ea04041868189038212cc08d83b78d221b6c1a4802e872f1c6452b435381ae06ec19f865b001601d41a586db005e0d440e0811b06920d1208dc11b12690d46160862505620acc79085ef046e04b40a981430a421ae4339433f83a634843158629056616247dd83351ca506ee06b800b037636540ff80a1005e0cec19f8075061a07040c484b30d220d2436d418980ea086468a8d5903120be219fc3f503750cee4ca8a5712ee1f1450e86cf13f106ee06b800b014202746ca817985fe00bc19d86db06a2046c1a48e1512f60dcc511411b94ae25dc6cc88be81af046c36c833f1a22016c0dd83530c9e035c1f1840c81af01d436c81791a22072c32782af01ae050c1b3c11d0819035e09b806505d23b4419883a501ae37c20bcc5dd02f10cfe08d81bb1a22072c0e083671b2a193c2ee86d900b60abc005827d09660cfa13ec23504fa28dc50e84fb13f10d9e08d864f1a22072c36c82af09aa0cfe1f182e88377196c68881cb0db20abc1cb411b9b2a046a09ac065067d046e09a805b014201bc03a83670376074408d8d151ab20d4c20686b900ca0094634838b0a05046e050805b026a01bc03a8367037607440e5845d06a6046c0a1875d09ea3edc232427d932a29643318a3683770b0431586250c520ac41598f21037617bc11b83c3025a054c13e867302850d9e00580a100b604d4037807505760d9c0e0823507f237b4139ca0113a212d451f423584e608d46f6902686cf0b0431282b11e420d743578236846b15fc1de8ff30d3904d61a580a100b6135403a8d151ab206840cf812d004a31b409a82350c420fec28c85f50d8d08d611a85f5088d0aee4ca89770f8a28dc50e82bb117d05062ec85f5171d046e0a0811a86bb027c051852a80bb06ec02e85f31b150d4e0e88c6d08190ab615685d880032b2c577800086a3237449a8885123e35244a143458afa337c2ab8a5e867f2df47c1433b8f061f443e584330f890c9e3e585ad0f890bfe53389a114121f4c51586cf13050a5e3598ca3015a3202131c8931182227413188be80c7182c760806284f7122429341dd82ba06440c98676818b00a407780e90955002e04e800a805b185c3198366804330e46d1400b801600842ed802c80cf10b463a829b008d00860ee80c500ce01a40f781f300420c9c688824982060bfa010c0670042077468e800b0bd20dec3388c7483bb002c010807703b907ae74783b683bb002c010806703ba0404054c4b30db210b403a8d030dba084c1a880650aca02a20eec06700260a5c033800b00ea1b74010842d018a0abc32785e91da23a1c1a383510ae218b42208079802619846bd863500f100860ee822503d6019c01081dc83d707ac124836b00cd07ae033864f03ba031415786d9021634440e583b083bb019c13d80c503d60774193c1cb1a3a01a409281f304162f940a1855d05fd09ee0058067002603140ee81c103d6040413d42a183e608bc5d3861284f7092433086f11a9a19244fe821d147507ae03381dd03d6002c26185eb03a2132c214841283d7019c00981dd0c9e0704157837d096605ec03a86e883bb03140338d1103ba07ac32a855d00a607bc0f982fe83d7077403380130016)))) (q (q (q (ReplayFast.packedGroup 6 0x107401482411c9e0ce400640e3816e0bdc005809d04f6038c20d81890b5a3b04442878306e622ba071c00b12f625dc44785ad1d81032e2638374816f02dc06580e300ea040c008826d0db205c2071c0b701960044136864f1a22072c1578d210db20044249868304421b82065c00b01c6042c05b864f0206027407e86d9055e0f940a7834b01ea03e40bd812b02de16f41c783f9116e0f3c06541818c9e059a0a7c0fd02ce0442086c0210b11038e00580b7055e0f943278d111a420704071818b02ce03d407c8ded14120b445238a2b07f23eaa07cc7cb1402288c3998a3e81eb1f1450e89f90e6628da071c39f002102de05b801101c609b407a81030d0503d605b81c10022038c005809d01f2060402cc18b021a053c07a8a611412251c1fc86490c7e0aac02c40f59bda1f2c49e88c1147e0c0c07a414f926a053c08d418b92f625dc6f68982821b04344ac41818cb6038a07cc0b703a2072c071845d1f621d7426a8d58816f02dc07e80110a2e038c04e800b01f2112c0bd8111021a0604504871f148d06060c58a3f0b5a06020c5c19d0e3e22a448883031f01060676088b6821b24040a7802e81f3135413840b781c602dc03a835081c7038c07e800b01f204340bcc11102f205ee3d687b70e3e1ef20bcc12b02de0e3c0a882fb125505be4f3871f142904ae4d889b90e662702088c95912ca1c7c4b7410d81c603e407e8011001613540dd83e7068e0382071c00b013a038c0e0810984f6106c0868ded02120c9a086c41b021a19243e240e381c60b0431282b1056604d403a85ef0e1d038e008842b01c5015602a854a821b106c3248109830225da05bc01105820ac4159842b016e0144023835f0d1103e628b801081c300bc73d846c81af09b419040cb8866291205bc01105820ac402f8f21007a14e411b407d88a6004202dcca30a2a17ac18a818b1cc5015e4608e15117d015666c82128023015400d8057016e004403e82af08ae19540888d4501c2016c08580b301f207cc0848cf719920a94098816d09420e9a05bc3db00350046008805500ae006c15780b70196035c0e581d303a204aa06bc057016e015400d82af0022032c02981ef01ae043431386d9050104367ef8e4f0c59035e296858506aa189c07040cb8016015405b801101fa015c31186211fbe0eb4070833501963b140e080d702de04040bd40cb80ae00443118fdf016e03841e08025075a015400580d709d205bc09480ab021a38fc06581ec82df043422a8d6913ae1f444cf83dd118504a626a8051054503867ef83c90cfe02b40b584f0816f004415f801100aa006c157805b00ae042c05b80eb00a62d9c09482e502de189c2ec8fb701c105be0748fdf012e369a094c1f303de025c11540b780220afc008805500ae042c00d805b0c463f7c1e280b31f6e188405b80e103d20b82070c1ef010608ec0b740b78c460a24084401180ae015400d82af001634440e081cb03a6074432d81d502f20a8400882e70252124a008c055003634440ea800b0382074c02b865b02f20a84080862300220b8466484f1032e12b2008c62f0c46075402a801b1a22074c02b800b03a2072c180822b015602bc0f68025079213bc27c80110202038433780b71d8229b20f6c62f0c463eec0ad83ad09e213e4086866f0dcd075602a805703aa07b400d8d1103a20d9a0f6c01b1a2207440e582af05ce0b940f9822a83ab015400d8d1100ae07440e582af0c4210340ea811d0662056417081f3010608bc16341d5851208aa0e6ccc9024e12b2095c45d073a124a094ccc91f2d01f600d82af1aee115c68881cb03a601f42ae8e4f1f7501f600d8d1103a2072c32a82af00fa137c0f98129045633da091c13105c1043652b8a51072e384a02bc05500ae006c1578ba106f634740f98be481f3006c15f805280af015400d83db0016015c07c8055013a048c08681010255043602a80f90bf5015e0858056819729ac184898080af015400d83db01f2015400d8d1103a6070400580cb00ae040406e810d0065061e7008a0680af015400d80f91a22002c0e981d10396070402b8347068a048a065c0f900aa006c68881d30382002c065817987e21a7a07cc05500360f6c07c82bf02f105ee1d8869e82f3015400d80f902f201d436c81031abe1b7427680291e5a0cd413a417980aa006c005805b01ae03e434f86d9020613b4041841707c204ae06e810d8cce384422a40f981ae015400d805b055e002c68881cb03a20f6c07c8305021a189c276830b023a319c153816f04d2061c0ae410d860a3cb425785df078e32dc31780751d0e04041d3841101ba12cc29f866b149503e606b80550036016c68881d107b6072c0e0800b00ea1a7c11a84b307fe05ec0f6825081af042c065c055003634440e581d1064903167018a5c810707bc0f9855080ab031409580550196020c2f480750996041c1bc84130d5210ec214823f050a14c2062c055019617a406282af07ca130c14640c581ae01540658ffb03e21ae416a40838bd219340e981ff0a5a16140258339010617ac0e684910a6202c406283130219032e6ca80cb00aa1934005812b013a0fd40e080f9055e15746888ba109961b6409281ef005203bc21840f98016032c04e812b067e015401786db069203e407e846d08de111425982d70836385451540f98016) (ReplayFast.packedGroup 6 0x70410f801b002a01f417f809b0526121411882ed00de01d44778415096a37e2012c2c1004a0ecc00280e103c6037a070c39501be143c07084d50a36152c725858681c30b3c070814081bf07040dd8015021100961d982c101be089c0dd800501ca143c07884ef09e21d7426a81470a9632ec0128e4a81cb00540e082ff01360a5417680a11e9a237206fc2c10382001406f801500f9037e160872301be03861e185f50251037e113801b85821c8c0eb81cf0dfe006a06cc86b1aea217206bc48710aa20fc25a882e81ab332427a84f30a463ef2069cc9b0309033e0eb81cf06621702063c2ed1255020e00a80830fd501d645b892b147e01d44c740b7802a0a3c0448f4d014102a6424886b0ef220fc40786cf103902861768942813f21243bc880106e6203a044c97b11ba259c4a7898103be0ebc03f8b3301122b5204ec4d5086e184c73485e918361a9c109409b95b61faa041c86b10023664407407d90d61fac40784491e9901de176894680eb077c03f8ad280df2404176882e80d70efc391405b87420e9c1fe80d280a7297c2d8886a803733342db400d96520e52005c9c10692263a002c00b06fe0012005c01b000a0bdc00680050036178c005805300b60af47d3827901b2357a02dc00d020e040c3528005084e1a8c3418b6904b5014e029801a8017006c002800b1ff61ae40028ffb001a3e9c02d862b01be1a3a02dc00d000a194421382c100b6074434181dd023e0c7a02dc00d05822c8c341400b8036001400685e3194632040ca85cb0322002c15981990712169c34182388017003416081cb03a2002a017c2c10c5a0704254401d99463d540c88c8080170c7c1f74005801a1914006805b000a0abc00e800d03ee192c15b86d9001600bc0e58306805f0abc00681f703d2399a005c00d03ee192c15b86d91a22072c7738028800b00342f1806b000a002c006864b003a014c03780fd0206041c3528077057a1a1c1368d33023600bc03a838108721b6c259818280ef00740068211092501be005806b00a60014006864b003a07fc08d802f00de1b6c136807d05661a0c03b407d803a01ac029800b000a07fc006864b023600bc03a806f0db609b416081cb03a21a0c249845d0aaa01f404d80830eba399427a409b838e054a041c143066230ac64d823307d101f64618a67140e250c3e88a450526110c0ce82c480df002c006834900de0acc03b81c11b820f4203bc075047a09e46af81f5013e2ddc387406f858207040e581d10d7e15f200ec00d003a016e00d82af03ee1b5a00ec00d0c96016c0fb82b700d60074135406b800a01ac006405b80b6001400685e30c960ae41ae827880b7016c00580a1000a0034029809d02f203f401781890c960b040e081d106ba04d40438d1509660ef41a3806e80b7002c0508005001a014c04e817901fa00bc73d81890c961b6c73b84b3026a3452029c5ed001900160068005055e194c0fb805b0db20adc033805303961174049406781ca17b408c405b800a003432982af03ee045415b86d9012600767738460800b016c006801b00163e943258067003a1cdc0b180d50a1e09b4002815702a606447d8845f0d06402c160401d8bc617b413d811b005e39ec03b807d1dbe10ac0d08eff003a09e203ec6430fa20dcc514407793022374447855905260b140cd8ede80cf003400d805b0bda0a0a02dc00d003617b403385f70c96016a033c00b001a006c2f6864b022a027419d802f0db639ec1a48e7701c212cc03a80fd029a05240cf8f83025a326c00b80f280b7143c2c982d302ad003600683db001a365400d4037806e2742008c983118a12240de8a66801b004402d801b055e019c04d807d00ee072c00640778036195405b8d1080cf031c15f80c701fa026c03b806700b6006c157800b00220404054811102f6040c08380cf0af207bc0298621037e020c0f540cf8b7a04aa063c09b0022019c02d801b055e002c68881cb03a20a8408080a9018e15e422e81cd019e0b8414c8422818f037416e853f08223c9c04380470812361204dc09b057e026c008806700b6006c1578103020e06ac145409b8022019c02d801b0136344203bc07700cd02de02981ef03e6092400d400d83a20032033c05b00ce17ea041cbb90245019e008805b0036019c081810709da020c0638683048201d411b870316e1019e02d801b002234440e58067077e0304310822080cf016c00d8d1103a20abc05b86270c4213b403386cc816f006c6888011055e020c0638683023a03ea033c1272039016e06b805b055e193c00880b700ce09b42f482bf0206041c06d86a9005207bc1b440db8c9e036a06bc05b055e193c00880b71a2207fc0e581d101ae019a006c55d0019035e2ee80d680cf016c05b864f055e00442ee8c3700cd01be71b8cb707d5016e00880b700de193402d8c75085a01d4265837905360ea438d81a302a612040a5406f816e004400580ef0bba01bc07e842d00ea0b2401785e904260d1c2e1406f802201bc13680b718ea01d414c829b0bd20c3405886830a460564788406f81ea002c077806f01fa05e2037c0b7002201bc63a842d00ea17a41868bd91b0903d608080b681df02dc03bc0770021038e4bd88dd12b2259c2ab864117f902de05b864d01c60abc03486d9024a07bc7bc810301de00a42658430801b)) (q (ReplayFast.packedGroup 6 0x193c17183111a22087c00681811f960a7c5c781c1056e056c61b85ff014601942018087008e134423d8035068e04540be80d2822b15fc05387bb02c2083c24e400d8022344410f800503b206cc32782af001a0b8c1888b8f073e0ab2088c1ad1e45018e03188c4805b00b402a410988420ea2080c005191103ee2dd87d2806b2d3c57f8b47162e00d457540f9872a1baa079c8931336377c40e40d381a6295a071c995143a0ebc52b40df903a21b442a80df01ae198a070c103020e00a204ec86b013a15ec42e40df909220fc27d885481ab16ec20540d393f2287451b84fb132a27e45b58a1c81a301c405840cb905e1fac3bc881d069a217403f834915c900de236803680fb0a7c544807c814306c4659409b853e21ac06b87eb101e1124071408992de256425a8964810717d42f980b080df21ac2dd8a6680bb20bc4e485bb13b1014e0298a5680372164404801b0fc901663ee850b0fbd006e31980090cc2350c389401594c22b3452c401180361934008851d0cee054c0c8816c802300442f18011003613dc06580150c9a001402e8083044a01bc04d80a10996400c02c80890f721e7c3e58797088a14f2044c1dd01a60bb449e891f0b6206742228151071e35d40f3846709f23e0c5844083800a004406585e90796020c00a8adb01423ebc044824505da24f44778f5d123d032e2ee8010813f205c42188511a8e1f8a044c015111e203c3cf828f011101d63ba87730ee215d43b740118022001404f84828023027c00880050036035403a829505da3b7449a4075900201d42c882fa8023004470e80d1013e032c14a8005090a0bb4477892b01be1054111860e8197032c00d40d181a2001404140d18bda004204fc0d100210076176893c8023007400a8011000a006c00e8297002a038400a80f2803b001404f8483000a007404f80e101e72b6c17680fb1279038642a8801101e1de422483032009027e0028b5705e2001400e809f05de1fec1e68e20813f089400d401d800a027c2418005003600746518c81032a19340ee8faf01c203cc56d40e1853e20044078779089221240a88b01059a2c2a04fc01b000a027c7e580e10822182c5ab40e18c9a14547c186fa813f006c2b08ca3190210bc262900d094901d603a880080ef203c4c185bb12ed006e00d85e300360014068809f010601dc002808301c216ec08d84850446387417680de81c7091459d40e181060a4456d40d18bda0052063c8c513061f4c5338a2b048a05441478b0c8183157c132803081530a7c3f5886b101e1de42248849048a054458640a7909a087441b409f8bda006a04ec5590ab6216204dc015013d01d63bc8373109101ae2d8817e80bb031c42a405990ba0bb449a403b90560164409401b813a0014070803b013a006c1588629000a17740608fcb077e0174068827b1d82026a02ec01b0c4a17d40b3403b813a0014070805d013a001400d862b0c4a080c2ee829f00d6029c01d807515ee033a053c27f00770ac401d824280d701742ee809d000a3f2c03582bb013603e4084405d813a006c002816300ba005419d80a90136028403085b104ed01860e28d4c80bb006c159816302be027415886290c4a0aa431580050bba0ad414f8fcb00c2026c053805d04f60624149810901c62c4c0e28485016f054442440a7857a010c0034061813a006c15881630c4a18ac31480a700c20172053c09d0bba001405b405d800a11d423c805d001a01347ed409d8e3a006a02ac0090cc1006e04e8055014e006a07dc5b50521029e00280fd014e08c407d82ed12021c7c49540fb81ae397441740a784622d641788e5d1dc9028600a80a0813b042c00d40558036015426a80a7038613aa02ac01b057e006c04e843709aa0154355409d8036042c04e800501f5015609d805481f73f2c14f80b704f6026c1498189165603e60e2809e816f08c418784b705e23b9204ec2270036001405b809d09aa03d60538271197a03c47d8409d802a02a404d80f3013a0bfa079c28f083616d430640ef903a1124072c7eb03521de205bc01b057e33b2012c1c5004a0d1202cc8051a92208a012cddf204d006e00282c1004a006c05b80590bba038600a808302360bb44428ddf127901660e0800500ea034402c810881ab203c069c2ed11b903460028b59062d01d67e58dd9038230fc13f80cf00ea27642d58a58819f20bc40e885510ba05d441f40b7819e0e7c0028dd90382196c2ee80151ce2121404d80b70151033e002865b038204247e5806b8e122d64330401b8036400c1608025003617740028dd9038201ac16085dd03ae073c00280d301aa03443098feb04d237c406740df910a23bc14781a881a71bfc72940d19836161c069814304d203442ea406b802a020c738809b016e121200dc02505820704002801b0632037c07080e500d603bc008c983128e0aac00840ef852a0bb444288dd1e9a250a072c0e5046201bc17684b512550396242823105da24ac2ce891e81c3070403e806b013d037e0d380148037009400282c11bb230fc00d865b01be038403b8075852a0394242829f00ea08c417684b51201039614f8295090a0bb403a873111dd038617880df81ae037c4368855103a1cc43bc40df802a1c8c1d680df068e328206fc70916ae19842d9881907b2213a00dc2c1187e001414f80251bb2) (ReplayFast.packedGroup 6 0x4432782af001a036c2f580151a2202041738133026217a4768810b1872042405940158022003400a864f000a17ac00f81d7056e14ba00ac00d0bd6001400a80111a22040c08580970c9e0abc00d85dd07e61a5c0df84928037004432782af003500567878200801b004400680151a3a0e1c33a8e2a802b0054002808704160214632804d005e40a41d3402f810a0044157864f001a021c2f68005002a3194026804501b602e40ad802f006207f403381c1096600e4220806300aa004c067805d006603542344055802a021400685ed0966070402a4087800a00540428011055e036c327800d0bda0b8c5c88311005e00c414f80670382021c04a8a890bee034204ac0d7013600243308f9b014d021e00685ed010a00443278015005e0abc06d82b702b60b8c7338005053e07042598139151219d402a84f300260eb442e8e3f10d5021600882af001a005401780f10ebd015600280550b16183403ec4970891015633086150c6a15ec4fb8ec1114500e6316810109e23e5c2908085016100c6002810b035e0304691402f802a0afc00a802f001a00441578005069e00e407c802f001a0044157801504160d3c327859f0bda00e422085f703fa2d9c00280db02ba160c0188347023a0f8c57e814309660c040cd868f185e1bb46c2846900aa004c06f84970651015614f805501be031c7c0889c80ab198431a8eca8073001410f803518c900be00a800d0022193c157802f0216041c01c8b81080a113465881e080730abc3af8100805f0044157800d0c9e0adc01c8005002a00c41ca84611d1617b414f81c10d86095c3508045151238dc077800900aa00bc0534055801a0044157864f05c60c4437240318abe00c42c14039800a00441578015001a17b432782e306222e3c15b829f01b605740e084250dca01547af838509a202c423d8071068e2a2401c801301510156313856b0d4211e201cc0d90afe029a00ac00d0022344404b8103002a00e40fd81c8807300446888103012e193c15782e300720abc3528113037e117201cc5ed1771005600882af001a025c688810b020634cc07e80db0c9e001400a81fb03fa1a9408980e10042110465885f701620154259803908d6004c02e405580e20e9a01cc0110c9e0abc0068d11002a07ec0708cb103fa2d9c002829f096604fc0088d110206042c07e8097055e036c002811301c21234220804308d6001c3ee82f11139005600882af001a34440858005053e03f432782e31cce0c44099812f0bda094c00a8af701ae026c02a86170c6a11ac41040158cea1532006c011055e036c3278005001a04947ac808f0666344401c807d002a015c031c42107d9015e01e8bff1f59005603e8005002200341128f5900d234f432782af024a023c22b83630372045c68880fd09b6043c01c8063053e0ccc0ed80db068e3b646bf808300e20dbc7d68bff000e021c02b8014810f197417885990fcd01f60028011001a01a469e864f055e0494047845706c6009c0dc803906660ab476c85fe80c70a7c5988b4f168e086c12c87e30ed21f6c3ee838f0fc100e6265800d800a0034088800d00220abc06d864f1a2205ac040809500c609b41dc80391da2020c6bf406380220034040809504be001414f807d1a22042c15780db02d63f2c69e864f0086001c05a8f970c5a110404384bd00c502d603e80111a22193c157810b01d6003404a800501b60a1c81485f301a20e9a04ac011001a020415780db1a2205ac08580fd000a01f469e864f096604fc0998afd011e0c447a28441010e0ee405d84211da20e941a380051f9600de03c817d072e00da043c005053e03f47e58043000e021c6bd846b1131021e13184a681033444085864f000a3c8c29d8ba280fb0034002807d039e3c8a03ec01100b7344404b86f2807307e4070400d800a003401c8fcb00b6004432782af05ce04bc0988133020e042c002829f072a04045448b8104be035c040405b800a3f2c008864f055e0b9c098813302160b8c18882c301920a7c0b380d716622d3c59c8aa1017a2a6a01cc0110c9e0abc173800d025e04c4099810702160adc002829f007203d402d81c1039e2a2406b82e900fa0024040c0f7169d016e00681070022193c15b870c8073004432782af05ce00340988133020e042c15b8039039e00c437e83a68073004432782af001a041c08582b700371a5c086400d80220abc06d864f056e056c171831105ce001468881c1001a021c069803900b6006c04083b91da202c4041c071021102067e581c107ea028c1be401b9f960a7c2598139151201f47ce801a80b70014008864f055e0b8c06d82b702b63444006808701a600e414f8311171e05dc02d803f1512035c040405b800a021c0088d11001a0e5432782af05c6036c15b815b01a600e41888b8f02ee02d4629829f03b206cc04185d900e2016c54484b3010302540674039862200e4040812881a700140088d11010e0e547e5800d055e193c17183110382036c15b8461020200fc022804d18a60e9c25984d50e160df413e408780220abc688864f056e073c0eb80870d2e124a051c2f101ad021e00882af0c9e0adc688800d006234440eb81cf000a1a5c24f40318b020082006c0111a22193c1578005001a00c40d785811a4500360088d11001a00d60268e98801b004400282af01b6))) (q (q (ReplayFast.packedGroup 6 0xa7c03e810b011202b45b380bd95ee21544388e01107d02b65a58b3f05ea2c4c0b580ab015a180a044c96f01122594695898681771eb40958958816b15ec30d855713a209cc23540b390e202a642a826f107d029e07d8778814721c42d88a6481431de44078871107e03fc4244081855e020457e409f8c7218ec41c409d865e3b6c4eb409b888a13f431c83931d660bcc6ad4095940209cc6958a64811b09841978349133e3d344a74085913a1c7c454400b8816002c0428349082a27747ad89b0810b2694695898a80f738f403d400f9a0a003c686810503261ab2041c98b131e253c3d28733131900ee45488c9115e0834447403794d6061c4c04015802a19640068d1d00d20a1418d832b002a0bc400280691a3a0a1432c800d024a004c01b8d1117563d8c14e8bd116ce2ecc0b68007010900c632a86a503f600c201bc573038231947ce84b30119005600a8095006e1964006800500260bc404d84b3013a07042bf8347007609542f38083096e3b043ef408385e23b043ee403b800a0bc404a809b0026005401b809d038215fc1a38d4d0856020c5c9803a813b10ac2598659001a0274028818d0a962fc40234083800a005404a80370136027400981c105e2020c324882881070bc440287dd038212cc1c185e716aa020c1df8720813b12cc1578659001a344404b826d02060384043842b1dbe152c09d8ca90751026e03f836a810f024c3528024806f01fc002803706d502163f687e30fc231541bb4059885a2e4a00ac013012a001400481c100b23e746a6857b0afe155c04285db05e20052042c08508ce020a02cc0050012070403f80870afe0bc402c85e705262d7c13383d7102a12dc4094095802601fc360810b03821984776857e812305340a4812100ca1a4c0d1407f8cb20034002807e8077119c01d4015802a2062045c4d106b60d5c63e81ad08e6158c23d4087801207047ce408585e200ea041c2f11055006e178801a81032eb4173407f8c6218d4178884080f30c045f540759cce1af4171404f82421ac201cc31b009d007e1df83ba802b15ec2bf8557069220a2004c039000a0054004801f05e2344441b80fd0d82010e7d08826807319640028009003e123a015c1e51a4d005600c86c10032004c32c800d000a002400f82f1104e217c02a8631017e2132004c019002a00143608d1101fa002417888131f422052004c019002a00143608659001a004c00f86551a3a01a4092805509960a145b38f6317a238ac5bf83d5070e12bc2ec8e850012198200ac02b0032004c32c8005001a3444360804300ea028c01c8d71002a3e7203acd1101fa1b0432c800d000a004c68e8069053a076c1428b671ec638ac680836f070e11042cd8075000e2262015c0190d8200ac00c80130cb20014178800d00aa20c400d80388057006436080191a2203f40028631002635c4015805505e2016401d82cb0766179a015c0191a220abc3348097020600ac2b38093004a00a41a085cc8057006402a8013000a18c433482f1004e05fc015883880ab347402a828500d101d61a4846c80e31144123847080d701fc6b24039869200e2033c4d509c5015602a809080bb00141b1405b800a3d6202ac4d30019014e1c386f4808302bc20c403b90763e8441540399d62198201bc2f1090d00ce313870680630fbc014862b071212c2017c19f06c900b61df818f08fe100c023402790622244336402583f608147338beb02422f3a00fc05b0031006e32c800d000a20c425b884080331964178800d003200146148ba88033001479e40159062071444f4011833e40540cb8144801b00342f18011002a00342f4812500d217ac15780db0c9e00147ac8d7f011e344422b85dd003210d46c284cb00ad00660028011001a005411280690bd20d8c7ac82af01b60494327808f1a22008c0ad8d3d0bba115c70b810f1e1e03f42208019011603ac00d800901960d4c0798025118201ac44e400985e2002403a801f0976027c403401f8fba00ec413401b805a032c1a9846b13a2377c44e4015801a178c008800d0bd60abc06d864f000a17a4013801f05c60054058804100e2084a00ac011001a006c00a8005004e02e432782af0bd6007c17382e301b6056c0d785e91da204cc09c8137005e00c402083a4806312cc002839503820d1c026839906da31d45ec83e9075a00c40028033013a08543e28d750fa100be2ee800c804f004432782af001a17a476885eb01b600bc01b8d7f004e01c421d83a2804f00443278037000a00342f58201004e17a415780db1afe3444017801502163b4404180b2806f004432782af001a344401785e91da20b9c09883a70022344432782af05ce04c4006802f002a042c2f48c39016610b4109403380f2185c330402f8022193c0068d11055e036c2f48ed10bd604cc09f82e71afe10ec1d280050022003400a864f055e17a47688d1101fa042c06d84b3027e04cc17385eb0402023c2208d7f08761774017834718ea376c1f483ad006e00c6009843d00a500be1ef83a48037005400680110c9e0abc002801b01720e5401784610bba0282017c02f001a004415780050bd6036c08585e9016201c40a68b950d1e184a017c00d002a006c008864f055e00141ca80b90bba028426884608037004400682af0c9e344404082e7026604c42f48ed1074e) (ReplayFast.packedGroup 6 0x11c00a8621005237dc2c1402980160abc16081cf03ae04742e0401580160abc16081d7039e001423b8028802301fc330400b80220f6c0028001001603f402182f107b600040088a51006e001400580fd00c600c400a40638002018c178844a80c720dc426871f104d002e000800507b600cc0088037001a0abc160800b00c60bc40e087c514a229744fc828f035200544ca801f1bc62872031c83710be2174413809f0026142a008c3db001a0014360810b0016133c0888d251f9e2fac0088c008017000400582f1009329744fc80c5180a28da005c837109a217c404885909fe0c24005403787b600dc00280011f96003402482f114a229740158a58809320dc42e8827096e3f2c42f885d013e1982021c83700862172019c7e505e222fa001cd11000a0034157813300660b9c04783331a7a000a01bc00507b60034360810b072a022c268865b009211d423d8c650c46189c01b80af07a617ea02ac7c512ee2874071839702a22c3a019c6210065011e35c81370402151a014c6850052047415b8f4505c900e61998038808b05cc316403f899e0e6c2e2835908e500f646287d30352268201dc3bf1f7500be7958b68802b0e5c7528a56801718e4337400180020154005800107b6001400a802f076600ec03e857303820abc15f803d007e0274022806f00ee37047a68892808b15fc6a6808d118500fe267847b068e15fc66f806e807b15cc05c865309aa014476f842b185e152c02383ed18760d7c33e403b857e15cc1ca80b90ca60abc2b3862d0e4200ec203803d08c20f0c2f88128807b1b4c2678b6f0a9500ee1df839f08c100be1ed8015000a000400582af001a344436080970206021c04986a50052072419e833706821b5c5b385d9007a0034050807d053e00ec0e28b2705fa0232005c00b057e00ba01ec4d5080100be1ed800d000200bc1d985fa805f0004018802e806f0abc7b38080805f005400283db001a002c08885c70ae602e40e08fcb00fa0a7c0318af9151200f401f8add03b236d427681a500062cfc14480ab1696056c0aa8b12801700041ed800d000a344400585fb005e02ac01b86ab025e0dc201bc1f91e4500be302840f080604f2005cd11020600041ed8005002a15cc0058623006e00bc02285491f760f0c070824d0251011605280311f9601f414f8af716261de405b880e805f0f6c0008037012e344408184ed055e00342ec81bf1f6e1a24204802906460bac017828905c204bc39e402f8aa200bc6624037812e344408184ed00020f6c00680051a7a3c8c0fc8003006300bc355400b9a22040c04b86c1055e0034283800b05c60b9c5d5812f026631c42a9400b89da34f479185d90a7607e41e18128800300041ed800d0016049468e8069050a0c6c7b18b6700da3782005c031000201ac00581c1008a0f6c00a800d000a00dc03280891e9a08a405940458ae60014000803100d6002c1ca865307b6005400682af035e176c04a852901ba0284022804d007e08b411482171c6e2a645458a910106394c0fe8e570d69002e1ed8015001a001468886c1006e019407e800b011208a41118f4c80d70f6c00a8031001a0014051806b00e2028c05485b1203228fc1398d2a80e30974006810b0cb6134404880dd08ea082c03c866e80d7005400283db001a028c68886c101fa002c2d880892032380451f403187b60034002857300620e540358d1d00d2016c0d6820b01c202f2035c031038200046a6806b006f0f6c00a800d000a00da035c3db002a00c40e0800d0af618542ab8a650b9e19aa032c8b7119222a4700888e806b00d404a403187b60054000800d000a34443608097020601940928d1d00d20a145d58f63176600c46f7806b00e207142bd857f0aae0d1c7038dba80e31e0c45b88c9113a223c37188ae80d72154438882f10ca212404d880e80cb0f6c00a86c11a2203f40068001000a002c03281c5016a353401bc5db006d019604288b680c71924432400b90aa20bc38f883e80030f6c00280011a3a01a414281250caa0abc0068f6316ce2f9400581fb1dc6113c07082df012d002e0198002800301ac1ed800d000a005400080fd021601ec2dd885510e2035c695883e8003001414f801507b615cc0358fcb001a0abc1608095007e000454480b280030abc1608573000a0f6c006806b1f96025401f804d008a0054053807d038201c40fe80bd09320484664806300ca053400084b3001501960328137063a0eaa04ac65318ca02ec171407180e20e7c01d81a9010501ee52389d90e3e2822035c07b057e0f6c2b9800500f601ac00682af012a02ec01f80ad017b07f416c8f6081773194056ce67032a300204ac2af07b600542b9800500fa0a7c03d806b0ca612641718cc918ca2d9c0228add15f22cfc5a58b1305ea05943cf4037806e06da035c573000a01ec1ca81c1002a0f6c006857b0aae1f2c51f8865118201ac04a808b133501ee002829f002a0f6c03e800d055e344407e80ad017a2eac5cd8bb30216040c04b80870d4a044c0e48679005210141a080dd0bb20fac5a680bb02de01ec1d78082817b194c68883db002a0abc00682e305ca2d9c0fd80e91992042c04b81c9011214a406e8b3d16920bd458840ad9a22001400a83db001a02b4085829f011202f469e8f45050a06e400140ad800a0f6c00a800d1a22)) (q (ReplayFast.packedGroup 5 0x250c1228d2704c2396c00540038006073c676400380022004442828f001a29e400180c30022012c00782c08023030c00882c10206038434483b5065a010412740118ac218ac31282b30c3d000e006894b11ba1e5c53c88850382075c15f82b9035223bc18c82410006240448f86e3125638e4488811f08b60cac24a400f800200344a582b10cda349c31e841f0015001e00088850002200400389470b760a42003c0011002003c2d882290016000400382610bb6250c12288dc801f00044008001000e003c324800a801f00042ed80611285002e005800510c9002e000801c8013000400c4003800624ac00589470bba252c1df800f126a1a540178023001200ea007c8850016251c2ed893d0aae001c2be834700b1002e30381a7128e002c006894a801724d4001892b0cd2002400583471c2a24f42b3800f0ca209b401d801701cd002e6868d05032613e47568b931ade033405885f1127a38442fa894a8013115c1378910800700242ed8003128d00260b4801f005a189c68281691296330431e8d188007221470e89351d8216ec0014007838a000e00288008003002415780011dc6347403481fb09920384006801105810006004800100ba016c787400180121954000805d1a3a01a409281b503f22e8c264800d00723d8c0368e2a8003002432a80050002017402d8069036a344414f84c900063f2c0198057000d002600586530012157c1578d331ada01340e784931bea00343af86a1080a092c0228011841602f2004c005001600246fa801101fa042c1d9806280130024009cd950019002600980090016194c157875f0036038461c8cb11d7200546c8401b8abe0abc0e78024802b082c329855f055e07ec04c849303fa1d7c0768073080a014c00d40138016194c332800d055e002416081cf0016157c3298d6d06aa0e4433d86f9017a0112004c011021603f400582af000a000414f80270086018c00480151ccd0026081800b020e1a940858653055e001400081fb18ca03840e48051014a00842268b671766017c2ec800900a9004600580110c8a0032008c2af0016194c03a80270052004415782c1001607f4105804f00a2019a008c0010092004c37880108053001415782c1006a002a013c6450015006e65084be802b04c4544400b802a0afc00a800b020e1bca00ac3db001a002c15780050582073c0eb8015007e089c1d9802900260bc403f80050cc2006c2f3802b0d76009a014c1c100fa00c401e80290c1a16d446081a90f9500c6072881c8053266c4d285b5005500561ed800d002a00a415782c1028e052435c820b0a8d005600583db001a0abc16081cf000a) (ReplayFast.packedGroup 1 0x4d9000a004c00180011c52001a000c0090001001e004887080070bb410484d905e200060008801001a252c0038935110a29e446e828f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27919 : (runProg 6 (evenMask 217) (s27919,get4 s27919 0) p27919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h58 h61 h64 h69 h76 h90 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5100,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,Z5809,Z966,Z966⟩,(R u71 Z2012 71),(R u119 Z2875 119)⟩,⟨⟨Z268,(R Z5218 u86 86),Z268,Z268⟩,⟨(R u71 Z1169 71),Z6764,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2196,Z3326⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5471,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1553,Z7177,Z1553,Z1553⟩,Z2408,Z3729⟩,⟨⟨(R u7 Z722 7),(R Z5582 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1794 100),Z2596,(R (R Z4934 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z984 28),Z5829,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u100 Z2057 100),(R u121 Z2955 121)⟩,⟨⟨(R u71 Z321 71),(R Z5278 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u86 86),(R Z6879 u116 116),(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2233,Z3390⟩,⟨⟨(R u76 Z525 76),Z5487,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7499 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2441,Z4130⟩,⟨⟨(R u76 Z802 76),Z5750,(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R u100 Z1865 100) u116 116),Z2655,(R (R Z4978 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5164,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5846,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2083,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z342 7),(R Z5305 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z6919,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,(R u100 Z2270 100),Z3500⟩,⟨⟨(R u76 Z590 76),Z5503,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1703 65),Z7656,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4562⟩,⟨⟨Z864,Z5772,Z864,Z864⟩,Z1908,(R Z2689 u36 36),(R Z5043 u78 78)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5183,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5866,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2131,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z392 1),Z5454,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u92 92),Z7006,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3632⟩,⟨⟨Z653,(R Z5554 u93 93),Z653,Z653⟩,(R u100 Z1752 100),(R u121 Z2538 121),Z4699⟩,⟨⟨Z935,Z5790,Z935,Z935⟩,Z1951,(R u119 Z2855 119),(R Z5065 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5109 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5814,Z970,Z970⟩,(R u119 (R u71 Z2019 71) 119),Z2897⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R Z5225 u86 86) u93 93),(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6807,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,Z2207,Z3352⟩,⟨⟨(R u76 Z481 76),Z5475,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u32 Z1557 32),Z7303,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2427,Z3756⟩,⟨⟨(R u71 Z736 71),Z5718,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1805,(R (R Z2611 u118 118) u122 122),(R Z4956 u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5152,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z988 28),Z5833,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u100 Z2062 100),(R u121 Z2962 121)⟩,⟨⟨(R u71 Z329 71),(R Z5283 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z6887,Z1235,Z1235⟩,Z2237,Z3422⟩,⟨⟨Z535,Z5491,Z535,Z535⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z7518,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,Z2448,Z4329⟩,⟨⟨(R u1 Z817 1),Z5754,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R u100 Z1869 100) u116 116),Z2659,(R Z5016 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5170,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5851,Z1046,Z1046⟩,(R u57 Z2100 57),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z362 71),(R Z5312 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1347 28),Z6933,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u100 Z2276 100),Z3506⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5507,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1729,Z7702,Z1729,Z1729⟩,Z2489,Z4594⟩,⟨⟨(R Z888 u26 26),Z5777,(R Z888 u26 26),(R Z888 u26 26)⟩,(R Z1920 u69 69),Z2738,(R Z5048 u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5187,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1129,Z5870,Z1129,Z1129⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3211⟩,⟨⟨(R u65 Z415 65),Z5458,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1392 u92 92),Z7031,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2321 u61 61) u173 173),Z3645⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5566 u93 93),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1756,(R u121 Z2547 121),(R (R Z4904 u78 78) u86 86)⟩,⟨⟨Z942,Z5795,Z942,Z942⟩,(R (R Z1974 u110 110) u118 118),(R u119 Z2859 119),(R Z5070 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5114 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,Z5818,Z976,Z976⟩,Z2030,(R u119 Z2914 119)⟩,⟨⟨(R u7 Z306 7),(R (R Z5234 u86 86) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1195,Z6836,Z1195,Z1195⟩,Z2220,Z3359⟩,⟨⟨(R Z514 u12 12),Z5479,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1597,Z7350,Z1597,Z1597⟩,Z2431,Z3799⟩,⟨⟨(R u71 Z745 71),Z5738,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1848 100),Z2629,(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5156,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,Z5838,Z999,Z999⟩,Z2070,(R u57 Z3019 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5292 u86 86),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6892,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2241,Z3430⟩,⟨⟨(R u76 Z574 76),Z5495,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),(R Z7562 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2452,Z4338⟩,⟨⟨(R u65 Z845 65),Z5759,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1893,Z2670,(R Z5024 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5174,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1072 u69 69) u86 86),Z5855,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,(R u121 Z2115 121),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z366 71),(R Z5423 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z6957 u116 116),Z1358,Z1358⟩,(R u100 (R u76 Z2283 76) 100),Z3522⟩,⟨⟨Z609,(R Z5542 u93 93),Z609,Z609⟩,⟨(R u100 Z1739 100),Z7779,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2505 u128 128),Z4638⟩,⟨⟨(R u90 Z904 90),Z5781,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1925,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5052 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5192,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u7 Z1141 7),Z6715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2171,(R u119 Z3254 119)⟩,⟨⟨(R u65 Z424 65),Z5463,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7061,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R (R Z2344 u110 110) u125 125),Z3661⟩,⟨⟨Z705,(R Z5571 u93 93),Z705,Z705⟩,Z1779,Z2556,(R Z4911 u78 78)⟩,⟨⟨Z947,Z5800,Z947,Z947⟩,(R u7 Z1981 7),(R u119 Z2864 119),Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5143,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z5823,Z980,Z980⟩,(R Z2052 u36 36),(R u57 Z2941 57)⟩,⟨⟨(R u7 Z316 7),(R Z5272 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1215,Z6860,Z1215,Z1215⟩,Z2226,Z3384⟩,⟨⟨Z519,Z5483,Z519,Z519⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z7442 u116 116),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2435,Z3868⟩,⟨⟨(R u71 Z751 71),Z5744,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z1855 100),(R (R Z2638 u55 55) u179 179),(R Z4965 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5160,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5842,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u100 Z2074 100),(R u57 Z3029 57)⟩,⟨⟨(R u7 Z338 7),(R Z5297 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6896,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,Z2248,Z3447⟩,⟨⟨(R u76 Z581 76),Z5499,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1695 65),(R Z7628 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2461,Z4362⟩,⟨⟨(R u65 Z853 65),Z5766,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1899,Z2677,(R Z5034 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5178,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5860,Z1077,Z1077⟩,(R u121 Z2123 121),Z3071⟩,⟨⟨(R u71 Z370 71),(R Z5427 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,(R Z6980 u116 116),Z1384,Z1384⟩,(R u100 (R u76 Z2288 76) 100),Z3551⟩,⟨⟨Z638,(R Z5549 u93 93),Z638,Z638⟩,Z1746,(R u57 Z2512 57),Z4667⟩,⟨⟨(R Z913 u86 86),Z5786,(R Z913 u86 86),(R Z913 u86 86)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z2770 u118 118) u125 125),(R Z5058 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5213 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z6727,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2187 u110 110) u122 122),Z3317⟩,⟨⟨(R u65 Z431 65),Z5467,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7126 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2401,Z3690⟩,⟨⟨(R u7 Z714 7),(R Z5576 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1790 u36 36),(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4919 u78 78)⟩,⟨⟨Z954,Z5805,Z954,Z954⟩,(R u7 Z1992 7),(R u119 Z2869 119),Z5096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5101,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,Z5810,Z967,Z967⟩,(R u119 (R u71 Z2013 71) 119),(R u119 Z2876 119)⟩,⟨⟨Z270,(R Z5219 u86 86),Z270,Z270⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6793,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2198,Z3327⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5472,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u32 Z1554 32),Z7294,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2413,Z3732⟩,⟨⟨(R u7 Z723 7),(R Z5584 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1796 100),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4935 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5149,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z985 28),Z5830,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2058,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z322 71),(R Z5279 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1232 u86 86) u96 96),Z6884,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2234,Z3413⟩,⟨⟨(R u76 Z526 76),Z5488,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7508,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2443,Z4171⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5751,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R u100 Z1866 100),(R u119 Z2656 119),(R Z5007 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5165,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5847,Z1023,Z1023⟩,(R u57 Z2086 57),(R u121 Z3045 121)⟩,⟨⟨(R u7 Z343 7),(R Z5308 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z6924,Z1341,Z1341⟩,(R u76 Z2272 76),Z3501⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5504,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1704 65),Z7657,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4571⟩,⟨⟨Z871,Z5773,Z871,Z871⟩,Z1911,(R Z2690 u36 36),(R Z5044 u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5184,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5867,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2138,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u1 Z395 1),Z5455,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1389 u92 92),(R Z7007 u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3633⟩,⟨⟨Z654,(R Z5556 u93 93),Z654,Z654⟩,(R u100 Z1753 100),(R u121 Z2541 121),Z4703⟩,⟨⟨Z938,Z5791,Z938,Z938⟩,Z1957,(R u119 Z2856 119),(R Z5066 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5110 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z972 28),Z5815,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2021 71),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R Z5229 u86 86) u93 93),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1182,Z6815,Z1182,Z1182⟩,(R Z2212 u171 171),Z3353⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5476,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u32 Z1560 32),Z7321,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2428,Z3757⟩,⟨⟨(R u71 Z739 71),Z5723,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1817,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4957 u78 78)⟩⟩,⟨⟨⟨Z35,Z5153,Z35,Z35⟩,⟨Z989,Z5835,Z989,Z989⟩,(R u100 Z2067 100),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z330 71),(R Z5284 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z6888,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2238,Z3425⟩,⟨⟨Z538,Z5492,Z538,Z538⟩,⟨(R u1 Z1663 1),(R Z7520 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2449,Z4330⟩,⟨⟨(R u1 Z823 1),Z5755,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R u100 Z1870 100) u116 116),(R Z2663 u116 116),(R Z5017 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5171,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z5852,Z1049,Z1049⟩,(R u57 Z2102 57),(R u121 Z3055 121)⟩,⟨⟨(R u71 Z363 71),(R Z5420 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1348 28),Z6938,(R u28 Z1348 28),(R u28 Z1348 28)⟩,(R u100 (R u76 Z2277 76) 100),Z3517⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5508,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1734 u36 36),(R Z7703 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2501 u110 110) u128 128),Z4603⟩,⟨⟨(R u90 Z892 90),Z5778,(R u90 Z892 90),(R u90 Z892 90)⟩,(R Z1921 u69 69),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R Z5049 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5188,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u7 Z1132 7),Z5871,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z418 65),Z5459,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R Z7032 u116 116),Z1393,Z1393⟩,Z2332,Z3647⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5567 u93 93),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1758,(R u121 Z2548 121),(R Z4906 u78 78)⟩,⟨⟨Z943,Z5796,Z943,Z943⟩,(R (R Z1975 u110 110) u118 118),(R u119 Z2860 119),(R Z5071 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5138,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z977,Z5820,Z977,Z977⟩,Z2038,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z308 7),(R Z5266 u86 86),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u32 Z1197 32),(R Z6837 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2222,Z3372⟩,⟨⟨(R Z515 u12 12),Z5480,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1598,(R Z7351 u116 116),Z1598,Z1598⟩,Z2432,Z3823⟩,⟨⟨(R u71 Z746 71),Z5740,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1849 100),Z2633,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5157,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,Z5839,Z1002,Z1002⟩,Z2071,(R u57 Z3020 57)⟩,⟨⟨Z334,(R Z5293 u86 86),Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6893,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2242,Z3443⟩,⟨⟨(R u76 Z576 76),Z5496,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1689 65),Z7582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2453,Z4342⟩,⟨⟨(R u65 Z847 65),Z5760,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1894,Z2671,(R Z5025 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5175,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z5856,(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,(R u121 Z2117 121),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z367 71),(R Z5424 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1359,Z6960,Z1359,Z1359⟩,(R u100 Z2285 100),Z3524⟩,⟨⟨Z615,(R Z5544 u93 93),Z615,Z615⟩,⟨(R u100 Z1740 100),(R Z7794 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2506 u110 110) u128 128),Z4646⟩,⟨⟨(R u90 Z905 90),Z5782,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1928,(R u119 Z2757 119),(R Z5054 u78 78)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z5208 u86 86) u93 93),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u7 Z1143 7),Z6716,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2183 u110 110) u122 122),(R u119 Z3255 119)⟩,⟨⟨(R u65 Z427 65),Z5464,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,Z7069,Z1459,Z1459⟩,(R (R Z2345 u110 110) u125 125),Z3663⟩,⟨⟨(R u7 Z707 7),(R Z5572 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1787 u36 36),Z2560,(R Z4914 u78 78)⟩,⟨⟨Z948,Z5801,Z948,Z948⟩,(R u7 Z1984 7),(R u119 Z2865 119),Z5092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5145,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z981 28),Z5825,(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2053 u36 36),(R u57 Z2945 57)⟩,⟨⟨(R u7 Z317 7),(R Z5274 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1227,Z6869,Z1227,Z1227⟩,Z2228,Z3385⟩,⟨⟨(R u76 Z520 76),Z5484,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1603 u93 93) u96 96),Z7458,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2437,(R Z4097 u78 78)⟩,⟨⟨Z758,Z5745,Z758,Z758⟩,(R u100 Z1857 100),(R (R Z2639 u55 55) u179 179),(R (R Z4973 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5161,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1019 u116 116),Z5843,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u100 Z2075 100),(R u57 Z3030 57)⟩,⟨⟨(R u7 Z339 7),(R Z5298 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6897,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,Z2254,Z3489⟩,⟨⟨(R u76 Z583 76),Z5500,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1698 65),Z7639,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2463,(R Z4414 u93 93)⟩,⟨⟨(R u65 Z854 65),Z5768,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1902,Z2679,(R Z5036 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5180,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5861,Z1079,Z1079⟩,(R u121 Z2125 121),(R u28 Z3080 28)⟩,⟨⟨Z386,(R Z5428 u93 93),Z386,Z386⟩,⟨Z1385,Z6988,Z1385,Z1385⟩,Z2295,Z3609⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R Z5550 u93 93),(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,(R u100 Z1749 100),(R u57 Z2518 57),Z4673⟩,⟨⟨Z917,Z5787,Z917,Z917⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u119 Z2852 119),(R (R Z5059 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5215 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z6732,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2188 u110 110) u122 122),Z3318⟩,⟨⟨Z436,Z5468,Z436,Z436⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7142,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2402,Z3691⟩,⟨⟨(R u7 Z716 7),(R Z5579 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1791,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4920 u78 78)⟩,⟨⟨Z958,Z5806,Z958,Z958⟩,(R u7 Z1995 7),(R u119 Z2872 119),Z5097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5105 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z968,Z5811,Z968,Z968⟩,(R u71 Z2016 71),(R u119 Z2877 119)⟩,⟨⟨Z286,(R Z5220 u86 86),Z286,Z286⟩,⟨(R u71 Z1172 71),Z6802,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2200,Z3328⟩,⟨⟨(R u76 Z470 76),Z5473,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u32 Z1555 32),Z7299,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2423,Z3750⟩,⟨⟨(R u7 Z725 7),(R Z5585 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1797 100),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4952 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5150,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z5831,Z986,Z986⟩,Z2059,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),(R Z5280 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1233 u96 96),Z6885,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2235,Z3415⟩,⟨⟨(R u76 Z529 76),Z5489,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u32 Z1614 32),(R Z7510 u116 116),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2444,Z4182⟩,⟨⟨Z811,Z5752,Z811,Z811⟩,(R (R u100 Z1867 100) u116 116),(R u119 Z2657 119),(R Z5010 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5166,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z5848,Z1032,Z1032⟩,(R u57 Z2089 57),(R u121 Z3046 121)⟩,⟨⟨(R u7 Z344 7),(R Z5310 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1342 28),Z6925,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u100 Z2273 100),Z3503⟩,⟨⟨(R u76 Z594 76),Z5505,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1706,(R Z7658 u116 116),Z1706,Z1706⟩,Z2485,Z4582⟩,⟨⟨Z877,Z5774,Z877,Z877⟩,Z1914,(R Z2692 u36 36),(R Z5045 u78 78)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5185,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5868,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2145,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u1 Z396 1),Z5456,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1390 u92 92),Z7010,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3635⟩,⟨⟨Z657,(R Z5557 u93 93),Z657,Z657⟩,(R u100 Z1754 100),(R u121 Z2542 121),Z4707⟩,⟨⟨Z940,Z5793,Z940,Z940⟩,(R (R Z1971 u110 110) u118 118),(R u119 Z2857 119),(R Z5067 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5112 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,Z5816,Z973,Z973⟩,(R u119 (R u71 Z2022 71) 119),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨(R u7 Z304 7),(R (R Z5232 u86 86) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u32 Z1184 32),(R Z6816 u116 116),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R Z2213 u171 171),Z3355⟩,⟨⟨(R u90 Z486 90),Z5477,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1566,Z7332,Z1566,Z1566⟩,Z2429,Z3793⟩,⟨⟨(R u71 Z740 71),Z5730,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1845 100),Z2613,(R Z4958 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5154,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z990 28),Z5836,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u100 Z2068 100),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z331 71),(R Z5287 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1253 57),Z6889,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2239,Z3427⟩,⟨⟨Z545,Z5493,Z545,Z545⟩,⟨(R u1 Z1666 1),Z7535,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2450,Z4331⟩,⟨⟨(R u65 Z840 65),Z5756,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1871,Z2667,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5172,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1062,Z5853,Z1062,Z1062⟩,Z2105,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z364 71),(R Z5421 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1349 28),Z6939,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 Z2279 100),Z3519⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5539 u93 93),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1735 u36 36),Z7720,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2503 u110 110) u128 128),Z4614⟩,⟨⟨Z894,Z5779,Z894,Z894⟩,(R Z1923 u69 69),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R Z5050 u78 78)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5190,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u7 Z1135 7),Z5872,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z421 65),Z5460,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7055,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2336,Z3649⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5569 u93 93),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1763,(R u121 Z2550 121),(R (R Z4907 u78 78) u93 93)⟩,⟨⟨Z944,Z5797,Z944,Z944⟩,(R (R Z1976 u110 110) u118 118),(R u119 Z2862 119),(R Z5072 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5139,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z978 28),Z5821,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2044,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z314 7),(R Z5268 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u32 Z1200 32),Z6852,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2223,Z3375⟩,⟨⟨(R Z517 u12 12),Z5481,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1600 u93 93) u96 96),Z7367,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2433,Z3854⟩,⟨⟨(R u71 Z748 71),Z5741,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1851 100),(R (R Z2634 u55 55) u179 179),(R Z4963 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5158,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z5840,Z1008,Z1008⟩,Z2072,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z335 7),(R Z5295 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z6894,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2243,Z3445⟩,⟨⟨(R u76 Z577 76),Z5497,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1692 65),(R Z7586 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2454,Z4351⟩,⟨⟨(R u65 Z849 65),Z5761,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1897,Z2673,(R Z5026 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5176,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z5857,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,(R u121 Z2119 121),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z368 71),(R Z5425 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,Z6965,Z1378,Z1378⟩,(R u100 (R u76 Z2286 76) 100),Z3545⟩,⟨⟨Z620,(R Z5546 u93 93),Z620,Z620⟩,(R u100 Z1741 100),Z2507,Z4655⟩,⟨⟨Z906,Z5783,Z906,Z906⟩,Z1931,(R u119 Z2758 119),(R Z5055 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z5211 u86 86),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u7 Z1146 7),Z6725,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2185 u110 110) u122 122),(R u119 Z3257 119)⟩,⟨⟨(R u65 Z428 65),Z5465,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z7074,Z1461,Z1461⟩,(R (R Z2346 u110 110) u125 125),Z3670⟩,⟨⟨(R u7 Z710 7),(R Z5574 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1788 u36 36),Z2563,(R Z4915 u78 78)⟩,⟨⟨Z950,Z5802,Z950,Z950⟩,(R u7 Z1986 7),(R u119 Z2866 119),Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5146,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z5826,Z982,Z982⟩,(R Z2055 u36 36),(R u57 Z2946 57)⟩,⟨⟨(R u71 Z319 71),(R Z5275 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6874,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2230,Z3386⟩,⟨⟨(R u76 Z522 76),Z5485,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1604 u96 96),(R Z7484 u116 116),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2439,(R Z4099 u78 78)⟩,⟨⟨(R u32 Z774 32),Z5746,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u100 Z1859 100),(R u119 Z2651 119),(R (R Z4976 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5162,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5844,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2076,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z340 7),(R Z5300 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1322 90),Z6898,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R (R Z2267 u12 12) u36 36),Z3495⟩,⟨⟨(R u76 Z585 76),Z5501,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1700 65),Z7640,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2472,Z4535⟩,⟨⟨(R u65 Z856 65),Z5769,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1903,Z2681,(R Z5040 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5181,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5862,Z1082,Z1082⟩,(R u121 Z2126 121),(R u28 Z3081 28)⟩,⟨⟨Z387,(R Z5429 u93 93),Z387,Z387⟩,⟨Z1386,(R Z6990 u116 116),Z1386,Z1386⟩,Z2310,Z3610⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R Z5552 u93 93),(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,(R u100 Z1750 100),(R u57 Z2525 57),Z4675⟩,⟨⟨Z924,Z5788,Z924,Z924⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u119 Z2853 119),(R Z5063 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5216 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6733,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2189,Z3322⟩,⟨⟨Z440,Z5469,Z440,Z440⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7158,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2404,Z3696⟩,⟨⟨(R u7 Z719 7),(R Z5580 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1792 100),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4922 u78 78) u86 86)⟩,⟨⟨Z961,Z5807,Z961,Z961⟩,(R u71 Z2007 71),(R u119 Z2873 119),Z5098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5108 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5812,Z969,Z969⟩,(R u71 Z2018 71),Z2878⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R Z5221 u86 86),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z6804 u116 116),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,Z2206,Z3351⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5474,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u32 Z1556 32),Z7300,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2426,Z3754⟩,⟨⟨(R u71 Z733 71),(R Z5586 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1799 100),(R (R Z2610 u116 116) u122 122),(R Z4955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5151,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z987 28),Z5832,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u100 Z2061 100),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z328 71),(R Z5282 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6886,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,Z2236,Z3417⟩,⟨⟨Z531,Z5490,Z531,Z531⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7514,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2446,(R Z4235 u86 86)⟩,⟨⟨(R u1 Z814 1),Z5753,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R u100 Z1868 100) u116 116),(R u119 Z2658 119),(R Z5015 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5169,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5850,Z1044,Z1044⟩,(R u57 Z2095 57),(R u121 Z3047 121)⟩,⟨⟨(R u71 Z361 71),(R Z5311 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1346 28),Z6928,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u76 Z2275 76),Z3505⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5506,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1712,(R Z7683 u116 116),Z1712,Z1712⟩,Z2487,Z4590⟩,⟨⟨Z887,Z5776,Z887,Z887⟩,(R Z1919 u69 69),Z2719,(R Z5046 u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5186,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5869,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2151,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u1 Z398 1),Z5457,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),Z7027,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3642⟩,⟨⟨Z663,(R Z5564 u93 93),Z663,Z663⟩,Z1755,(R u121 Z2544 121),Z4730⟩,⟨⟨Z941,Z5794,Z941,Z941⟩,(R Z1973 u118 118),(R u119 Z2858 119),(R Z5068 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5113 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z975 28),Z5817,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u119 (R u71 Z2023 71) 119),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z305 7),(R (R Z5233 u86 86) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u32 Z1193 32),Z6825,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2217,Z3357⟩,⟨⟨Z493,Z5478,Z493,Z493⟩,⟨Z1579,Z7337,Z1579,Z1579⟩,Z2430,Z3795⟩,⟨⟨(R u71 Z742 71),Z5736,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1846 100),Z2623,(R Z4959 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5155,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,Z5837,Z997,Z997⟩,(R u100 Z2069 100),Z3018⟩,⟨⟨(R u71 Z332 71),(R Z5290 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6890,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2240,Z3428⟩,⟨⟨(R u76 Z573 76),Z5494,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1668 1),(R Z7537 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2451,Z4334⟩,⟨⟨(R u65 Z843 65),Z5758,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1879,Z2668,(R Z5023 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5173,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z5854,(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,(R u121 Z2112 121),(R u121 Z3057 121)⟩,⟨⟨(R u71 Z365 71),(R Z5422 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1352,Z6955,Z1352,Z1352⟩,(R u76 Z2281 76),Z3521⟩,⟨⟨Z599,(R Z5540 u93 93),Z599,Z599⟩,⟨(R Z1738 u36 36),(R Z7728 u116 116),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R Z2504 u110 110) u128 128),Z4631⟩,⟨⟨(R u90 Z899 90),Z5780,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1924,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R Z5051 u78 78)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5191,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1137 7),Z6713,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z422 65),Z5462,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7060,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R Z2342 u110 110) u125 125),Z3651⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5570 u93 93),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1765,(R u121 Z2551 121),(R Z4910 u78 78)⟩,⟨⟨Z945,Z5799,Z945,Z945⟩,Z1977,(R u119 Z2863 119),(R Z5088 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5141,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z979 28),Z5822,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2050,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z315 7),(R Z5270 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,Z6853,Z1205,Z1205⟩,Z2224,Z3382⟩,⟨⟨(R Z518 u12 12),Z5482,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z7393 u116 116),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2434,Z3866⟩,⟨⟨(R u71 Z749 71),Z5743,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z1853 100),(R (R Z2635 u55 55) u179 179),(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5159,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1017 u92 92),Z5841,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u100 Z2073 100),(R u57 Z3022 57)⟩,⟨⟨(R u7 Z337 7),(R Z5296 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z6895,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2245,Z3446⟩,⟨⟨(R u76 Z579 76),Z5498,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1694 65),Z7602,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2459,Z4354⟩,⟨⟨(R u65 Z851 65),Z5763,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1898,Z2675,(R Z5027 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5177,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u69 69) u93 93),Z5858,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R u121 Z2121 121),Z3069⟩,⟨⟨(R u71 Z369 71),(R Z5426 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1381,Z6978,Z1381,Z1381⟩,(R u76 Z2287 76),Z3550⟩,⟨⟨Z625,(R Z5548 u93 93),Z625,Z625⟩,Z1743,(R u57 Z2509 57),Z4666⟩,⟨⟨(R u90 Z910 90),Z5784,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1937,(R u119 Z2761 119),(R Z5056 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5212 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z6726,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2186 u122 122),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),Z5466,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,Z7075,Z1464,Z1464⟩,(R Z2347 u125 125),Z3689⟩,⟨⟨(R u7 Z713 7),(R Z5575 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1789 u36 36),Z2576,(R Z4918 u78 78)⟩,⟨⟨Z952,Z5804,Z952,Z952⟩,(R u7 Z1990 7),(R u119 Z2868 119),Z5095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5147,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,Z5827,Z983,Z983⟩,(R Z2056 u36 36),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z320 71),(R Z5276 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u86 86) u96 96),Z6878,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,Z2232,Z3388⟩,⟨⟨(R u76 Z523 76),Z5486,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1605 u93 93),Z7490,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2440,(R Z4103 u78 78)⟩,⟨⟨(R u76 Z791 76),Z5748,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u100 Z1862 100),(R u119 Z2652 119),(R (R Z4977 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5163,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5845,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2080,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z341 7),(R Z5301 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6899 u116 116),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2269,Z3498⟩,⟨⟨(R u76 Z587 76),Z5502,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1701 65),(R Z7641 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4542⟩,⟨⟨Z859,Z5771,Z859,Z859⟩,Z1905,Z2684,(R Z5042 u78 78)⟩⟩,⟨⟨⟨Z141,Z5182,Z141,Z141⟩,⟨Z1088,Z5864,Z1088,Z1088⟩,(R u121 Z2128 121),(R u28 Z3091 28)⟩,⟨⟨(R u1 Z389 1),(R Z5430 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z7005,Z1387,Z1387⟩,Z2313,Z3613⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R Z5553 u93 93),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,(R u100 Z1751 100),(R u121 Z2535 121),Z4695⟩,⟨⟨Z926,Z5789,Z926,Z926⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u119 Z2854 119),(R Z5064 u86 86)⟩⟩,⟨⟨⟨Z267,(R Z5217 u86 86),Z267,Z267⟩,⟨(R u71 Z1167 71),Z6760,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2194,Z3323⟩,⟨⟨Z447,Z5470,Z447,Z447⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7168 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2407,Z3706⟩,⟨⟨(R u7 Z720 7),(R Z5581 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1793 100),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4931 u78 78) u86 86)⟩,⟨⟨Z964,Z5808,Z964,Z964⟩,(R u71 Z2010 71),(R u119 Z2874 119),Z5099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27919 ok27919)
