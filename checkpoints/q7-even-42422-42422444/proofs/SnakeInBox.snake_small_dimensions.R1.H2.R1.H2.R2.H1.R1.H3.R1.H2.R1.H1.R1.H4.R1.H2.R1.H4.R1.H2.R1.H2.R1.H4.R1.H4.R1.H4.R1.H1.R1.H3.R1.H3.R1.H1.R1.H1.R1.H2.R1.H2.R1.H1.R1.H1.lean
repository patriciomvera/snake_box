import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s41410 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293521) (lf 882786896731209748) (lf 90117)) (node (lf 31338833174565) (lf 109959216431144) (lf 31338833174565) (lf 31338833174565)) (node (lf 860233) (lf 1008923970718318656) (lf 860233) (lf 860233)) (node (lf 132506789404873) (lf 137999044313114) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1663115) (lf 85771235622940) (lf 7010591495007622332442) (lf 1663115)) (node (lf 12819226791) (lf 7822320301741961707564) (lf 12819226791) (lf 12819226791)) (node (lf 1513271053890715720) (lf 1053954471044661324) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 132507124957360) (lf 1130507971215212582) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12147925125) (lf 774704900767809564) (lf 104459510726698) (lf 12147925125)) (node (lf 105015777091735) (lf 1026919679140855860) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 8855491120846208843872) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040505) (lf 1103509466953613406) (lf 1040505) (lf 1040505))) (node (node (lf 990878240020267148) (lf 1035913684256079900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015844192430) (lf 1026922976333267002) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 137998104870924) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 76968632778764) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1044917583901622294) (lf 1204359)) (node (lf 57728186064937) (lf 1080981565829988392) (lf 57728186064937) (lf 57728186064937)) (node (lf 15570903176) (lf 1080989262411497536) (lf 15570903176) (lf 15570903176)) (node (lf 1126030764565946594) (lf 137999044771866) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7527046286980976582794) (lf 98965375615028) (lf 855785088431357984) (lf 7527046286980976582794)) (node (lf 97318457409680) (lf 1008900882584829996) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 8855464092651374805076) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 16845045802) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 810733699129049116) (lf 8781505959779352690736) (lf 14429708439)) (node (lf 35737953558581) (lf 8486340043499488362550) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 1080992561483350122) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 74772696530952) (lf 3326211) (lf 3326211))) (node (node (lf 158336117375009) (lf 819754091852234792) (lf 158336117375009) (lf 158336117375009)) (node (lf 5033730115) (lf 8265105217603160948794) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1130485979774369812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178801) (lf 7453232280287582666764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 8560117995003019984918) (lf 2483134469)) (node (lf 26941055131661) (lf 1080990361923141672) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 8412670170690432434248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 138002265882656) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695919) (lf 126450682822667) (lf 1071946878649974820) (lf 1695919)) (node (lf 12550824099) (lf 837768494790950964) (lf 12550824099) (lf 12550824099)) (node (lf 5973401623) (lf 1008923972329013334) (lf 5973401623) (lf 5973401623)) (node (lf 8523800679) (lf 1103489673193881656) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 963856087936139292) (lf 909828285704781880) (lf 1269787)) (node (lf 32439015923739) (lf 7822320307239519846454) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025162959) (lf 1130494775062216712) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162383) (lf 882780299661443080) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 963870381587218472) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 8855491099955487916090) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526567) (lf 134700107235348) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440955) (lf 8781695091172493295628) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3424627) (lf 8781695096670051434518) (lf 1368199)) (node (lf 1062952877763625100) (lf 819749698234925100) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 1035937873511891016) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 1103489671851704356) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 1008923970718318603) (lf 828753596807315494) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 900818889574252596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1035947769116541018) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 1130514570298343492) (lf 2056379) (lf 2056379))) (node (node (lf 8043492070650799079562) (lf 8265096193911231774748) (lf 8781695118660283990078) (lf 8043492070650799079562)) (node (lf 851282596235411612) (lf 1008906380142968886) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 794657) (lf 1130531058946473992) (lf 794657) (lf 794657)) (node (lf 3162395) (lf 8781316788803793485836) (lf 3162395) (lf 3162395))) (node (node (lf 30239321546787) (lf 112155286831144) (lf 30239321546787) (lf 30239321546787)) (node (lf 8412670172896167502018) (lf 1008918473160097856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500754985) (lf 1130500273559961622) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260743) (lf 828743699054985236) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 8781650059574266019860) (lf 155659)) (node (lf 26940786663433) (lf 112158642372648) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286981) (lf 117656200593472) (lf 5973286981) (lf 5973286981)) (node (lf 128108541542600) (lf 1130494776270176282) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797112474035109892) (lf 116557292929064) (lf 8781532969282489057306) (lf 9887797112474035109892)) (node (lf 35737416622121) (lf 900814491930394668) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 8265105231896812109908) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 137999850078246) (lf 974899) (lf 974899))) (node (node (lf 117110136283269) (lf 1026906483658653724) (lf 127550328864810) (lf 117110136283269)) (node (lf 105015642841239) (lf 1053941277307781172) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371)) (node (lf 991345) (lf 5460866824533992112136) (lf 991345) (lf 991345))) (node (node (lf 990895282651824268) (lf 1080949680529866780) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 860289795624386718) (lf 102262634971194) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139264581) (lf 1103489670241091596) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309863) (lf 909804095509102604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3277151) (lf 855766396733571094) (lf 1335435)) (node (lf 89464347826474012186542088) (lf 1080983764853276712) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 58829979623499) (lf 1080990361923141696) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 134701180551200) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187975) (lf 100064887291958) (lf 999903577189629984) (lf 1187975)) (node (lf 131953275011216) (lf 1026915281496997932) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531270608053633044) (lf 1053958869091172436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056371) (lf 134706147213354) (lf 2056371) (lf 2056371))) (node (node (lf 118209782210711) (lf 819740898383806492) (lf 999895880608448560) (lf 118209782210711)) (node (lf 66524816023607) (lf 900819985864589366) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332690034775) (lf 1103458883646619656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 747672310840082440) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 954862082686615592) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8265123232001670463546) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1103472078591655956) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 792710506137124876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 8781505945485701529622) (lf 10000343173)) (node (lf 1351104630041640972) (lf 128650914381864) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 963880279473832008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833839) (lf 138003608223776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 9060728896) (lf 828752497295687716) (lf 11879456905)) (node (lf 1387139475112869924) (lf 954862082686713908) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122609976631447) (lf 1035945570093285462) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 1103503966845255736) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 1035913683047809052) (lf 1071957873766629432) (lf 50031738707987)) (node (lf 105015911276699) (lf 7822338321638029361206) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708973726) (lf 1103483072902791176) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293455) (lf 666609712812425228) (lf 3293455) (lf 3293455))) (node (node (lf 125906229436579) (lf 1035927976698888232) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 1080966173606936634) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071984270166999206) (lf 1130531059751780372) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3277119) (lf 7010438369321756573716) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1188989886728839172) (lf 3375481) (lf 882790193923620890) (lf 1188989886728839172)) (node (lf 3288719399) (lf 7896044227642150830124) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 1053952272424058952) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 134701180977188) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1080983766665396314) (lf 855775194571587622) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 8265096207105371308084) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 1053962168028708954) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 1130534361507938372) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1071964470836396100) (lf 1286173)) (node (lf 69823350956091) (lf 8634112154473037873206) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843422) (lf 1130484879725854732) (lf 1843422) (lf 1843422)) (node (lf 3293467) (lf 7231799293808627335180) (lf 3293467) (lf 3293467))) (node (node (lf 10847144912192706764834) (lf 123151745286184) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412670172895966150788) (lf 112158239719488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227497) (lf 1130507970141470742) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195211) (lf 81369766297620) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 693636811892932630) (lf 548883)) (node (lf 57727112241161) (lf 1035944469373550632) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047159881) (lf 119854821228608) (lf 7047159881) (lf 7047159881)) (node (lf 61030076604459) (lf 1103483074110750746) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 131948911853579) (lf 8781650062872800903194) (lf 95118293082253)) (node (lf 62126769446957) (lf 8043744281021662281772) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 963886876946251860) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 1130534359494672422) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 152837887811602) (lf 85770363011100) (lf 7010591507102250238000) (lf 152837887811602)) (node (lf 135801968320663) (lf 837769590544482358) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1053967665586847844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 925761) (lf 630578717441228808) (lf 925761) (lf 925761))) (node (node (lf 12819095703) (lf 954857684640038952) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 900822188109135930) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134550210374361710628) (lf 137998105247756) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195179) (lf 6493992581253686394892) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3375461) (lf 7010555464011580047382) (lf 1597603)) (node (lf 58827831877675) (lf 1035951066443415592) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328519691929477130) (lf 128650914381888) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16175177957) (lf 16844668960) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302667) (lf 1053944576715079738) (lf 111056580591648) (lf 1302667)) (node (lf 3959873587) (lf 1053936878858616876) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 8265123247394833252438) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 1130511270421233712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416376969) (lf 819740902544556060) (lf 8781695110963702595632) (lf 12416376969)) (node (lf 66524279119913) (lf 981884780365217846) (lf 66524279119913) (lf 66524279119913)) (node (lf 12913288357932669026390) (lf 1103464381204840456) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3293449) (lf 792708307113869320) (lf 3293449) (lf 3293449))) (node (node (lf 15235063971) (lf 1026919677798285352) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 981886981401952314) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 134700106858516) (lf 7986864231) (lf 7986864231)) (node (lf 3473717) (lf 828739303156154380) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 8781532967083465801750) (lf 11074117765)) (node (lf 130304007577765) (lf 8456699944) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 8412724213885960978504) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541573166) (lf 1103473179177041956) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1812111379) (lf 1053952273296474184) (lf 828753594659717158) (lf 1812111379)) (node (lf 101716973740197) (lf 1026919677798383668) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951382) (lf 1080981566769725526) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805122822326) (lf 1130534360702631992) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10404369013426299748362) (lf 8265042150715703230492) (lf 8560172060188781084734) (lf 10404369013426299748362)) (node (lf 1126003273486450842) (lf 954863184614424630) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 1130511267736879112) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 6493920523659648335884) (lf 3227925) (lf 3227925))) (node (node (lf 125906229436549) (lf 963872580610506792) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 963880277192015936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 134700240994326) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 693635709294297108) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 1044919782924877850) (lf 900799099506311300)) (node (lf 4228243499) (lf 918828887084367916) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 954875279242330188) (lf 14966972619) (lf 14966972619)) (node (lf 925801) (lf 1130531060825522212) (lf 925801) (lf 925801))) (node (node (lf 10182981046450943836164) (lf 125353654681700) (lf 8781650069469870669862) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 8486466143189543338036) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498056) (lf 8486529217773582450784) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1941693) (lf 1130531063375659082) (lf 1941693) (lf 1941693))) (node (node (lf 18143888187405) (lf 8265123215508996046876) (lf 1071967769371279434) (lf 18143888187405)) (node (lf 69823216705583) (lf 1053942376819408950) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3178785) (lf 8781325796003048243212) (lf 3178785) (lf 3178785))) (node (node (lf 127005875298467) (lf 131948912050216) (lf 127005875298467) (lf 127005875298467)) (node (lf 179227241021506) (lf 1008922871206674496) (lf 179227241021506) (lf 179227241021506)) (node (lf 66528037642313) (lf 134700241453078) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440973) (lf 7010555462912068419604) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 792716001010778134) (lf 1204357)) (node (lf 31338833158153) (lf 981902372551442472) (lf 31338833158153) (lf 31338833158153)) (node (lf 15570903236) (lf 1080987063388209216) (lf 15570903236) (lf 15570903236)) (node (lf 1630363545428901930) (lf 1103489671180615706) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552966797) (lf 94567329103916) (lf 96762929217568) (lf 112711552966797)) (node (lf 11216124835161333678124) (lf 8486484153190006341676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 8855446078252865290324) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 138001460477994) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 7895981168451274506268) (lf 7231979457584931782704) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 7896044233139708969014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 1053968764695822438) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 675614716802023432) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293661) (lf 1035922479140667432) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543153) (lf 918836587021303866) (lf 4362543153) (lf 4362543153)) (node (lf 125909316706469) (lf 1130531059214909452) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326251) (lf 747674506776330252) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 8560081966206000955414) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 1080989262411497512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 8456699968) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676909) (lf 134702925594656) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 116557561364544) (lf 130849266401312) (lf 1433735)) (node (lf 12148170899) (lf 94566456688684) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 981902374967394390) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523817079) (lf 1130531061630828592) (lf 8523817079) (lf 8523817079))) (node (node (lf 12349259924) (lf 837755300651417628) (lf 8781505964177399201848) (lf 12349259924)) (node (lf 1531963) (lf 1053942375476887606) (lf 1531963) (lf 1531963)) (node (lf 1576329145188302934) (lf 137997836353544) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3244301) (lf 828737104132898824) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 98964099989544) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 8634112156672061128762) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 1103486372243030036) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408183) (lf 8560172032700990390284) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 999881586957287446) (lf 13221798021)) (node (lf 846773498580074636) (lf 810742498980167724) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871749) (lf 8855464086054305038408) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 1130500274499485732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 1026937272601968724) (lf 792724799788285990) (lf 10403094675)) (node (lf 101716973625493) (lf 98964100087860) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 1008926171754922074) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 138001460691006) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102815008776339) (lf 8633995046589074866204) (lf 999903577189843006) (lf 102815008776339)) (node (lf 12685107357) (lf 963870383869182006) (lf 12685107357) (lf 12685107357)) (node (lf 6510338081) (lf 137997836812296) (lf 6510338081) (lf 6510338081)) (node (lf 3227927) (lf 7453151215494289850380) (lf 3227927) (lf 3227927))) (node (node (lf 1026919682161262724) (lf 1080966172666970152) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 109959216431168) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 1103473178237517846) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 7453178241490100633620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 352267) (lf 3416479) (lf 999883785980166170) (lf 352267)) (node (lf 7449600047) (lf 1035922479140831276) (lf 7449600047) (lf 7449600047)) (node (lf 184724396539976) (lf 1008918474770874444) (lf 184724396539976) (lf 184724396539976)) (node (lf 132507057856689) (lf 137999849701414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117110136283283) (lf 128652189565034) (lf 909828284765110314) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 981883683269722164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154224275530) (lf 1026943868799320160) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8523735103) (lf 134705744511064) (lf 8523735103) (lf 8523735103))) (node (node (lf 121506572230805) (lf 1008892086491807772) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732696719620923899950) (lf 954865381221597242) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15369789635) (lf 1130493675819008012) (lf 15369789635) (lf 15369789635)) (node (lf 3293473) (lf 7231817308207136849932) (lf 3293473) (lf 3293473))) (node (node (lf 1035927981061849222) (lf 1008916274136809512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 598085) (lf 1080980466318344256) (lf 598085) (lf 598085)) (node (lf 108807456308923179341512744) (lf 1103509462121775126) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178833) (lf 8560117993903508357140) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 8560199058696801173524) (lf 155653)) (node (lf 22542605918217) (lf 109959619084328) (lf 22542605918217) (lf 22542605918217)) (node (lf 598025) (lf 1026938369496236096) (lf 598025) (lf 598025)) (node (lf 132506789388489) (lf 1103472078994309146) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 94560953106443) (lf 828746999737548826) (lf 1155085)) (node (lf 16040452263) (lf 7896107278036934131756) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1053954471447314508) (lf 1728595) (lf 1728595)) (node (lf 132506990739632) (lf 1130511269750145062) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14295408773) (lf 85766202261532) (lf 1044939574134423594) (lf 14295408773)) (node (lf 101717107859607) (lf 8855473082258443518004) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1080987063925211232) (lf 121510733373595) (lf 121510733373595)) (node (lf 1040497) (lf 1130531064717836382) (lf 1040497) (lf 1040497))) (node (node (lf 990895282651873428) (lf 8855491083462813499420) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 105015844192414) (lf 1035930175722225722) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772442819) (lf 1130500272888872972) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 828739301008474124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3162463) (lf 1071939182068498454) (lf 1335431)) (node (lf 57727649128457) (lf 117655797940264) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839309448) (lf 125352379449408) (lf 127556839309448) (lf 127556839309448)) (node (lf 1126030764565946570) (lf 1130525562596212762) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 7527046286980775231620) (lf 100059853537291) (lf 101160975794208) (lf 7527046286980775231620)) (node (lf 131953275027628) (lf 1008900882987483180) (lf 131953275027628) (lf 131953275027628)) (node (lf 48933972254741) (lf 1026937271326900308) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 138003608223786) (lf 2023603) (lf 2023603))) (node (node (lf 14429905047) (lf 810733702887145500) (lf 882802289893998640) (lf 14429905047)) (node (lf 31339772813353) (lf 8633913996089433210934) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803997) (lf 1080992561886003306) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 6789140484234552836104) (lf 3350935) (lf 3350935))) (node (node (lf 1297089473536073756) (lf 98960341893160) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 614467) (lf 8855401027962940342330) (lf 614467) (lf 614467)) (node (lf 9003056068993060733092) (lf 1130488178797658132) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211569) (lf 747674509863337996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 7231979443291280621590) (lf 4630618117)) (node (lf 24741897609229) (lf 126451891093544) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 954873080219074632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 16442392608) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574581133446) (lf 131948912050187) (lf 6789194542823244169252) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 837768495193604148) (lf 12550824083) (lf 12550824083)) (node (lf 6376054867) (lf 1008923972731666518) (lf 6376054867) (lf 6376054867)) (node (lf 8523800663) (lf 1103492971728814136) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437539397651) (lf 981870486714056732) (lf 8560199078488010473528) (lf 32437539397651)) (node (lf 1414164371814629418) (lf 8265042165009354391606) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162911) (lf 134699301552136) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211535) (lf 1044909887320686600) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 981884780365135912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342723) (lf 1053944575440011322) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 137998642118676) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506491) (lf 5682272796012252938260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3473779) (lf 84665214173210) (lf 1122313)) (node (lf 8707709976289488437388) (lf 819749698637578284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1035937873914544200) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913600174) (lf 1130511269615927332) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14161207443) (lf 1008926172627337306) (lf 8191183122324250886182) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 918833288083767348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882121) (lf 1035947769519194202) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 134703328460868) (lf 2056429) (lf 2056429))) (node (node (lf 8043618172539944263818) (lf 8412670146501176623132) (lf 909834882774548548) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1008906380545622070) (lf 1564735) (lf 1564735)) (node (lf 15101313244) (lf 1103512759717183496) (lf 15101313244) (lf 15101313244)) (node (lf 3195163) (lf 5682272791614206427148) (lf 3195163) (lf 3195163))) (node (node (lf 56628540153895) (lf 116553870213160) (lf 56628540153895) (lf 56628540153895)) (node (lf 7822338331541218279556) (lf 1035940071326974016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273269289) (lf 1103483073842315286) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293511) (lf 855765297221861396) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 8781695095570539806740) (lf 286731)) (node (lf 57727649128487) (lf 963886874261880872) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047028805) (lf 1008926169741606976) (lf 7047028805) (lf 7047028805)) (node (lf 131957033582792) (lf 134700509511706) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9887797121270128132100) (lf 116557561364520) (lf 999883785980543002) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 918828890037256236) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107619411) (lf 8412679184486756958292) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 1130525563401519142) (lf 811091) (lf 811091))) (node (node (lf 7822230220957683957892) (lf 1035913683047612444) (lf 130849266401322) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 1080962874669400116) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1035953266674679908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 991329) (lf 5682227753418909384712) (lf 991329) (lf 991329))) (node (node (lf 10671579287) (lf 85770363666460) (lf 10671579287) (lf 10671579287)) (node (lf 35738356228145) (lf 102263037624378) (lf 35738356228145) (lf 35738356228145)) (node (lf 57731139018789) (lf 1103492968776024076) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408169) (lf 76971719786508) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1044917583901704214) (lf 1597579)) (node (lf 89464347826477860678565896) (lf 119854821228584) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 58829979607107) (lf 126451891093568) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726117) (lf 137999715434528) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302673) (lf 102258876825611) (lf 1044939574134423584) (lf 1302673)) (node (lf 1466419) (lf 8855473077860397006892) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1080980466855444564) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859795) (lf 138004682096682) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551422750854) (lf 7527091322972686172188) (lf 1044931877553242160) (lf 7896026205551422750854)) (node (lf 66524279136297) (lf 918834384642506806) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825498701915) (lf 1130480481410842632) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 1071931485487185928) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 963869282075574312) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 8486484160886587736122) (lf 14161633475) (lf 14161633475)) (node (lf 7449944167) (lf 1130493676355878932) (lf 7449944167) (lf 7449944167)) (node (lf 3326257) (lf 7010591487311040937996) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 7453367393773962166294) (lf 11074084997)) (node (lf 1351106279510409228) (lf 128651317035048) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 963880279876485192) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 134705744511008) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96766755176584) (lf 8456241163) (lf 8560118002699601379364) (lf 96766755176584)) (node (lf 1387139475112869908) (lf 963869282075672628) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804653068439) (lf 1035945570495938646) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 1130525564609478712) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224881745549475850) (lf 1053928081825726492) (lf 8781650079365475319864) (lf 10404224881745549475850)) (node (lf 1126004373065261234) (lf 918834387595395126) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008928926708908190) (lf 1130504670667014152) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326223) (lf 6051198665889813790732) (lf 3326223) (lf 3326223))) (node (node (lf 99517413499013) (lf 100063611633704) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311491) (lf 102263038083130) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108013067185963174) (lf 1130534358286712852) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3309887) (lf 675621313871790100) (lf 3309887) (lf 3309887)))) (node (node (node (lf 145140367032329) (lf 3408249) (lf 909811792090497050) (lf 145140367032329)) (node (lf 4228259887) (lf 8043618180232095678508) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464460) (lf 1080973869785677896) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211049) (lf 1103503965503078436) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 119856096542810) (lf 882796792335859750) (lf 1220629)) (node (lf 34638441930775) (lf 954862085102796852) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 1080983765390327898) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007261) (lf 134703731114058) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236565) (lf 8265105201110486532124) (lf 8781650085962545086532) (lf 18143888236565)) (node (lf 35738356211759) (lf 1035927977907241014) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843420) (lf 1103464381473275916) (lf 1843420) (lf 1843420)) (node (lf 3326235) (lf 7453160222693544607756) (lf 3326235) (lf 3326235))) (node (node (lf 10847144912193109426215) (lf 125351036977192) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8412670172896167501956) (lf 112158642372672) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 1103489670912180246) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260747) (lf 1044916484389994516) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548899) (lf 3227993) (lf 8559982887014198624278) (lf 548899)) (node (lf 31339370061861) (lf 1080980466318344232) (lf 31339370061861) (lf 31339370061861)) (node (lf 5973286921) (lf 119855223881792) (lf 5973286921) (lf 5973286921)) (node (lf 58830516477995) (lf 1130504671874973722) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479126669) (lf 9060679720) (lf 828753594659684384) (lf 112710479126669)) (node (lf 62126769446953) (lf 8265105209906579554348) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 981901275053113428) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 138000520839210) (lf 2023669) (lf 2023669))) (node (node (lf 1252047979033059346) (lf 774704902110019612) (lf 828759094365454384) (lf 1252047979033059346)) (node (lf 7010591510958326464662) (lf 7379535399074901999670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 1080989262948466788) (lf 15101305051) (lf 15101305051)) (node (lf 794689) (lf 5682263782215928414216) (lf 794689) (lf 794689))) (node (node (lf 14966579351) (lf 963864884028997672) (lf 14966579351) (lf 14966579351)) (node (lf 4362592305) (lf 900822188511789114) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 1103503963892465676) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244331) (lf 6789140486433576091660) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7231916392896497319958) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1053965465221333032) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328519691862294538) (lf 128651317035072) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177933) (lf 138000520839200) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433739) (lf 102263910498362) (lf 1044946171204288544) (lf 1433739)) (node (lf 12282405043) (lf 1053936879261270060) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 8486484176279750525014) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007269) (lf 1130514568956166192) (lf 2007269) (lf 2007269))) (node (node (lf 12416360585) (lf 837755296893321244) (lf 7231979461982978293816) (lf 12416360585)) (node (lf 66524816023593) (lf 1008906378532094006) (lf 66524816023593) (lf 66524816023593)) (node (lf 1576312652513886294) (lf 1130485978969063432) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3326217) (lf 7010591485112017682440) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1035926877187244072) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 981886981804605498) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 137998641741844) (lf 7449927719) (lf 7449927719)) (node (lf 3506485) (lf 8560117989505461846028) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 909809594007109654) (lf 13221601413)) (node (lf 103915728511117) (lf 7896017206044386557996) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167947789) (lf 1008916275747618888) (lf 5167947789) (lf 5167947789)) (node (lf 13503584177088541540398) (lf 1130494776941264932) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1812127763) (lf 981896878281670732) (lf 1071947978161602598) (lf 1812127763)) (node (lf 101716973740181) (lf 1035926877187342388) (lf 101716973740181) (lf 101716973740181)) (node (lf 135254360342678) (lf 117656200872022) (lf 135254360342678) (lf 135254360342678)) (node (lf 8121032793) (lf 1130511271360757822) (lf 8121032793) (lf 8121032793))) (node (node (lf 87421711769747) (lf 8633977032190565351452) (lf 8781532989073698357310) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 954863185017077814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338137) (lf 1103492968507588616) (lf 6510338137) (lf 6510338137)) (node (lf 3326229) (lf 6789068428839538032652) (lf 3326229) (lf 3326229))) (node (node (lf 810742502000967812) (lf 981886979388424232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 1008916274136809536) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243941) (lf 137998775877654) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 6789095454835348815892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 3539321) (lf 6789149501329412243482) (lf 1138699)) (node (lf 7449468971) (lf 954857684640202796) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 954875279644983372) (lf 16040714443) (lf 16040714443)) (node (lf 7584161841) (lf 1103512761596231716) (lf 7584161841) (lf 7584161841))) (node (node (lf 10537312403) (lf 126452897874022) (lf 855780690384781354) (lf 10537312403)) (node (lf 34638307581975) (lf 963869284357554228) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8634103170363527299168) (lf 1794139) (lf 1794139)) (node (lf 1810621) (lf 1130534361910591562) (lf 1810621) (lf 1810621))) (node (node (lf 1279038238836817932) (lf 981870488727535644) (lf 1044957166320730200) (lf 1279038238836817932)) (node (lf 69823216672815) (lf 1080963974181027894) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181492323) (lf 134699569905676) (lf 7181492323) (lf 7181492323)) (node (lf 3211553) (lf 693631311247785996) (lf 3211553) (lf 3211553))) (node (node (lf 127005875364007) (lf 8053588008) (lf 127005875364007) (lf 127005875364007)) (node (lf 179227241136200) (lf 1026937269984591936) (lf 179227241136200) (lf 179227241136200)) (node (lf 66528037642281) (lf 137998776336406) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 792714904183635988) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 882787994900365334) (lf 1335429)) (node (lf 57728185999397) (lf 1008923970718318632) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490487432) (lf 123153356161088) (lf 13490487432) (lf 13490487432)) (node (lf 1630361895557480490) (lf 1130511268944838682) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 94567329153068) (lf 999895880608120864) (lf 6346382602072256233604)) (node (lf 11216124835161333678120) (lf 8634058105779951190060) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14698569923) (lf 1008922872817385556) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 138001863180330) (lf 2007219) (lf 2007219))) (node (node (lf 12282159251) (lf 8043555121041219354652) (lf 855780692129726512) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 8043618185729653817398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1080990362460094566) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 693629111553441800) (lf 3219847) (lf 3219847))) (node (node (lf 158333969637404) (lf 1053936877918584872) (lf 158333969637404) (lf 158333969637404)) (node (lf 4362477601) (lf 954865383637680186) (lf 4362477601) (lf 4362477601)) (node (lf 128108474179749) (lf 1103512759985618956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 6789149493632830849036) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 8781442895090918227990) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 125352379449384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 918844283200045128) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906480301) (lf 138001460477984) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 119856096297024) (lf 1071984262045827104) (lf 1695879)) (node (lf 12550856883) (lf 819754092523339828) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 8412724221582542372950) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1130534360165761072) (lf 8121147495) (lf 8121147495))) (node (node (lf 101165137297544) (lf 837755301054070812) (lf 7453367412465659838520) (lf 101165137297544)) (node (lf 34638576115755) (lf 1080963973643763766) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195735) (lf 1103472077786349576) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260685) (lf 8560117987306438590472) (lf 3260685) (lf 3260685))) (node (node (lf 29140078370853) (lf 98964502642728) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 8855473085556978401338) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726957799) (lf 1130507970007253012) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424567) (lf 8560199054298754662412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 1044917583902081046) (lf 7231862348606289805445)) (node (lf 1062952877965025444) (lf 810742499382820908) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 112713566560397) (lf 1026930674257133640) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 1103483074781839396) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 116557293224020) (lf 7010591501604692099110) (lf 12013707411)) (node (lf 103915996881045) (lf 98964502741044) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603593) (lf 1026940569861783642) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872496543862660726840) (lf 1130525565012131902) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120409073901723) (lf 918820093944234012) (lf 1044939574134636606) (lf 120409073901723)) (node (lf 12685058221) (lf 963870384271835190) (lf 12685058221) (lf 12685058221)) (node (lf 794713) (lf 1103503963624030216) (lf 794713) (lf 794713)) (node (lf 3277079) (lf 666609716570521612) (lf 3277079) (lf 3277079))) (node (node (lf 8412526040113556504708) (lf 102262634922024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 109959619084352) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 1130494776001740822) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 693635712381304852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 614411) (lf 3359103) (lf 1044919782924959770) (lf 614411)) (node (lf 11879702695) (lf 1053936877918748716) (lf 11879702695) (lf 11879702695)) (node (lf 184725470281800) (lf 1008918475173527628) (lf 184725470281800) (lf 184725470281800)) (node (lf 132507124990184) (lf 1130500274633703462) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537312389) (lf 131950456012912) (lf 101160975794218) (lf 10537312389)) (node (lf 93696104703966975552176150) (lf 1008905280631341108) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154224275482) (lf 8855473106447699329120) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8523604031) (lf 138004279394392) (lf 8523604031) (lf 8523604031))) (node (node (lf 103914386186381) (lf 1008892086894460956) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732696719070832541742) (lf 963872580610555962) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15369789603) (lf 1103473177566429196) (lf 15369789603) (lf 15369789603)) (node (lf 3326241) (lf 7453178237092054122508) (lf 3326241) (lf 3326241))) (node (node (lf 1035927981531652230) (lf 1026930672914726952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973286981) (lf 116556286296128) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205487591464) (lf 1130531059885998102) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211601) (lf 855765298966937620) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 1044916484390453268) (lf 286725)) (node (lf 57727112241189) (lf 1035940071326973992) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973286921) (lf 1080981565829988416) (lf 5973286921) (lf 5973286921)) (node (lf 1080992019110461640) (lf 1130493676758532122) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 98965375057960) (lf 7453340374375221149722) (lf 42334217805837)) (node (lf 16040583343) (lf 8043681230626878980140) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1080976068808933452) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947))) (node (node (lf 14295670933) (lf 900805692213231644) (lf 111056580591658) (lf 14295670933)) (node (lf 135802102669479) (lf 1035926878395613236) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 1080987064327864416) (lf 122610245066955) (lf 122610245066955)) (node (lf 1040481) (lf 1130534363252768862) (lf 1040481) (lf 1040481))) (node (node (lf 990895282651873420) (lf 1053928082765594652) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105015844126878) (lf 1053944574500143162) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772442787) (lf 1103483073171226636) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 855760899175350284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3211615) (lf 6789149499130388987926) (lf 1597575)) (node (lf 57728185999369) (lf 117656200593448) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 125352782102592) (lf 1663051) (lf 1663051)) (node (lf 1126029664987136202) (lf 1130531060154433562) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 18119770122) (lf 100064886784054) (lf 1044936275599491104) (lf 18119770122)) (node (lf 1080961229026328720) (lf 8634103141776224976940) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522516036) (lf 1035944470581657684) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056419) (lf 134705744511018) (lf 2056419) (lf 2056419))) (node (node (lf 100615985488019) (lf 810733703289798684) (lf 8191237171017337569328) (lf 100615985488019)) (node (lf 66524279136309) (lf 837769594302578742) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832738461) (lf 128651317149802) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 738665111585325064) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 900818886352863272) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 963872582892437562) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 134700106776596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 909804095509184524) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 855766398478565398) (lf 4630683653)) (node (lf 26941055082509) (lf 126452293746728) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 954873080621727816) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574767) (lf 16845045792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731940489) (lf 9060679744) (lf 792723700276658212) (lf 9731940489)) (node (lf 6863008549520194945170) (lf 900818886352961588) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7986733143) (lf 8486529212276024311894) (lf 7986733143) (lf 7986733143)) (node (lf 7986798679) (lf 1130514569493037112) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029725442067) (lf 1008892084880932892) (lf 999900278654959672) (lf 50029725442067)) (node (lf 1414164371814629402) (lf 900819989085880374) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708973774) (lf 137997836435464) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499043) (lf 1008906378532012072) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853827) (lf 1053944575842664506) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365787996386) (lf 1130525562193559572) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3162431) (lf 675621310113693716) (lf 3162431) (lf 3162431)))) (node (node (node (lf 145138219294724) (lf 3506547) (lf 828746997589868570) (lf 145138219294724)) (node (lf 1433647) (lf 837764092986343468) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 8855491107652069310536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317645164718) (lf 1103492970386636836) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013756563) (lf 1035947770123173978) (lf 8560118003799113007142) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 918833288486420532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 8855491117547673960538) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056413) (lf 1130525565414785092) (lf 2056413) (lf 2056413))) (node (node (lf 8043618171440365453450) (lf 954848890963263516) (lf 999906875724726340) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 1026920778652483638) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101313244) (lf 1130534357481406472) (lf 15101313244) (lf 15101313244)) (node (lf 3244315) (lf 675616912067182604) (lf 3244315) (lf 3244315))) (node (node (lf 10846928735012546469922) (lf 117653516058664) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8412634141899923931268) (lf 1053954470104891456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1130504671606538262) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 882786895388737556) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 693636808134836246) (lf 548875)) (node (lf 31338833174537) (lf 1008922871206674472) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899512329) (lf 1053962166686400576) (lf 4899512329) (lf 4899512329)) (node (lf 131957033566408) (lf 137999044395034) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9887797121271134789636) (lf 125353654517800) (lf 1044919782925336602) (lf 9887797121271134789636)) (node (lf 35737416605737) (lf 7896161321232462676012) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 8855401042256591503444) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 1130531060959739942) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1080949679992406044) (lf 1071978764487606314) (lf 1237015)) (node (lf 105015642742935) (lf 1080962875072053300) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1035953267077333092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991297) (lf 630578716770140168) (lf 991297) (lf 991297))) (node (node (lf 12819095707) (lf 810742494416699432) (lf 12819095707) (lf 12819095707)) (node (lf 35738356228129) (lf 8043681238323460374586) (lf 35738356228129) (lf 35738356228129)) (node (lf 1603338648727339076) (lf 1130514566540247052) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522857) (lf 1044912086343483404) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1071939182068580374) (lf 1335443)) (node (lf 32438747504683) (lf 119855223881768) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256454401242972170) (lf 126452293746752) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 15906726093) (lf 137999849668640) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433745) (lf 102263910039610) (lf 107758045659168) (lf 1433745)) (node (lf 3691421747) (lf 1035922480349102124) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1080980467258097748) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 1130504673351368752) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 8264961085922410414108) (lf 1071953475720118320) (lf 10134659209)) (node (lf 35737953542185) (lf 954863182198341686) (lf 35737953542185) (lf 35737953542185)) (node (lf 69825498701911) (lf 1103463281693196296) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 6789194527430081380360) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 981883680853491752) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 8634058113476532584506) (lf 15235375299) (lf 15235375299)) (node (lf 7047274535) (lf 1103473178103300116) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 7231952416195958210572) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 882787996242837526) (lf 13221568645)) (node (lf 103915728511141) (lf 131949449314344) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996997) (lf 981894677983346760) (lf 5167996997) (lf 5167996997)) (node (lf 13503584177088541573222) (lf 138004279394336) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1204243) (lf 9329164352) (lf 7231979450987862016036) (lf 1204243)) (node (lf 1387137825643986964) (lf 981883680853590068) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135254830145746) (lf 8855491115348650704982) (lf 135254830145746) (lf 135254830145746)) (node (lf 16577781943) (lf 1103509464403476536) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404368996933625331722) (lf 85769960554524) (lf 8781695115361749106744) (lf 10404368996933625331722)) (node (lf 9224227824150620029082) (lf 918834387998048310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926440472734) (lf 1130507969201946632) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178773) (lf 6124985642184786214924) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 100064014286888) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 918844280247222336) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996326) (lf 1103466581167652886) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3350935) (lf 8559964871516177481748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490004101) (lf 3449251) (lf 84668301180954) (lf 13490004101)) (node (lf 7449485359) (lf 837764096744439852) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 1080973870188331080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 925807) (lf 1130525563267301412) (lf 925807) (lf 925807))) (node (node (lf 46732801187861) (lf 1026943869671735392) (lf 8560172046994641551398) (lf 46732801187861)) (node (lf 31339772698647) (lf 954862085505450036) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565960) (lf 1080983765792981082) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007229) (lf 138002265997386) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236557) (lf 963856090218020892) (lf 999910174259609674) (lf 18143888236557)) (node (lf 69823350956087) (lf 1035927978309894198) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 1130485979237498892) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 675616915825278988) (lf 3490077) (lf 3490077))) (node (node (lf 10847144912193109418018) (lf 126450682822696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6912925769) (lf 963886874261880896) (lf 6912925769) (lf 6912925769)) (node (lf 66527500738601) (lf 1130511268676403222) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375437) (lf 6789149498030877360148) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 9518817198302440800260) (lf 3277145) (lf 8781343815899115896854) (lf 9518817198302440800260)) (node (lf 26940786647049) (lf 116556286296104) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047028745) (lf 1026943867054456896) (lf 7047028745) (lf 7047028745)) (node (lf 1630363545429098570) (lf 1103486372645683226) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552868493) (lf 9329115176) (lf 5905924128) (lf 112711552868493)) (node (lf 11215908654132681343016) (lf 8486466138791496826924) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 981901275455766612) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 134702522892330) (lf 2056437) (lf 2056437))) (node (node (lf 152837888065559) (lf 7379472334386467536924) (lf 8560118009296671146032) (lf 152837888065559)) (node (lf 9076653869361651925158) (lf 7527109351664846848054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 1080989263351119972) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 666607513789169672) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 981879282806915112) (lf 14966841503) (lf 14966841503)) (node (lf 4362592289) (lf 8043699252721969889338) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727093284) (lf 1130525561656688652) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260715) (lf 7010501415318493364236) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3457381) (lf 792716003695263766) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 123153356161064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 131949449314368) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177901) (lf 134702522892320) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695883) (lf 102263910547514) (lf 122052099637280) (lf 1695883)) (node (lf 12550840499) (lf 1080958476622889004) (lf 12550840499) (lf 12550840499)) (node (lf 1098995421161226388) (lf 8634058128869695373398) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007253) (lf 138000521166896) (lf 2007253) (lf 2007253))) (node (node (lf 101165137297544) (lf 7527109337371195686940) (lf 7453340390867895566392) (lf 101165137297544)) (node (lf 12416639157) (lf 1026920777310011446) (lf 12416639157) (lf 12416639157)) (node (lf 1576329145255452762) (lf 1130488177992351752) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3178765) (lf 7231952413996934955016) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 1053941275965161512) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1008908579568877626) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1130500273425743892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 7453340366678639755276) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 8191264178321450680342) (lf 11074183301)) (node (lf 103915460010125) (lf 8633886968994110799916) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 1008916276150272072) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 134701180600356) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570224147) (lf 112159515148364) (lf 6789194543922755797030) (lf 5570224147)) (node (lf 99517816152213) (lf 1053941275965259828) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254830145686) (lf 8634085152666482901082) (lf 135254830145686) (lf 135254830145686)) (node (lf 8121032761) (lf 1130514569895690302) (lf 8121032761) (lf 8121032761))) (node (node (lf 120407060603027) (lf 900805695434719260) (lf 909831584239665214) (lf 120407060603027)) (node (lf 12685107381) (lf 8043744286519220420662) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018337) (lf 1130514566271811592) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682631049378) (lf 1008908577555300392) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 1026930672914726976) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 1103472078725873686) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 7010456383720266088468) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106507) (lf 3187075) (lf 828746997589950490) (lf 106507)) (node (lf 4228243495) (lf 963864884029161516) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 981896877006602316) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 1130534359360454692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147925139) (lf 126453166309478) (lf 96762929217578) (lf 12147925139)) (node (lf 65425170161703) (lf 963869284760207412) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 8855464099248444571744) (lf 52232909905947) (lf 52232909905947)) (node (lf 1126034063100707004) (lf 134705073340504) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1279039888305586188) (lf 8412724189696705167388) (lf 1071978764487606360) (lf 1279039888305586188)) (node (lf 11732417495893935570990) (lf 100064014827574) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504023779) (lf 137998104789004) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 6789095450437302304780) (lf 3244321) (lf 3244321))) (node (node (lf 819750800901554310) (lf 8456241192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 179227241136194) (lf 1035944469373550656) (lf 179227241136194) (lf 179227241136194)) (node (lf 62129453998121) (lf 1103503964563554326) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490125) (lf 8560081965106489327636) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 82469277925398) (lf 1597573)) (node (lf 57727112224777) (lf 1035945568885194792) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556839309448) (lf 123153758814272) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407411962059) (lf 1130514567479771162) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7526974222789667537028) (lf 819754097556504628) (lf 1044931877552914464) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 981879284820557868) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 1008922873220038740) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 138002265882666) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 774704905868115996) (lf 8191210149419573297200) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 8264979114614571089974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1080990362862747750) (lf 15101305037) (lf 15101305037)) (node (lf 3252619) (lf 828737101985218568) (lf 3252619) (lf 3252619))) (node (node (lf 158336117121052) (lf 94566053412904) (lf 158336117121052) (lf 158336117121052)) (node (lf 1597507) (lf 954865384040333370) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 1130534357749841932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457325) (lf 7010510422517748121612) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 7010591492808599076886) (lf 4630585349)) (node (lf 1417261) (lf 125352782102568) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 7896161336625625464904) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 134703328296992) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 123154631229504) (lf 6789149506826970382372) (lf 1433759)) (node (lf 12282388643) (lf 819754096281436212) (lf 12282388643) (lf 12282388643)) (node (lf 6376071255) (lf 8486511197877514797142) (lf 6376071255) (lf 6376071255)) (node (lf 8121147479) (lf 1103486374658949176) (lf 8121147479) (lf 8121147479))) (node (node (lf 12349259912) (lf 900805692213428252) (lf 882806687940509752) (lf 12349259912)) (node (lf 34638576115739) (lf 100063611715638) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195727) (lf 1130493675550572552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293453) (lf 7231979435594699227144) (lf 3293453) (lf 3293453))) (node (node (lf 55528357437477) (lf 837769590141796392) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 1035930176930496570) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 1103489670777962516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 1044912086343942156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3359091) (lf 1071939182068957206) (lf 1122439)) (node (lf 1062946280693858444) (lf 6863008545114027376684) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793849485) (lf 8634112164368642523208) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192058031) (lf 1103486373316771876) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 116557561659476) (lf 7231952430489609371686) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 7822320306140008218676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 8634112174264247173210) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056427) (lf 1130531062570352702) (lf 2056427) (lf 2056427))) (node (node (lf 120409073868947) (lf 918820094346887196) (lf 1071961172301512766) (lf 120409073868947)) (node (lf 12685058205) (lf 981884782378696758) (lf 12685058205) (lf 12685058205)) (node (lf 6510288929) (lf 1130525561388253192) (lf 6510288929) (lf 6510288929)) (node (lf 3293463) (lf 8191020978444014092300) (lf 3293463) (lf 3293463))) (node (node (lf 1026919682631049348) (lf 102263037575208) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840311429) (lf 954875276826345536) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243881) (lf 134700241076246) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211591) (lf 8559982885914686996500) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155211) (lf 3383707) (lf 1071941381091835930) (lf 1155211)) (node (lf 12819243183) (lf 94566053576748) (lf 12819243183) (lf 12819243183)) (node (lf 184725470445644) (lf 1026932873280389196) (lf 184725470445644) (lf 184725470445644)) (node (lf 1085498367919587504) (lf 1103483074916057126) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147990677) (lf 9060728952) (lf 999900278654697514) (lf 12147990677)) (node (lf 101717107957927) (lf 1008905281033994292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 1035951067651424352) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 69826438225983) (lf 134706147213400) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914386137229) (lf 1026906485001322524) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309471) (lf 981886979388473402) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 1130494775330652172) (lf 15772475619) (lf 15772475619)) (node (lf 3195173) (lf 693631314334793740) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707295297670) (lf 1035937872303685672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 116556688949312) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404901) (lf 1130534358420930582) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 8560145015501272629268) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 1071938082557329428) (lf 548869)) (node (lf 31339370061863) (lf 112158239719464) (lf 31339370061863) (lf 31339370061863)) (node (lf 7047028745) (lf 117655797940288) (lf 7047028745) (lf 7047028745)) (node (lf 131957033582820) (lf 1103473178505953306) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887652997285959254020) (lf 9328656424) (lf 855768597501820954) (lf 9887652997285959254020)) (node (lf 1450033) (lf 900814491527741484) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 112158642733132) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 134701315194918) (lf 974931) (lf 974931))) (node (node (lf 117110136348821) (lf 1008892084880736284) (lf 1044946171204288554) (lf 117110136348821)) (node (lf 105015642841255) (lf 1053941276905127988) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 123153759010912) (lf 122610245066907) (lf 122610245066907)) (node (lf 1040449) (lf 1130534363923857512) (lf 1040449) (lf 1040449))) (node (node (lf 8117414155484147122316) (lf 1053928083168247836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015575691422) (lf 1080966172667019322) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876069) (lf 1130507969470382092) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 882782497342226444) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3244383) (lf 792716001010860054) (lf 1204363)) (node (lf 89464347826477860678582308) (lf 1035947767908483112) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 58829040083011) (lf 1053968763756265536) (lf 58829040083011) (lf 58829040083011)) (node (lf 1126030764498763978) (lf 1130534358689366042) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1187979) (lf 100064887242806) (lf 104459510726688) (lf 1187979)) (node (lf 131953275027600) (lf 8855464070661142249516) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531272257522515988) (lf 8855491114249139077204) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056403) (lf 138004279394346) (lf 2056403) (lf 2056403))) (node (node (lf 118209782145171) (lf 6863008536317934354460) (lf 8560199074089963962416) (lf 118209782145171)) (node (lf 35737953558569) (lf 837769594705231926) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 131949852033136) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 6789149491433807593480) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 918833285130780712) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 963872583295090746) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041038983332) (lf 137998641659924) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260721) (lf 7231916387398939181068) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 8560145016600784257046) (lf 9463472261)) (node (lf 1351106279510458404) (lf 1080992560946429992) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058123378647646346) (lf 8265105225299742343240) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324327) (lf 134705073340448) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 9329115200) (lf 7010591500505180471332) (lf 11879456909)) (node (lf 1482805) (lf 918833285130879028) (lf 1482805) (lf 1482805)) (node (lf 6376054807) (lf 8855473100950141190230) (lf 6376054807) (lf 6376054807)) (node (lf 7986798647) (lf 134702523154488) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 1026906483658850332) (lf 1044936275599753272) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 900819989488533558) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8265145767599913156766) (lf 1130500272620437512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260687) (lf 5682263784414951669772) (lf 3260687) (lf 3260687))) (node (node (lf 125905692565667) (lf 1026920777309929512) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1080966173204283450) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394278) (lf 1103509461987557396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244351) (lf 6493929535256949604372) (lf 3244351) (lf 3244351)))) (node (node (node (lf 145140366778372) (lf 3252619) (lf 855768595756744730) (lf 145140366778372)) (node (lf 3288719403) (lf 7379535393577343860780) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 1053952272021405768) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1076488969238724782) (lf 1130514568150859812) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161240211) (lf 1035947770391609434) (lf 8781478932684030279718) (lf 14161240211)) (node (lf 1499191) (lf 7896161325630509187124) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1053962167626055770) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 1103509465208782916) (lf 2056381) (lf 2056381))) (node (node (lf 8043618172539877081226) (lf 954848891365916700) (lf 1044942872669519940) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 1026920779055136822) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101313244) (lf 1103463281961631756) (lf 15101313244) (lf 15101313244)) (node (lf 3277083) (lf 6493929530858903093260) (lf 3277083) (lf 3277083))) (node (node (lf 10847144907794660253730) (lf 119852807749672) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8412670170696942895236) (lf 1080976068271767616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 1103486372377247766) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162443) (lf 909808493555613716) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 6493947550754970746902) (lf 286739)) (node (lf 57728185999399) (lf 1026937269984591912) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 1080983764853276736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 1130500273828397082) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 126452897726504) (lf 1071941381092212762) (lf 95117487743109)) (node (lf 62125695672361) (lf 954857687458938924) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 963886876543598676) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 1103512761730449446) (lf 679987) (lf 679987))) (node (node (lf 152835740327954) (lf 85769960357916) (lf 1071984262045827114) (lf 152835740327954)) (node (lf 135802505322663) (lf 98964503199796) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224362949183415074970) (lf 1053967665184194660) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 925793) (lf 6051162634893771505672) (lf 925793) (lf 925793))) (node (node (lf 14966579355) (lf 94562295316520) (lf 14966579355) (lf 14966579355)) (node (lf 4362592313) (lf 8265042167208377647162) (lf 4362592313) (lf 4362592313)) (node (lf 1603338648727339044) (lf 134699570364428) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162411) (lf 6125057699778824273932) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3514795) (lf 6789194535126662774806) (lf 1597587)) (node (lf 58827026571307) (lf 1026943867054456872) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175328511995280900106) (lf 1080992560946430016) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726061) (lf 16442015776) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 981886982677020730) (lf 999906875724562464) (lf 1695889)) (node (lf 3959857203) (lf 8855491092258906521644) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 116556689244244) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 1130507971886301232) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 819740902141902876) (lf 8560289146082511536176) (lf 12416376981)) (node (lf 66524816023605) (lf 963870381587300406) (lf 66524816023605) (lf 66524816023605)) (node (lf 69825364451415) (lf 1130484879457419272) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 7231916385199915925512) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1008905279020367912) (lf 12013838499) (lf 12013838499)) (node (lf 1017928978064244931) (lf 8855419042361449857082) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7449927779) (lf 1130494775867523092) (lf 7449927779) (lf 7449927779)) (node (lf 3391797) (lf 7453313345080875483148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 8191237156723686408214) (lf 10000375941)) (node (lf 97318390243469) (lf 131949851967528) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 981894678385999944) (lf 5167996941) (lf 5167996941)) (node (lf 13503521126143666995246) (lf 138004682096672) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675923) (lf 1008916274136809483) (lf 8191237164420267802660) (lf 1543675923)) (node (lf 1387139475112755220) (lf 1008905279020466228) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122060220809366) (lf 1080981566367072342) (lf 122060220809366) (lf 122060220809366)) (node (lf 16577650871) (lf 1103512762938409016) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404369013426366930954) (lf 85770363207708) (lf 882809986475393086) (lf 10404369013426366930954)) (node (lf 1126004373065261210) (lf 8265096208204882935862) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1004422578034032798) (lf 1103489669972656136) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195157) (lf 666609713483513868) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565637) (lf 102258876825640) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 954873077803057216) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 1130488178931875862) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 8781325800401094754324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490069641) (lf 3473785) (lf 999883785980084250) (lf 13490069641)) (node (lf 3154468903) (lf 837764097147093036) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472097415308) (lf 109959619477576) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210993) (lf 1103509463061299236) (lf 7584210993) (lf 7584210993))) (node (node (lf 10182836931262867980292) (lf 123154631475296) (lf 909818390100131878) (lf 10182836931262867980292)) (node (lf 34638307680295) (lf 8265105214304626065460) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691900403601495457864) (lf 119855224127578) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1941725) (lf 1130525565817438282) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 963856090620674076) (lf 1044946171204403274) (lf 15944730714125)) (node (lf 69823216705591) (lf 1053942376416755766) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 1103466580496564236) (lf 6913040483) (lf 6913040483)) (node (lf 3522845) (lf 8559964867118130970636) (lf 3522845) (lf 3522845))) (node (node (lf 100617059360931) (lf 128649974513704) (lf 100617059360931) (lf 100617059360931)) (node (lf 179226167279682) (lf 981901273039798336) (lf 179226167279682) (lf 179226167279682)) (node (lf 57731139051561) (lf 1130514567211335702) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391821) (lf 1044916484390076436) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 82466190917654) (lf 1138821)) (node (lf 57727649128485) (lf 116556688949288) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 1053965465221333056) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630363545429098538) (lf 1130507970409906202) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552835717) (lf 819749693805658123) (lf 127550328487968) (lf 112711552835717)) (node (lf 11216124826914795126824) (lf 963864886713696300) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134467) (lf 8412724220483030745172) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 138001057775658) (lf 2007267) (lf 2007267))) (node (node (lf 1252047979033059346) (lf 7822194192156302082076) (lf 8781478938181588418608) (lf 1252047979033059346)) (node (lf 9076653869361651925142) (lf 7822257256844736544822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 125352782266468) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 666607517547266056) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459926) (lf 1008900880973791272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953509409) (lf 918836586618650682) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108474425509) (lf 1103509461450686476) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309867) (lf 7231862344203410636812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3506533) (lf 8191147084731138834454) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1035953265466703912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 131949851967552) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 138001057775648) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 112159514787904) (lf 127550328864800) (lf 1302663)) (node (lf 12148170915) (lf 1080958477025542188) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 981902374564741206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 1130525564072607792) (lf 2007221) (lf 2007221))) (node (node (lf 10067542152) (lf 8043618171436002656284) (lf 855785090176237624) (lf 10067542152)) (node (lf 12416630964) (lf 1035927976698970166) (lf 12416630964) (lf 12416630964)) (node (lf 1576329145255452758) (lf 134699301470216) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3195149) (lf 7453313342881852227592) (lf 3195149) (lf 3195149))) (node (node (lf 1017911383462019235) (lf 1080962874132037672) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042054213) (lf 1026922978078392378) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777123) (lf 1103483073708097556) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359031) (lf 882782498684698636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 8560199059796312801302) (lf 13221666949)) (node (lf 130303739076749) (lf 8855247897879028072492) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 8486529204579442917448) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090831) (lf 137999715483684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 1026937272333533268) (lf 7453277330577507614758) (lf 10134659219)) (node (lf 103916265447589) (lf 1080962874132135988) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 1008926171352268890) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8120901689) (lf 134702925807678) (lf 8120901689) (lf 8120901689))) (node (node (lf 120409073885339) (lf 900805695837372444) (lf 8560199081786545356862) (lf 120409073885339)) (node (lf 12685107373) (lf 8265105215404137693238) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 134699301928968) (lf 794719) (lf 794719)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 1026915284114751620) (lf 1035930175722176552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 1080973869248479296) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 1130493676490096662) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260741) (lf 7231817312605183361044) (lf 3260741) (lf 3260741)))) (node (node (node (lf 221195) (lf 3219847) (lf 84668301262874) (lf 221195)) (node (lf 7449468967) (lf 981879282807078956) (lf 7449468967) (lf 7449468967)) (node (lf 130856783569098) (lf 8634085144969901506636) (lf 130856783569098) (lf 130856783569098)) (node (lf 132507192074417) (lf 134701314818086) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408787) (lf 126452293746699) (lf 855785088431357994) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 981883682867068980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909840411) (lf 1026943868396666976) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523735135) (lf 138003608223832) (lf 8523735135) (lf 8523735135))) (node (node (lf 86322065875085) (lf 8486511165991677591580) (lf 1071984262045827160) (lf 86322065875085)) (node (lf 11732696719620923932718) (lf 900822184887844922) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15772459235) (lf 1103472078054785036) (lf 15772459235) (lf 15772459235)) (node (lf 3277089) (lf 7010456379322219577356) (lf 3277089) (lf 3277089))) (node (node (lf 1035923583015338118) (lf 954873077803057192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 1053958868151468096) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1130525562327777302) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539277) (lf 828743701202665492) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 999881586956828694) (lf 1138823)) (node (lf 31339370061833) (lf 1053959967663112232) (lf 31339370061833) (lf 31339370061833)) (node (lf 127556839309448) (lf 1035953265466703936) (lf 127556839309448) (lf 127556839309448)) (node (lf 9224444023324234498250) (lf 134700509888538) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7527046280383705464964) (lf 98965375156276) (lf 1071953475719790624) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 981879285223211052) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 8486529211176512684116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 16442392618) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 774704906270769180) (lf 8560145030894435418160) (lf 12282224791)) (node (lf 1515577) (lf 8412553067204515938358) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 126452293894246) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 882780298318970888) (lf 3318163) (lf 3318163))) (node (node (lf 1297089473536073756) (lf 94566456066088) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 565315) (lf 8043744288718243676218) (lf 565315) (lf 565315)) (node (lf 9003074085041039229124) (lf 1103464382010146836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 7231871351402665394188) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 828744800714293270) (lf 1409392645)) (node (lf 26941055131685) (lf 1053968763756265512) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 8265096218100487585864) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 138001863180320) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 125353654517824) (lf 747687704002871332) (lf 1695903)) (node (lf 12282388627) (lf 819754096684089396) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 8855446079352376918102) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 1130507972423172152) (lf 8121147447) (lf 8121147447))) (node (node (lf 12349243528) (lf 918820090991345692) (lf 8560172056890246201400) (lf 12349243528)) (node (lf 34638576050203) (lf 100064014368822) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 1103473177297993736) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326221) (lf 855758701897170952) (lf 3326221) (lf 3326221))) (node (node (lf 55528894308389) (lf 100059853537320) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 1035930177333149754) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 1130514567077117972) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391803) (lf 1071933684510818316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3391859) (lf 8781650060673777647638) (lf 1237127)) (node (lf 1062952877965025420) (lf 819749694476828716) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886871693) (lf 8855473093253559795784) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796814) (lf 1130507971080994852) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403111059) (lf 981902375571374166) (lf 7453313359374526644262) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 8265042163909842763828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 8855473103149164445786) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 1130534361105285182) (lf 2056411) (lf 2056411))) (node (node (lf 6862900449933387776138) (lf 7896161312436369653788) (lf 8781650082664010203198) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 981884782781349942) (lf 12684992669) (lf 12684992669)) (node (lf 6510288929) (lf 1103509461182251016) (lf 6510288929) (lf 6510288929)) (node (lf 3326231) (lf 8559955859918876213260) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 109955995140136) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 963882476215304256) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 137998775959574) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227975) (lf 81366679289876) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1269899) (lf 819740903416971292) (lf 792718202718519322) (lf 1269899)) (node (lf 16040468655) (lf 94566456229932) (lf 16040468655) (lf 16040468655)) (node (lf 184725470445640) (lf 1035940072535146572) (lf 184725470445640) (lf 184725470445640)) (node (lf 132507124990128) (lf 1130504672680280102) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295474325) (lf 9329164408) (lf 1044936275599491114) (lf 14295474325)) (node (lf 105015777091751) (lf 8855464075059188760628) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 1035951068054077536) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884494345342271550) (lf 138004682096728) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 846763051944411276) (lf 8634112140179386712092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 860289795624386718) (lf 1008908577555349562) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 134699569987596) (lf 15504007363) (lf 15504007363)) (node (lf 3309861) (lf 8781343810401557757964) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663461) (lf 1080973869248479272) (lf 26940786663461) (lf 26940786663461)) (node (lf 729161) (lf 981902372551442496) (lf 729161) (lf 729161)) (node (lf 128108608659657) (lf 134700509429786) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260753) (lf 7453367392674450538516) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p41410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6540c8818d1e0a37f4713818502da034c36e9215014a09bc74881f505ce043c3aa87570e2e1c6c3b88763033a05340a5852b0466261a921c7eb240e48f2920c7eb247a09f49098d9d0fd6393c016920f1c4e05b475586e70dc609840d68e9104de00c403a86df0dba02fc0ca819108923c146fe8ef32463034c27b9230a47f21dc3b1523d8dce48ee371825ea4731b84540523790ea1f6a91ac0a50e821d1438b871d0ff21f7c23c852907dd48ce3b188770e8548c60a68763245f1c6c916c7430149481e370886184fa0e123f5c8611d56393c90380ab032a06440c68f051bfa389c8ee822c845f1d9c42a87ea845b034c03c86e10dbe1b7490a80a5045a08bc5e2814b175a1d84295922b8e2e48a63b8819ca42b034c90a521d80f2099c1cb9224a40f393c370920702d248647138385015a47728fed1fd0e91481e7559207070648741868e9104de06ac1738e4f1da2489c909827d1d75489e103839703ca066c3c088750ee148960cd9223814a48868f28770a43f04b40c1521da40e0e0c37086a90d3a0c6490dc2810709486637086df241701fc0b151dda3ba05b403e8d9ca40f1b84903920b1d760e1405582a0a4173aac430823f1cea09046ce805100fa099c90391d90dc21b7c72792111aca48640b4809b01562a540b182e706020bfc7138dfd1d22034c0d5920aa433099c03c9213032a06440c68f051bfa389c90bc0d3014a48563a087430e8a1c5c38d871d0ee21d8c3ac819d029a14a408852138dc20e12908c05100fa1b9c37280c503a6026c01681330306483e0c68a52a40f1b841c080ad01663aac430827d1d7608fc73a82411b3a014404d82811d2206ac13280bd23b20b9c18092071bf948360f287810e2e1ca4905800300c9481e02881d3005a294c71380d3240e482c0998d64a4170824087920983ca1d6c42a8786a40f1b9c3728182a40b043c03291ff8eaa47e643a8728a3b30cd41c14a918ee61d3e43b874e90c32a44370838110c20e12548ca9123f247fa430d1d910c20a0413e8e911d76081c0ff8ed11cea480e19a81d495231b7c353869d032a06447828dfd09ae131c548520190fa21728ffc6a70d3a06540c88f051bfa135c2638a96923303340698918a33f02048cf51fd83ca47ee38f8788a3f31b94353869d032a0644782852f0a56135c2b38a92909721e442551f78f1247d6052871f0e9147a637086df23d107560ea801b03b947ce37091f186020e028f7c07f23d147b60d581e4a3d7152c78251e981be059a8f3c7a123cb21d43a051e3852a47863d091df8e2e1d0405251dd82d205ac0b68dcb1b3a476e027809aa3b326748ebc701133d47165428e7495631b7c353869d133e265429784d113252a563708a8d815602b41c44a8980c20a04542c1ad03e92186370886107012a0e0308281035a07da540c0ab015a0e12534c70114cf1c3453f4915803a00c40e9486190c2245477f83ff150d24665298e26922b246430189151571246637186df0dba1a9434a859f07a20f1c5588a9d11322a2c22384291de524563818ab490c33bfc430819106023b4409189151232299c26e8993066629d2533c991066629ca48cc6e50d4e1a5454449159dfe1b9437086df0d4e1a5408d8a531c4e24645418a8514ce13740a38a81238a245248cc6e50dc21b7c353869509c613a45488a69151a051c25980ff12312a261e984b094a71b8436f889b80fe059a430c8611dfe1a9c352869d1bfa226c78385c709a6130454a85e11325226e380889b1512180c3848ab691371b7c54f86e114de226c77f86e50d4e1a5427184e9152e2a3c25991c701ee059448f81471c4d218617f830d05023b4477f86d91e0e475c6fe86e70d521a9c34e869509a613044c98a83066213a452988611519475e6fe80611dfe1b8c35386a50d3a1a542ff81f7035a169473a841709a63594260821913250e0e3708381870602f41c051d58dc21b74142866723a702fc1c251c38d6a0f3c29084b08f7b470c3de51d1836606d435847258e4a21c28e7c1230631473643587af90f21eba8e5c6b705660b7a8e4d1a300651ede43e87b6a38f1ad42468523238b03fc259487b90f6470e43e87aca3831ad415a8861820a0b7a410c487094d20664308690901321b440447278e4e206427c47c3904220bc3e151bf900a46f643e8818869f1b841a751bb89b646e624284a4a36f006401783e2a36b06bc8d851b38f0221d43d043518dc20d5c1a851b18dc20d423e2c8750f8946be003800307fe13041f78111235b1f848d5c8550eb546a61aa82b505b9469e2658544a34b02d405d8032a34706bc0d886b0a343020436e8d5d233f11c4224519d8cf61a0c13f919b88ea030a8ccc0dd093d465e28e846aa32b21d441151938a3a11ba8becc8722fa2ae28c8c6dd0dc22f128c7c05d019201c28c6c05d2317105c038518988f2461e3ed918590ea1fe226ac0f5038a00ca267c4d50d42133a8c1c6e50ad515266aa84f71ab915162a480bf0a8946060e881c9006545fe2648138906721e4419517d8c7645ee28e86f4a2f31abc350818b031a0c5a65fc42909f932660738160991b1aac35085cb0b8a0a0c0fa49c5938a326426e8cbe938b13842738c8c89271244249803286870ac41b28342938345e41948333138a13844e05179a2f20cac59784e1166545e64f284e113d1) (ReplayFast.packedGroup 6 0xe641c0838505ce0c340ca818d030a396492c824124ae374c6e7839702da244a92bc27300f202943a2871d0eb24956087921701a6388a90bc4c7022939666b68d95247235c24ecca470462276252ac0650006043a14cc29901491e8e39b88770f450e6638d82130732360a48dc759021d0e66139807905021b847198381070a0c340ca818d1bc23adc4eb8e0e870748f414080610dce1b9437086df0dba0bfc1c481f5016202fc0ca818d006206940d6818508920e0c1cc8e331c1e360c72c8e931d6e3acc0b684f70486246a1ccc22f073229548e9823f048235e252ac26d1c82363470e8eef13af05b490b43998dce1b940c286df1b02395c7068e311d3a3a8c122816d09ee246a1c1c1910162275c6ef42138502018410981ad0706084c140871b0dc2398c9208195032206341c082e7073128964338758943f1b7461b8c2f0c8e30a21ccca55045e06b4028806103ee495492b8a1f0bfa075c11e925904da08bc1cc91e2943f1a9c34e84d724c2287c51084c71ba60e5c6f24a219c920e5c7654a1f8dba287c51286411441498636e89ef13ea19044f8525984da49646f2525f8eb22dee433874494ab01f411781ad00a2018437286df0d4e1a740fb925504da495c26b8a5500e20fdc30085ff0ace075c0ec813909aa03f41ce809d08962dec6f28e371d96131c91a855919612dee353869d09ae2dec6e78e011c420e5c260925d8cde30125bdc26d0dbe2dec6e98df7072e19bc91a8c0e96f7034c08787590e3a1d145bd525b8aa611e25bdc26d01492956353869d09ae08bc37086df14aa496c69c8d351a9635146ae8397098e2dec5ff81472439496e136821f24b3494c70952578d4a1a742e25255845e383c7498de104e6494e0698aa9821e2a9e3ac8aa58e3a2a6e3a280a494af029433782998e920a643d4c71f0f5129566f2821f1a65292e00383f0947f18446f7422f80ee01e4706421385021b841098384845b21d43aa4213845e1b9c371828100fa096c030871b0dca1aa4352869d0d2a02ac0ca8191031a28fc03c827324a62a6c0fa81f705fe0b74525804700e2027c04d8169030603cc01983c30b4a17143008213045a1b7455281bf14b629543208a56845b08fc7198de1045a3ada552c6dd154a2aa43208aa68427384c1098e0ea4a7375c7028e2b1cda485c03e816902d6026c0278daa95371c6c03e8a3f04e601e40c68191032a02ac37386e304b62a6c7198e0f1bc23adc9288d47008e026c0b49216a4a300ec927c065249b02948f2d1e50e512a6e38d8a3f047e2a6a91cc0d3246302943a2871d0eb248362638116953709cc03c91e104e619bc14b4a3f831a06443708e931c1a377c136807701a61fae05287450e3a1d64906838088630a04030838385fe07d2117c6e70dc601f412d871b0dca1b7c36e801b005a00c49078383248202ac05f8195013e026c2248183089605a411781910fd508be016920f034a01e41398a3f153648c47078eb71d66034c27b8611086208bc0a6476790aa1d9a918c215042608fc8e98ec5026635528e9c27300f2184477fc2371d5b48bc3c84a9b9c0a39b49188e669497292c6a382191d59292e10a82131a9528fe37386e30502096c37089d707120bfc1868de51bc2084c6eb49d7805a483c01886df0dba02fc0ca8191089237846eb8dcf1bde37dc11f861109ee2a6a3f5c7eb1bbd0e0e37386e30502096c38d86e107060c340f88999147e275c6ef8e6323a6292a731c6e101560e12525c07d00621b7c36e8449005a483c140801b00c2026c0618169032a1faa51fc6e30dba28fc52586430cfe291a519ce6307fa34f24ebc6e10462277432389d693331b744cd899f0c8e26623f5ce931c1a3a8c74e826d00ee48c238dc6e107020b9c90a830d1bfa393c3f5810f0eb21c743a2871b1d5601e414086e50dc21b741c281951e0a159c2ac80a5146608cc4ea47eb819a034c9078e268e371aa437386950fd6485492482dd1da2393c0308e750e3648e437186a70d4a1a7410d82191e0e35940238071082e460c2d28eff0aba0e0c1868dfd09a61304577924b837e32ea924c6e105fe0e0290ac7eb1cea1c6c91c86e50d4e1a7434a8e91242a080c10082051aca3b44783805d008e01c420b81310266393c77484d31dfe12c46fe8dcb230613042ae84a3191148567488eab04de01e437080a50e8a1c743c2924a923309a437080a50e8a1c741c0878505ce07923f5c71b0fd61b841278eab1d7601e41338919032a06440c68f051bfa389c72780a50e8a1c743c292491d224854925d1ed24870b9c1c052158412081c6b28ed124864852924c9190e361fac7558079049e3aec13381911bfa02943a2871d0eb2063471380d3017a02dc0d6924783ea4836173810e92331b8490d89191aca3a449068e4ea3f347e43c04919923205a490c8e2724861aa434e8e4f070605ac18c9245825a372a921c1331c9e05ac6e552418dc2486a913c281063147ae01c80649233393c38d87eb049e3aec75582670dbe484c06082811d2206ac1c182e7244e3b441808dfd1dfe246408787550e2e1dc40ce85510aaa47aa906c6e107021c6c3f5824f1d76082475581ab04ce08f417381e5241a1e046fe871706021e8476883970529261e43a87808e371c6c05892428e3736743f5923d1c9e09f403a86e70dca3aac9209243016e)) (q (ReplayFast.packedGroup 6 0x1e411a52d78cb64b56371867a82c701fc37386e50dbe1b8413d82a10156031c0b18a5301b20622969c28d051e30ba559c27b054129ee559870714f51efe43c87bea5a3066c08792cf944a1dd2966c6e50dbe4b02965c7df07e14b2640187cd0e7d1cf63cb882b0e794b1e01b803b1ae24b1670292c3818e093c15052c18ad6151295fc94b0e1a261293dc07d24f54af637386e503061b7447c8985110649ee063824f24f52c26583870116111c7e38f88028f7b0da43de52bb87321b7405f818f0cc64ae66fb86fd1bf94ade13d81f4a56b1a7435384cca567100c8f2c0a523ca019a958c019008e06240b247258e4a2032957c27b15094ab637386e5017a02ac95882a094eb4ab495786dd14e94ac61278188903721e440d52afa55a1b7461952ad8e1a1b7494ec7071a49476e3a480a4a3b3385c1cc8de8900f21e44035191855e0b2a6d1c4491da92ce636e86e11672368c8c84b718dba1b845c28b398dba2ce41b2836f18652ce636e8b7106d22ce26d1c36d16453666371867e95631c246914a9f855e0b2253bc0d902cd29d63808c3094431c34692439983160e624c9c07f0dbe1b844c9499580fe1b7c37080370072361c6dd899381b205dc0b243839c1a184470e41dd850e0774109871b050e1a9434e86e30cfe19bc2e7838283bb1b8414281dd070915262a48d3483bb0a140ee86df0d3a1b7437086a7017e06340c881950cce08bc72c85bd0702135c1738a75144229dc4cf89950a5e264a53bc28914ee379491c8e1294ef08841cb8e4c94eb1b7c53f898f14ee29d42978ecb04423c0a537c26704d239e252cc4750a95244e75189132419265e370819113230c041c44917818a49ba38ec0d9241d0776143871d0fd60a1437386e50dba484c05f818d032206543338917030603fc07d856503ba26444ce8ab1132e139c77b41dd82660a1c3f582850dba484c05f866714b2077410a8d610b7a35020eec2850dba484c05f86630cce47645378e531d1a17f40ee4a6f850a1b7490980bf0cce02dc17f85bd03ea06b47384a59842e088c6a08d3d035a484248bca93017e02ac05889170266263452c8a6f02da38b469c8e490b7a2ac41118e4c94df382469a8e230b7a2ac41118e2494b335f46958d950b7a2ac41118d98931b02ac05891da922f1b9436f86e30dba220c04d80a1003a014c22484649107220c48b8d6902d635c248bc17102da368a441cda71c0205bc6ba471d863e1b9c37286950d4e1c741428917026612cc8ec9213031a060c54983630dbe1b8444181ff14de2a74536929d14b1220e4418991123226340768db294df1b7c37081ff0e0229bc54f8a5b253b051c3de4a93923e1c0448e4917922e0064907822f0e3a0a143708a92922f1c7414286e1122e483c1178a93870a1b9434e86a70322065494e82091a7234cc6ae84d70ace131c2ac8a92a53b06540c8891915623a8a4ccc6dd0cc219a414c49178e3a0a1413486a90dba1a9c0168917017e06443318669031a08bc074899924230b640e94999a53a4a1a48bc71d112f0a1490947bd855e1ef238ec9990412225c38e8d44912f26640ff8aab23e609a409988971cae375c6d580791203033c55448979556240403c8075112e360419a92109203012c34a86e50d4e04cc25989011332082c55591f304d21b9c36f86e107020cd490881dd03a60624014802d02ca4aa442a875b255637ec6f98da10b3637b42518d6d02e2245a955c10f01a6033c6d152a98e8e0292480c99903fe0824555828723e61b9c37286df0dc2374c7188d39120238ac03c81331b4e033c1c0810f066a1d5490881d310ea35d40c48029005a1cd401f8165010e05bc70049998e36077c352869d0b9e26623c7c8750f1d299e5338ab88e3b1c6c1368079014a1d1438e878503561b842d9924303d924660d58918a54f06ac952c5b303d94a8e2d981eaa543219c3c2529f821e377a94ec1ff041234f294dc2450482395a480c6e70dca0064023804b0092483c91e8d75030a38ac6d38e0102de09140ff8900a51f1dd48f8c8670e5947ae10491ea8fd71b848f882130fd601e473c47eb8426376c947871b04da1b843f552998c223a1294bc16903354a56052925f022d4a3e06680d3251d4a4e36f84bb098e153c74547bd85921ef41a25291874a11ba947d20f1c114a3605f8388a51730c43808c32a51316cc742473790ee1cda943d1e1052d4a1617391eca50716cc70452818b1e48063489201106149fe37b8ce8a4fb190c31f8ce8a4f7014404d52798f0249ba3c1c0790356495c11b878324ef21dc3c84b7b96f61e1293ac64119c549ce0b680a501121d0443a8734a4e3014c04f526f80fa011c04d526d8dc21b745df864117711e0637386e5243d1c8e3f2871f814a1c8c3a547178f021e2438b871f0e521f8c525526b84da08bc6a29269814a1d043a287170e3a1ca43ef8a4b949601a2933c39f24cb02941f8874524c7219c3ef52598f1220ac3f152578356079a8f4c3a307e9396637086a90d3a0c641c04ab78746131c1fa4aaf8b660fc2555c6e12485275e30883a309ee10ca1ccc07f23d10e0e36e8aab155e191c55b421384261c6c1c183991b01244e06680d3241e38321ccce9300ea09b414086e11c620e041c2830d032a06346ef8ea313ae38321c1c71b04260e0c91e82810dce1b94370807904e6) (q (ReplayFast.packedGroup 6 0x4ca2995ca4b0fbe219c3a282e7031a2a1498e8e5f265301e413880a4a64f0e4414d53259daa0bac762531d950a395a525ca4b26330b9c213818f031a0e6405f80bd016e02c436f869d0dba1b8435381f5005a00c40b2844902d2390476a8e9d00f209c4052874110ea1dc40cd84d706da0d942638ba6950b02f405b8a8494970b9c5258426a38b0b9c05e80b723894c5e4e18666949702f405b81fb138716a455b442783c229d40c683991bb637a46ef807904e202943a0874510ea219c39487df13860b9c98b8def0c2237f44518a4b1bf6109c1118de0a62f02fc05e80b701621b7c36e844900620e741d281fd1bda16a4902c3fd07e1270e1cc818f1bee06346f481e11bb6377c1388dd300f202943a4882b10ae1d1c42a87c90e8a219c3ef874110ea1ca453a80bf017a02dc05886df0dba270c5258dfd0dfa18441bc8def072211246f08031240a4c2e2d481f6949702fc05e86dd0cce228c2d48dfb080e292a4e1c399031e37dc0c68de903c2376c6ef82711ba601e4052874710aa1f244e18de10722088c1bc8dfb0dfa228c6fe49c38732063c6fb818d1bd207846ed8ddf04e2374c03c80a50e9220ac42b874110ea1fe405f80bd016e1b744e18dd7035a07dc2d492051bfa16f43318dfb0cd24aee20392ad8ab211fa902c0ab017a1bf43298e718cd20a9a4e1c39903c2376c6ef8a75017e02ac05e80b10dce1b7c37186dd0dc206e410e8dfb114637f43088def088a1124150802f04c202640b248a3817e02f436e85bd0ccd109e1cc81e11bb6377c53a80bf017a02dc05886df0dba4abc95b81fb1bae00c410e84491bf637bc2de86111bf9078653a818f031a0e6405f80bd01621b7c354869d0dba1b840ef831d03c2270c6f48df704ea228c98c92ad014a35b43a087430e8a00dc43a887710ce1cd438c87851bbe06ac21381ed02ca16a40b48667010e37f411886fd164d228e1cc818d138637a413a8dd303c21aa434e81df063a29d46f082090722228c95d49c3938607841cc818d0d521a740ef831d031e39c41048eaf1d6e38cc749930b10aa1d6c3bb931d26424c4a738c1e11ce209d45b14b7ba3da38c25b1ca5510561e240f2800f000a48124e1c1e1031e2d8c738827513862954415878923da3a8a52ac7310eba29524e1cb631ce209d40f089c310aa1d1c3c381e5001602924e1cb631ce207841cc818d0d521a740ef831d13864c7498b89cc83d72dec0f553178d3a077c05f80bd0d4a1b7437e8e4f254b199c33192918cee172a4e1cb6303c20e640c686a90d3a077c18e86df138539c60f08399031a1aa434e81df063a063c05886df0dc2265471d8edb00ca1ca4396872f10ea219c42a87550eea4c74087811516be0334296931696c729d40c6820304224a4473880bd01560a9c10881e107320634354869d03be0c740c78b632616215499092a5031e4c8c98e8f050cee3c0a991ce4d0cee393a990c6df0dc22d7c1b48b1aa54b084405e818f03c20e640c686a90d3a077c18e80ab054e2d8c0d5807904ea0784052874510ce1e14952531d8eee1d6c05886df0dc2043c08a80cd0a524c5e0b2816903392d8e3728e311d462d8c7534e71817a02ac1538203042207841cc818d0d521a740ef831d031e1b845888b3f262e0dc498e8e31264239b473886fd0cee39d2990c18f0dca3a8c753932116c719dc75585670dfa15645b15321817e02ac05e86dd054a198c1278eab1b021bf403a80a506f21d1c98fc8550f914c7613a81e1031e02fc05e86dd261621543ad87770f920de49898e491c9a1bf497a8e4ea62702c436f86e126254c5e0f0818d01621b7c3708e3b1d324c2c42a875b0eee4c4e087819b019a4c4a0f0ca75031a078417993170412080c1088eaf2523397c4658edca443029491081a091973a6405f80ab017a02c437286df0dc61b7415392c30cee3b7c3088ed511571114948844883c329d40c683990dc2374c6f4827503c24c341048391257622ac1b788caa5770e646e9818d1bd20e4405e86e1014a478c3a088750f42377c14d82310cd24aec5c541e187324ab46b68037031a37a413a80bd263202943a188770e321d0443a87290e6a29d405580b10dbe1b8403281e1084e05940b48087263708f415044278732374c05f80b10dbe1b7401780cd01b2112400a8da11bde109c0b88088a55b0e640c68de904ea4c64052874110ea1ca44c98da1007201941018dd7255a49ea98cc0791bbd4c5e0c682f3132a019439488750e821d54987931584de3a62989c16902c94c3e0c6818f1db64c3c6dd80cf2623131c088530f831a264c6c3807501494c3675782f31bc14ab61cc92ad1bad4c2e137807925514c260698079067e0bcc983c14b25c228943b24b3996722e12982c82b0f2d4c0e33b8660a3eb47d43e5530184fe199a97ed2fd1c4d4bfe2248e66a5fb0cfc75552fb88923aca3eac8670fa91f963e687e4a5f309940638e7904e63a4497bc677054d4bd633b8662a5e71c044ab51cda39a2a7a919c33f014a48cc0a55185814a11fc8c28740a5e309fc33d52ab8dbe1b84955810f00fe03340b252ef9d260cfc75752eda51e066a218c1ad08614bae3808d14a5d306b40e94dab806e00e46d58d6924f636d2973c08725cb019c971d1f10e714b86069810ea5bf0cfc11a52db8dc24b6a96ec061255d4b6e0c68860a5b3) (ReplayFast.packedGroup 6 0x3a2c0f08e0925c21d5443a877125f315640d04aab847a2632516c52d145922ae55588aa9ca7080c01d80648f27394c3c988aa9ca71e4c0f083671c123a04970875910ce1f1c73c8daf84e2292e19f83748f2704340f081970d521a7418e836714963824740807701a60bac9868d7d25f205a40b58daf131a08f473c8271067e4cac93d8e53007606a474482350f261e4443388770e5a1d643b980670222137c0d0532b9b5e39fc37386e304b60b6419b5319a3e21e9297cc1e125f23822986c1e11c1205b497cd2c5067e39e2962c0d300ee4b140a54a4ba5f207841798e1700ee043405580b108064c3c01a80370076361c72f809b24f608f4986820904d2478a1b3c10d03c21b841b382e70702292c1798e1700ee4be4201930f006e00ec6c38e5f24f64c34989c20904d24934035530f83c2385c069810d032e1b9436f80670e5221d43aa8111258312ec960530983563a6297cc169261206743ba88670e5a100c97c53098dc20b9c1c082f3260f157476c52f98dce1b940f0818502d21b84173838105e6385c08681970a4e019c035803b04124c2498652c58dbe1d943b1886710ee1d643b98e5982220674537c4bb0aa21512525c6e106ce0b9c1c081e10dce1b947048e8100ee034c1b2836d149605a40c1814b01fe1d943b18b9d1d12219c43b87590ee6044426c819c94971b94370893b033215ac5da436783c202ac05e83671156382403b92e10eaa1d6c43a88550e6a1ca43a380a51496394c01d8065043a08547468e7b05424be411e93131af9292e5258065006e35f493d8a6f1cf5292e0f08e0900ee02ac05e82891cf649ec1508d7d047a00dc98948ab83c202fc05580bd01621b9436f86e30dba292c9628e591c1e29d4706826f16c608441538e250cee389c45583829cb34b1403b92e10eb621543a38e59261d4b16104826916c53966970875b10aa1e1c3aa88750e5202fc05e86dd1cb24c1c5b192c500c94c5e2d48666a60f02ac05e8211054e4c1c13b8eab0cee3a9a989c16d010d4c1e3a3807701493966970875b10aa1d1c03b8e58949702f4525807725c21d543ad887510aa1ca43a38787260e0824101930f2586396472b530f9cb23a4a519c6671d750d9e0f086e70dca06141b38a4b00ee1b9c37281e1030a292c970875510ea1ca43ad88550f0e4c1c10182090eb2219c3b280d302d228cc0a6814b09ee4c2475b819525dd4c2605e92c31cda395c0ca93091cbd4c1e05f80bd0dba2d8c032826f258b09dc00281e90b52199c7554a4b83c2292c5b1826f1c19292e0f080bd0412080c7414a3382d2078436f8a3310aa1d6c3bb92e1022a067425d85510a8a131c7114a338dce1b940f0818502d2043405e872f1496019410482031d0628cc06993069d074b147074a4b8f0e1d1c37386e503c2061405f80b10dbe1b7401e8a4b088a116c74d8e5984de0292525c03b000a02f47338e590412292a72cc0bf017a1b745b181e904ea09dc2d48ed50cce4852519c6e70dca07840c28183017a018c03280670412080c5198e6714974b0c7594a33809e02fc05e80b10dbe1b74222844908b628cc04c80312586484472c92ee86cf1b9c37281e1030a05a405f80b10dbe1b74704807701a64b843aa875b0eb221d442a88670e521d1c3b2814b029a0d9c742844508b63a0c48dc403084f00f4033436780ee13dc74581951d020d9c05241e1831e0784213930f1d15109e213818f07324c5c48d89c38dca1a7435380791c62131c26b85670ab2238248dd3171496109c0c7818d0732270c74c9319014a1d1498988670006246a98cce310dca1a7437086a70ace135c2ac84c719860dc45d05313884e38c40c68e99149602ac05e80b10dbe1b843a0874510ea219c39a87710eb2043c98980cd07220594749816905424cac11e80869387292c213818d1386000c4ca9217821e09c455349c3a62e292c213818d017e02f405b80b10dbe1b74370921702ca00b401780cd0892043c3ad88550e8e1f84052827103ee270c76a5217831a4c649968169262e292c2138a75014a1d043a28747265621d44338855242e1dc43ac87c9048208c408a8e331d5e0674296837aa65b09c41338eaea63305a498b842714ea063c0c683990dca1a7437086a726324cac0528271046638ec2b384d70ab2131c5d0532b9496109c3a0874510ea219c3b88759021e033c99593130e260672995cd751326369a98cc169242e08f40b15217a62e292c21380870e72219c3ac9216a62f292c213818f031a02ac05e80b10dbe1b8476d8e491d4601e413880a50e821d1443a88670e6a1dc43ac9313021e0e440668003019e3adc0b28dc5054205a44c9823d010e3652525c1e1031e06341738a4b1d163b6c751807904e22a1473692511496063c17381e11d162a147368ea314ea02fc05e80b701621b7c36e821d03ea3c0c01888a308923c143088eee94970784525930f9cf20784213818d1d0229d405f80bd0dba01e413880a50e8a219c3ef930f1d0a184498b8e90a61f078421380bf01621b7c36e8449073a0e9426383ef07fa3a0a525c427031a292c3ed87df0fc221d443388550e521d143ad932b00764c6474c930f04e6019476f821d11463b7298cd32b0076292c3ef88670e8a1f6c43a8729265a019410e93191d4e01ec45180a5265f09e4755532d94961f7c43393298e8a)))) (q (q (ReplayFast.packedGroup 6 0x1b747778449073a0e9490249d98e0e33a24cdce9903c208bc05f80b10dbe1b7401d81a9002a08dc1ce86111b451f1e1b380bf017a02c437386df0dc61b748fa866304262abc4ec8c0f0f8e0e441cb82931dbe3a6475f8b27006206b4224825b1daa18444cd4b2786ce078470b822f017a02dc0fa82e70606494c6f447c7a3ea0d9c05f86dd017a198c10986e713b2303c55781e1045e1b8c3708b2716e2389c7558a6504b606b48f1836703c24bf471380bd016e087c0fa8ed105ce0c0c1ba8dfd261a1f1a5b8c1e106ce08bc05f80bd016e02c436f86dd23c6085493081f5263a2dc401881ad0c224bfa930c1e1045e02943a388550f920b9c1bc864114e92c9e0f08367045e385c05291e30e8a085410f8b26981f02fc36e80bd0cc60a441478c0f24c23b7a607c28f05221b844e7828f052202fc36e80bd0cc6078493092fc93b30d9c05f86dd017a47d4331821303c21b7c37092bb13b230dc6078b87185e08c47558e0d1d321bf40a4814706de3a8c0c992d11bbd276636e86e107220a344ec8e98a5770d9c05f86dd017a47d43318213155e078495d822f05314aee1cb839103c2385c1b3822f250e029410a8745164f397c5938867150a37a43ac82e725c147d637191f50cfd49fe76d81931bd147d61b386e323cd29961c8833f14c9479e4518682964f397c75f830315092abe996826b1d310d9e0f086e50dc22c9c8fa819106ce38247168e811d162abc73d83911cf2159c746c33f0ab22dfa557c3671c5a0784704807724fe2c9c74580a50e8221d43fc80bf0dba02f455786630cd24bd495d8e8c86cf2abc593836723ce39249998b311d6e0e443c381ab1d454cce8f38aaf164e08241088eb725ea3c0a8f3d27f017e02f436e8aaf0cce16a40f0933323ce4cd61178e0d266306ac99051e7a66649fc05f80bd0dba2abc33385a900ee479c99081ab1c61479e05f80bd0dba2abc33386a50d3a479c2e885caa3cf01dc999836724fe02fc36e80bd155e198c3349331014a0e448f3829aa6670824108933183c22abc99a80770c7a02fc36e80bd0cc64ccc93f871f26614cd670792f51c494cce9918e32a66302fc36e80bd155e198c33485592657100c23f5309867e2ea21b3d27f017e02f436e8aaf0cce16a48fa819106ce47649848077264208241088eaf25ea3b7293fd1f5032249fc13a9314a4ff47d40c88e8104e239e2557d1f503222abc774cee904ee09e47404ee99d2209d476f4aafa3ea06445938aaf1d22393c76f8f051d5607847138077014a1d0c43b87910ec602fc05580b10dbe1b7419f81ab046a08f48ee814b029e004427b8ef3088a112422583a51dd20ff491a4aafa3ea064459381e1155e3a2c76d8e231d460cfc75181ab03c2388c03b80bf01621b7c36e80a50e861d1443b88670f221f7c11d86111dde11241ce83a50b6648169028ee4955f078405f80b10dbe1b745578a75045e0e0c05284490e8a4a0c1ce83a510ce386c3ef9204955f2abc7188077014a1d1443387df155e49fc3a38855105247d40c88e990dfa4b2c27b8e9ca597156429a52918dbe3a6474e86fd09ee338a93fc0bf01621b7c36e8449073a0e9474d8e790b664812557c0b1017e1b7c36e91f5032201dc052874710aa1f2493f8449073a1d1443387df252238b42018aaea52347d436e80b10dbe02fc0c88077014a1d1c42a87c924fe1114225874110ea1fe49484bb58ab22ed2948c559080611e293fc6df0dba4a441ca927f1da90e5637e833f072a0dda948c6df0dba1b8471d8e41067e184427b8baca3eb0d9c6ef83671bb64a440f08dcf00ee02fc05e86dd04de47d46fe86670b524b2c990d1f703cd4b2e10482111bc24bd46fd51f586ce376c1378b271bee07846e786df0dba47d46f7927f89ee184493f51f583c2373c03b80bf01621b7c36e8449073a0e942d98ded07fa4992593c36703c21aa434e86dd0dc206540c9831d1bd2373c6ed91f5041208446f08dfb1bbe0cfc97a8dfd2596078c593864716454b2e1b381931bb647d41048de1042237ec97a81e11b9e06546f48ddf067e4b2c352869d0dba1b842e78bb8a597064c1b38ddb23ea08246f082111bf64bd46fe81e11b9e06546f48ddf00ee09d405f80b10dbe1b743088def014a11243a2839d10ce100c96552f5817e02f436e92f4a3eb0d9c0c98ddb252206546f48275017e02f436e91f503ce16a433385b31bf94a460d58ddea3eb064c1b381e11b9e01dc6ed81951bd209d48fb4eff867e377a5bdd1f506e92cc605f86dd017a198c33386a50d3a4a42465c6111d311e1e13480bf017a1b7433386630b5219a40f391b305350d9e1b381e10f0e26f44658e00937b065471d48cb80ee1e1c59883670dc239244de82090406084446583811c620b9c1379238919702ac05e93091d5e397c76e82a1119608f474c826f1dfd26f63c38b31137a4c549848077017e02f436e80a50e8a219c3c281e70b52199c2d98ede90bf21e442f8690937b2cc41b386e107020b9c4de826f1c6126f65bd878910561d74970478796620d9c0f087871c011e561b489bc8f0f01dc1798275015602f4970875b10aa1e1c3ca8b7b041238cc71882a103560cfc11e8234a61b219c3ac92e096630d9c71648ab8dbe1b84990836506da2eca3c9c6df0dc22cc4609836f16f90d9e370879324860d9c3c988ab032a) (q (ReplayFast.packedGroup 6 0x1b7435384d7032e192c38d524393ae2aac0f0822f0e821d0c43a88770ee21d8c0a680d31bd2374c0ca8df70ab206726d1c14313ae2aac45181e1045e05246d180a51bda3ae60ca8e599d3209cc76f4ded83c202fc05886df0dba065c38d82731bbe3a8c26384f702223a743ad844910aa0e741d287e107de0ff474d4da395561b7c3a0874510ea219c3b8875906ce149c0ca89bd1cb249fa1b3c74510ce1d644eb81e10dc2065c1b3924325c10d9e4eb8367017e02f405b80b10dbe1b746fb84f71bde11246d183a51bd9275e55588a303c208bc086819124fe3a6476f8273014a1d0c43b87e91bae275c76a4dd783c20d9c1178aab11463b7c74c8273014a02fc05e80b701621b7c36e899b8892368c1d28ed28287051c0a1898d032a228c4c6871b03221b7c34e86dd0d4e135c3e3864b84e6377c75184c7196a192c65c47c7931a06443e38367249205a455581e1045e02943a0874510ea219c3948759133605b46eb8111098e3b2c6ca927b1cda08649284dd79bca35b493d8dd700760864032499b9d724c446e9498d82d22aac45187c703c208bc74c8edf1c7609cc0b5816d014a36ec6c3874324f6263443b8e5f047a1c643c8899a9557228c0f0822f25ea029455592caa57308bc36f86e125f62ecc0a880d325714bee97e833f1bbe3a8c37e84c70a714b2e451836703c202fc05e80b701621b7c36e930f0892368c1d28e1a9557078411788a325ea02943a3885510521d1443387590e8221d43b88aab26723aac718934325f63a8c37e92caa6732aac0f0822f11464bd4052874310ee1e443b1833f2672052a9a1caab03c208bc45192f5014a1d1443387590e8221d43fc8771017e02c436f86dd1c62100c97d8ea309ee156474e8479267b112c222533b9c6205ac6d94aab9556078411788a325ea02943a188770f221d8c99d833f02a24ce60078235047a4ce299dc16903c208bc45192f5014a1d0443a87290f8e38c4201816d1b0249ec72b8d798076019a555c16903c208bc45192f5014a1d0c43b87910f8e0a1c0a3933b267a4d0c002803b1b56395c6bc8aab04694d0e0f0822f11464bd495953418806019a99fc44b08f14cf60b68e311c5606a41218234a67705a41b3836303c202ac05e80b70d521a9434e81ad24f607dc0fa88830b8a015415385fd03b20b6408f8316a6731f1c99bc0ab017a0a82999d31b04694cbe00d81f6a63b1a9c293869d09ae1b7c3708bb3174e13dc2638deea61f0784986ca750706389a97fc61108654bee0f08e0d0326377c97092c506ca066a97ac271265d368e3a288670fbe0e7401883fd26160fc2593c91b1c35228e05f86dd017a198c33486670b520d9c45181e1045e02c436f8da3164e3a9c1388403014a49843a2847b10ce112c3ef844507e20e8c7784b279b4602fc36e80bd0cce16a40f080b10dbe101c59392f507e20e741d184491c814bd611787df10ce1d1405292bb84e238c2593c0b1017e078411780bd0dba199c2d48da3080e498433186690dbe4aec23f8551164e1f7c3f0886710aa1d143ad80a504e2383475181930a8a377c25d92d181a60442593c6df07e60fc425d83a30a8a2c9a95dc0b1017e078411780bd0dba199c2d48da3080e498433186692559498636f86dd0ffa200c43387cd0fbe1d2c1f880a5073a0e8c138920588923a728fac22f1c1a09c4709c5592309368e05f86dd017a199c2d483671146078411786e50d3a1b843538da314ea385c7068e25249206440ca84071c2638042b384d71b9e388c1128559098e49a41198ba09b4702fc36e80bd0cce16a41b388a31b463b740c88195080637ec8fa8f029b47368c75c8e3b080e0d9c92481911c6e374c11280d3098e01ac8ff81109d7326f47244da3880e02fc36e80bd0cc619a433385a90dbe368c293819524fe034c75c83f10fb61f8443a88550ff21d6c23f8a6f02213ae6003930e9b47101c05f80bd0dba199c2d483671b463b6c9248ecb044a01ac39488750fb60fc41d18b269b47101c05f86dd017a198c33486670b52368c0c88eb923eb034c8f34da3817e02c436f86dd0ab211fc3fe88670fbe0fc41ce83a31b453ae605f86dd017a198c334836703c2065c9248de50ab2089423f806b146747c43fe47c786ce078405f80bd0dba1f1c7078a331d5e06440ca82131bc23adc33388a301a616a475c840723cf131c08891e3a35a0fca8e2c6110df22f12674c271067e00440098151085608ea519c1e1045e1f1c7498271014a1d1443387df017e02c436f86dd19d23ae42038a3307e20e741d192fa946702fc05e86dd0b5216ac5194ce98e8e21543e4874510ce1d640f087c71c1e0d9c749833f017e02f405b80b10dce1b8c4518ebb1c6633a475b81931bc2034c08792c505ce05a40b5816d1b6a360c542825b131933a67498271067e1b7c36e86e10dfa2ecc1bd84f705ce3acc224803103e9303e26386fd174d1f1e1b380bf017a1b8c36e87c723ce198a5b8c223080e49a23e3c7c706ce084c71d8c0f06ce084c55787c703c208bc36e86e119d202943a28e011c62219c19f8b8b170a1f7c3088b709c7f00ec10a806499d307841b3822f1d564bf405287410e8e21d442a87a10f920dd48e28215047e0a52607c3670f8e084c1c98e3a96e302fc05886df0dba191c7208449073a0e941f883fd1c7d2c9e05f80b10dbe) (ReplayFast.packedGroup 6 0xe5427a8077067e09c44cb80a50e8221d43fc8aa4976b0e94063846e954b1bf4370869d0d4a173c5df86dd0dc22f1431f840308fe14a495a8ba6932f3a44138869d0d4a173c05287410e8a1d1c43a886710aa1fe43ef87c910c6265a049c0930891218e2018862932f1b845df837b03c62772431c0810dbe1b74297852b07de11e41ce844b088d13d60a186e109ea218c90d8e9892271c6c76f486389ea007c03b8eab1cf23a6413b8913154a218a489c01f1d5639e413b839501021b7c36e80c1181d218e3c2875904ee050c370838905ce4a8c489820d1bbe265c74b44f5872a020436f86dd09ea16c60608449073a11142258e6289eb0e5400f925125ea020427a84f70dbe1b7419e80af181d0cf6201807725ea02943a088750ff23aac37e86e30dc20cf42d7867f176a3a4a2d7c6e117261b8c153867b0c024b2a19ec40300ee4bd405287491056215c3a088750ff23aac37e86e30dba0cf492185a90b5e16c4348886310b6213c965867f1d2619bc30d8d22a597018404086df0dba07dc018844708960a9c962c66908f5494600f92511d5549c601b808aa4a31bf400f807706c63ba405287491056215c73c92498b66490e3368652912f3bcc352869d0dc2490a1cac01f09ee01dc1ca8265014a1d1c42a87c91d3a225c76a828104fa3a1475989198412246244bc4f7112e3bca921c5cf25122efa1cac4f7003e3bcc03b8e9d04e602943a388550f920e525dac66f17912e3e37286e10ace2ed4720439582861b845cc82730729225e13984f7072b0e54720401f8dbe1b7444b801f010211cc222844908960e741d28ee5007a0ff403b8b8f04ca09fc1418eb71d1637b610489bc971f1b7433186670cd216a423d91870291007e44b80770dba007c060826504fe0a0c1428eb71d163b6c5c78ea2803f225c00f8ea30dba199c2d488971dde050c37092051db60e246f6923587460522902c6dd0cce16a403b8271014a1d0c3a2887710ce1d8c3c887df19d2052620183f0803f225c77781430dc2007c0a44ded85ce01dc3ef87e110ce21543a2875b014a09bc745830d25c2078200fc89708060e8c05780b5003e01dc36e8ea304e202943a087430e8a21d443b88670ff21e443ef83f10b521984334847b089610a4226844f04723b946ca89d7847a49c244bc897050a099406080b309ee1b7c36e89d7181e3b524ebc897050609fc13280c1016613dc03b86df0dba275c6078dec937b26f405251c58ff211ea6f6c6dd1d663a145c7c1ab0412029499087410b5221d432f87a1072719a41c9829a93af225c05c89d6912f007c0a186e50dbe1b8c36e8ded0cc6199c44b8081088a112401283a5018611bc06385670d06180420186e1172614ac5c74897912e13dc8e24ded803e225c8f384f700ee1b9434e86e10d4e11cc6f684d703c24c74263852b0ace2e828f3c1430dc20e1474c51c582861b845ccc3851da9225e36f86dd240a09c48f3920504e22e6427b801f00ee1b740f080d3014a1d043a1874510ea21dc43387f90ec61e443ef814b238a02d405d80af0806254c44b8234a40b13dc36f86dd1d3a275c0408473004a11228fecd8d04be29961208a649733017c00f86df0dba275c1388b9923cf02042398c0f888a1124225839d181d2e6603b86dd014a1d043a2887510ce1fe43ef8b99238b198c33386690b52375e201847f0a520fca5ccc07709ee02943a288670fbe1d0c43b87910ec61d0443a87f90e52017c05a80af0806254c11a889702962aae001806692a7069400981ab07e24c2c742489782d21b94371823d112e026c050805308c9225e37286e30dc211ac6c68085173214ac23c401f803e225a0a4c3851db5024e01280c2803f01dc36f86dd003e020423984450892112c1ce809304ca2aaa049c6e30dba007c04086df08e611143728449074a11bc1ce80250896375c0a481430cc6199c06185a9018e024c341860112a63ae66ef840323cd007e00f84f702861b8476a8da3850a0e1200fc4f70dbe1b7419f8da3003e009405d92049baf375c44bce591db6050c44b4e59867e3a8a6ebc4f700be368c6eb80770dbe1b746f6808108e61114224844b073a3964731c265181d396637186dd00ee13dc6f680810dbe11cc22286e508920e94237839d0896017c0a186630186199c06380930d0618044a9c1470806303c11989529bdb050c3708ed5050a265c1c48ec505ce0c34742826f035608348fe80a49baf017c0a18e9d010211cc74c82851cc6030a6d1c33f13af13dc0a186e50dbe1b8c36e8e9d010211cc222844908960e741d2846f13ae303e03b8aab880648d24ebc26504d6030c0638e92937b1d148f88068931b1a9c34e84d70dbe3a646ef8ea31d56131c37e8cb891471b8460747c7867e05423a5c00700cd192e3a580a486cf0cfc36e86e1238907866fb84f71bdd051697a8e588287078411788a30286389c70692cb04e602920a1caab11461b7c36e86e1028605145d68367032a3a6476f8dd70c223b521b3c6df02861b743708145175a2ecc4eb88a303c21a9434e81970e36191c3208bab175e17143008403171905160a189d7155605141b38195137a4b146f4436793ae228c0f0822f032e1c6c1b380a504e637b40698dde828b275c4518145131a06546f687c68287050c4eb8aab114607841178da32486029475c86df0d3a))) (q (ReplayFast.packedGroup 6 0x11fc2108b8d189e14b472c536188e6100c03b935b014a4d7e138935d84ea39e29adc7430e8a21dc43387630fbe4d541f75359a6b216b474584c71bb54d6678184c71bf54d5e03b80cd01ae05440a6833f26754d5600f807700220e8c0a8833f1d394d4e052925f02214d4605287410e8a21d443387290fbe4d3e033800707dd481e37186dd240d4d36141934487270c341c4401f8726007c36f81432306152a9a2c6dd0cc6199c33485a926894d2e36f86dd2693020422453478b6639e29a2c3f3230e11fa8f3c70508fd2e663a288670fbe1d0443a87f908061b7c1d1923507de16cc25d8e7b0a8a19bc4584393803e11c4060839302861b845cc80770726007c23a891323ce09cc052874510ce1f7c3a088750ff2100c36f83a307de12ec2a285510cda11fa936c6e124da2eea9a1c26d04ee39ea935c0631d2639e410485b324d5479e1c980c123cd4ce62388e9ca6570bcc921c61116454626030827b01850e4e36f801f072611c404086dd08920e74222844b231209c403b80a50e821d1443a88670ff21f7c921531d881a11e2985c0810dbe1b7422483a5004a1114371827b0186031c8c9495387222e122d8c06b251e06822d7c0770b5d0e4e8c4827100ee02943a288670fbe1d0c43b87910e8221d43fc833f003e050c36f83930b62153c2a584bb0aa2100c1f783f3002608ec31f847e8b6346241388077014a1d0c43b879107260d9c2d880610c7a1d1443387df067e1b8c37080c10806254c11a823d25963acc33f866f0df22f22965c0af01820a82458c55108fd16c61c9863d231209c403b80a50e8a219c3c2833f0d4a1a7437085cf06ce3a1444b9289035607b41b68b828727007c37186dd0b620e4c4588ef308ea481e14186630cce16f434148b1a31209c403b80a50e8a219c3ef874310ee1e443b1801f02861b7c67488b10182481a1c9c5b1231209c403b80a50e8a219c3c2874110ea1e8400f86dd25963bcc7428eb308ea082492b85a90726197a2d8d18904e201dc052874110ea1fe400f81430dbe1b742d8827b11623bcc23a86630a9619a42a8932a916301848c4827100ee02943a288670fbe1d0c43b87910ec61d0443a87f9067e007c0a186df0dba1b846748403246a490c1f785a9089610a422784bb265e22c411c854f047a02bc23a809f1b3916c600f86a50d3a1b749658ef308ea16c2965d18904e201dc052874510ce1f7c3a188770f221d8c3a088750ff20cfc00f8ce902861b7c201924307de10a425d823b0a9e06ac23a8e90a4871b7c20183ef14de11e28c4c01f2312490a49ec3911279462636f814308e2152c2a880810dba11241d2839d088a112c74d930b07fa4622921d24304f2007c03b80a50e821d1443a88670ff21f7c96592fb9d3a1b7c1d1930b25f63a4c3378403261f11fc53783eea617050c36f92078a9e12ec90352fb84f60e8c36f80af08060fbc25d85450aa239c423f52cba486492613c8077014a1d1443387df1d3a39e42d99234a487007c75581430dbe1b7423a854b0aa2492414186630cce19a42de92431d4e1f6c20392b590ea4a963fc847ea4933b949289248a54708245b1c2f316c5494613582751cf5492603b80a50e8a219c3ef92438dbe050c23a854f09763a741d1920788060fba772c4751dbf1a9434e86dd0b6309fc95245af81a60e561799294803f007c1ca85b1240e0dec76d8f0504e601dc0a186e1014a1d1443387590b5e3a2c140838905ce0c345b8d2e11bed16be13980770356218c2d98edf26410dee03b833f1e0a09cc20180a50e821d1443a88670e521f7c921837b1d6e16bc37186dd0dc219bc33f8bc90c8e2f022d7c0a50e8a219c3ef874310ee1e4493483f116e20854009839f1e0639b411a8ee5035a166c02c823d03ad0dee2018f0504e602943a088750e521d1443387df248601843a388550f921d0c43b87910ff209ec2d781490b5207dc0fd81a505ce08ec323837a8b5f09ec13980810dbe1b741ce80130892111c11d80af089616bc320847aa4873c1474585b324371d2c1f85207872a3a8a76fc2091d6d398e7458f050d4a1a7436e86e11a47173c4cbc5b3177116c600f83951e0a3bbc03b81430dc216c476d8ea304e6265c745828107120b9c186925303c1265e1ca8ea300ee218c48c8eb690c7050c90345b1803e0e5478283671d4513d6431866f154a19421cac01f09ea0e542d889971a46244a552c0810dbe1b742018c0f0c7e2a92607c40301021b7c36e8c0e9a4701dc13980a50e8221d43fc874510ce1f7c04086df0dba100c3368aa588fe11ec294844b07de0e74223499780ee0cfc4cb827b04e2029455287410e8a1bf443a88670ff21f7c691499784e202943a0874510ea219c3fc87df132e2a9437e8d238dba1b845e286df01021b8c33f8bc90c7e100c607c14907e60e74294933f088d2a9613880a50e8e21543e4874510ce1f7c3a088750ff21b8c3708ebb10c619fc1bb8bc9052627724cbc0a50e8e21543e4874510ce1f7c3a088750ff20184431837b05ce265c2d481fa932f02943a288670fbe1d0443a87f901021b7c36e81491bae0e743348449015e0a9a2d8c395132e020436f86dd0b61265e00f807709ea265c4898273014a1d1443387df0e8221d43fc839510c601dc13980a5154a050c37083851d012a963a4882b10ae09cc9244997803e) (q (ReplayFast.packedGroup 6 0x22bc0a280a50e8621dc3f483711d32244c76d8a2d0a964c2c76a43718e8a219c3ef874310ee1fa43b18861003e01dc0a186df06f6153c2a584bb26160fbc1b880110f8d0dee00f80771e0a3a8c1bd8a2d1ddd22be201886104f61b743318677171a22bc76d4b8d8806050c36f854f0a9612ec2a8934c915f007c03186df0dba1b847519205067e22bc777499b8466218413d8061003e01dc36f86dd171a0514052874310ee1fa46588e99122628b476a8081133532c63a388551052149c00f86df0dc24c2437e8bb30a6a0cfc2ac8e30971b100c119886104f6007c03b86dd0cc619a45c68cb11c75234e22788d29963149c66a8e12971b218413d82330dba199c2d486630cee19a42938403003e01dc03186e50dbe1b7437085671962492471880a5067e2a64457c8af171a111422483c3083932c636f8559255a238c930423390c209ec0a186e1070a08ca5b8d2cf034128b61d192fe904721840a1827b242514e636f86e117662ea42968b9e867b1a9c34e84d70dca159c36f8e311bbe15642638cb0846708cc0a2801f00ee029419e874310ee1fa429c8edb122611c476a83a3262914e64308233028a01dc052874310ee1e443b1833d015e09ec00f8539067e054400793328a733a8c23883718e8a219c3ef874110ea1fe497d8eaa867b100c119886104f6018400f8077028602943a0874510ea219c39487df067a244c29c83711d7e1cb42d481f7035a397c01d821900d11cb6052874510ce1f7c3a088750e52100c90d45398a4e1b7c34e86dd0d4e135c6f484c7196a0fcc3238cb8867b01dc052874310ee1d8c3a088750e52149c23b8403015e007c9b2874710aa20a4212886104f6007c755853909860cf21b8c27b00c20c0c95b81fb005a16a409584bb07e508ce23a8077254a02946d58077254a02945b8840308e6218413d86dd06e209c476a8ebf074608cc33086771dba08949aa88750fb60fbc219c4bd1db108ce1d182710806007c03b85a90b7a48d476e87db0fba089443a88770e521d8c3f480690866000c119815086e3218403b92a5014a007c5b8840308e609ec36f86dd1d323a7474b83a326da198433486771d4e08941b8806b0e5221d43ed8a2c86e301dc23f87fd10061fe443387cd10ea1cb43b5882300d214d4001837102a1335637285590ace33529b6c4030b5216f491a8ea70fb608949b5c87526ab1ca403552a596e2100c239847510c209ec00f80770dba1d043a18a9910ea21dc2d487290ff21d8c33086690cee11fc9528edb1d463b2c781833f044a05440018068a54b1b742398a990b52198433b874510ce1f7c201801f0dbe4a9495d8ed51dba3afc1d18225145b28b41f752bb803e1b7c370935b067e14b45d952a58dba11cc54c85a90cc219dc201801f0dbe3a6474b8ea726b608945164b7188e611d4057886104f6018400f80770d3a1a9c5b880a5054e196c33b81fb03ee0c0c0d684d71b561b7c95d82711bd23b749528e5ea5771b7c7538ddf1cae4a96263821d1431492695d8e3a96e32dc4430840304f6018454c85a903f60c0c71d8e491ba6131c9ad4b71803e01dc372856716e2029466a85591b573b6c1388ea299ab1b7c36e86e11752336466a823306e23a625b8c861080609ec03086dd0e821d1443a88670ff21d6454c85a90cc207ec33482e706064ab45b84a998e8a219c3ef874310ee1d8c91a814926aa3b52430c1430dc221846d541eb83d60292473c26f23d923964898e810dbe1a9434e86dd0dc216cc2e788e511ce33745d58ce30186190466f8e99053a08c454c4daba4923a046d5801f02861b7c9b5854f0a963b7c25d855112261b7c352869d0dba100c95c85b30b9e1f6c6718cdd10ea1904952536b803e01dc23a847112263b542d983a3246a4c543ee936990ee1fa2924cdab24923b7c77486df0286153c25d8edf00ee02943a288670fbe4ae29b3c08108894ae620192b8a49336ac23a8ee9080611d42388077014a1d0c43b87630e8221d4394801f26ca49247555365867e2aae5558150a6c702943a088750e5201a40029320a6af0a7c0615315a5fe3a6293ec5570a6914e637e85389b57007c03b86df0d4a1a7436e84031b563b7c77485cf24fa3b6c74089130b6602946718cdd0e821d14320887510ce1fe43ef847f0a5a4ae293ecdab1dbe3ba403b80a508063b7c3a288670fbe1d0c43b87e90e8221d43fc8729003e1b7c36e9309262a0204222844908960e7423d927d02914c56201801f00ee1d2c0a492890b6610cc7458e2d0c7e4ab2984c6e50ace007c36f86e11e0a393c755855926114ae61f783f3073a0e8c9a592891de536ae201801f00ee1b7c352869d0dba36ac76d8e812572244c77485cf0b6602946718cdd0e821d14320887510ce1fe43ef847f0a5a0fca95cc0c100ee1b742398ed51cb248d42d485ad0cc219dc76e4e598fbe219c3a29315014936ae201828700ee396477480a50e821d0c43a88770e521d8c9b184bb257202ec00f814102861b9c37286a90d3a4d5c0958315025e019c0c1803b1b554ae603b80a50e8e2154414874310ee1d8c00f814125714d8e3a288670fbe1d0443a872926c3100c9a74e5980ee4d8472c80a504ea3a2c25e8e889cb34d8423980c10806007c03186df0dba1b843a087430e8a21d443b88670ff21d8c3ef9355029216a433086690cee) (ReplayFast.packedGroup 6 0x59c97a80cd005e100c53a86a708ee135c223844b154a0e544c68079014a1d0443a87f908f611e42ac8aab0c7e393a555c6df19c614b46594aa5a5ea3a8c7458df711a701e41798aa8872b4bd42018a7511a62a6403c80a50e821d1443a88670ff21f7c23c8aa50a5237f41ca8e9095334d1c75548d38d3a1a942e792f511d201e446948e99d5639e46ef86fd05e62db21c1c01f14ea389c13c822f070611c471180a50dfa1d043a2874710ea219c42a87f90fbe20a4552927c91a702943a0874510ea219c3fc87df181d10ae00f81430dce1b9436f86e104fe10ac70b807f2432059c01080d913ae007c8ec8e17132a11cc23a8ed51db60e8c54c442b91d210ac00f88d30dba09fc33184031dbe2e3455548d38dca1b7c371807f00fa02046b8846b11a63872555c01f0cd2050c8c4829f02c6388c8fa8e0091d3007c23a8473016a10ac0a186df0d3a1b8435388e91d3a3874777807904e20e640b38def09ae03342638cb9173e0dbc94a48e9955611d405d80b504fe050c36f86e111d20e640b3802d019a07dc2d4923511561f8413888551d46377c3ad931091d301ec201801f04fe0a1c36e8e0d04e223a445580a5089e16a43a08d710cc221d433b87291c4a4b1c741821d00d12aae00f847508e602d40a186df0dc22eb47428e9d1c3a3bbc13a807915552eb623a8bad07324d7c1d1807b080609fc36e88ab014a16a43a2866110ce19dc3ef935907dd2eb600f827f0dba382413a88ab0b5216b433089d38cee3892215c27f003e050c37386e50dbe1b844e98e1700fe48640b3802101b2275c00f91d91c2e265453a847308ea3b542158eda973301fc90c8167004203644ebcb990185274e36e827f175a198c33486670b52275c1388079003e1b7c2018edf171a02944e987410e8a21d443387f90fbe375c23d8e231dde112c03f8444975b11d423980b513ae09c403c827f014a1d144338759003e050c36f86e113a63874777839902ce37bc06693109757007c23a8473016a050c36f86e113a638747778e8515570e640b38def019a0bcc91849d7803e050c37386e50dbe1b844eb8e0d00fe48640b380d9155646245ccc0c703112aae00f8e0d0732377c36f86e100fe050c0b380d91b6600e453a847308ea3a74751842b88562a6620184c7145b019c1f78a29a46e1ca24ebcedf08e639e474e827504fe274e53a842911d301ec20186dd115602942d487410cc221d433491c4915701ec391923490c33a0448986df0d4a1a7436e85cf0b66337241ec39116f91e4e455879290474a6474847eb8dbe19bc37e8cec8467217c41e401f8466007c36f86a50d3a1b8c36e88230cfe1fac10992150b9e274c4308e7b0b6649d466e47eb9046051400f82330dc619fc4eb87eb080601dc36f86dd014a1d043a1887510ee1fe43f48a2912263a643378a2d11d211ec99e8ed49453208c0a28077014a1d0c43b87910ec61d0443a87f90e52007c11986e30cfe275c3f5840302862a6419f8a2895331b7c755866f19da11fc37e85510a963a8a4e9c66f10c1208e3f584030466007c36f86e30dba208c14286630cce1a0c3008c4f0e023132411c2330fd6481c201823300ee208c99680a50e821d0c43a88770e521d8c4e98a99067e3a04104806a9533007c03b8aaa93a701dc119932d014a1d0c43b87630e8221d4394801f25de2aaa411c2331046274c92882691d01274e41187eb080601dc052874510ce1e143a188770ec61d0443a87a10e52007c36e8e791d3208249b180690b52000c002865f02a2079433483650535208e1198e928fd7007c11987eb1046084c371867f13ae051420180770dbe02943a087430e8a21d443b88670e521fe43b187910fbe274c514833f122619bc8f38cec9453007c03b86df0dc205445d78003001e01a4147823493af1b7c36e86e125de3aec5d68bb30c822eba4e9c6e30cfe1b7c36e8e991d263aac3378ced19ca1bf43238ea3246a4ce2411c0c102861b841c28822915f3adc2638de0904711cc23a87eb015e030405d80b5080608cc00f80770dba208c99680a50e821d0c54c887510ee16a43fc87630cc24cbc334847f08f6112c4578eef1db6113c19f8d95029e05a404e48af8806154c95d8ed8904711cc23a8403046601dc74c8ea310463a4a430c6df0dba33b4672864719bd1fae119886113361b8c33f80c1003e01dc0a186df0dc20294457874510ce1e144e98389242a0b9c9538e7b0fd619bc73f821f1451274e1198861133622bc03b80a50d3a1a942e786e30cfe100c00f89d31756275c7458e811d2211c419f8b99251249b25d5c69d0d4a173c36f86e11cf64bbc75d85b31755274e119899b003e274c4eb8e8106f63a424ebc077014a1d0c43b87630e8221d4394801f028208249b180690b66000c48992fd02a1274e757837b1d75266e7749343242922be1198141080621849358eaa90c31b840608143070a11d4119801f0dbe1b844308e8b1d6e3b6c1048ea3067e274a430c403115e2182471c55708fd22be23980af018202d4201823300ee1b7499680a50e822a6443a85a90ff21984334847f08f64aec2258e811daa3abc227844d04124a1c6c389d71da52186239823300ee3a4c74c882384d602949ad87c7897a3a821bdc6df0dc20cfc37e8bb286e315644714233904608cc430801f00ee050c36f84031336))))) (q (q (q (ReplayFast.packedGroup 6 0x3247068e9d00be0bbc37286df1c62050c77280c30ace3a8c27b837085df0bbc138826f1d010bbe9ae8e98828711d4057827f045e02943a088750ff2050c17a82e705de29d470b8e1d1c02388c3c98559085239c423e44499d0a0ba476242ef814a1d0c43b87910ec61d0443a87f908ea02bc13f82a7054219a433b823d05de0cfc71d8edb1dba10ae20092ac85eb02943a288670f0a02bc13f82f51c1206ac0f685ad13a60a9a17ac0a50e8a219c3c2874310ee1e443b18475015e09fc15382a10cee08f4177833f1d023b740d585ad03d90bbe11a800f0356054474284f71d15050e3a3885510523a747068ea31c6213dc2ac87c70a65007e177882309ea02040a186df0dba1b8400f8167005e11240608748803f13d417a82ef003e3824707820904d210ac38d85b3266913d617784f51047050c92044f585de050c37084f504ca0e1227ac4f500f201ec74e44f594ea0bd417784f50e920a141c1871b014a1d0443a87291046184448c8e848e931b840a1838505dd13d617a801f1c1e3824104801f1c3a01ec17781430dc202943a28b8d1c1a219c1428785250a0e2217ac86305df007c0a186df0dba1b8417782f51c2e3abc03f8167005e13d476a8449088e11cc2258e99028a244c03c8995014913d600f82f523b2385c36f86e100fe050c0b380cd004200b41778a7500f613d47408e99088a184448982830e911fae23a92068e9302943a288670eb2491a27ac2ef05ea3abc00f8e170dbe1b8403f814302ce03646dd91eb0e5221d43a08269072b01ec05242f585de0bd41ca8445131a1b7436f808102861a7437086a70fd613d490c8167005e0364224844708e2112c26b87491146265405280791bbe270c75149958e8221d43fc840311d319bc23d48a39d5623a46e5474982d229d475b8de1115e36d47498ebb0dfa228c01c8079080608c49738a970132360a27ac01f02861b7c6e7822f014a1d043a2874910ea219c41587f90fbe215c27a934b073a0e9470d83fd07de12ec263854f1c451fae00f8399045e02943a087450e9221d4433882b0e521fe43ef885709ea4d2c1d28b2689eb007c7138e0f0dc611c433f8e2309ea1faa4c6c473240d0e5617782f524a210ac36e86df0102050c370898d02ce00bc1ca8448931b4944215801f1c4e383c704928304124cd2215c01f028611cc9a5802f074a294c70d8e0f1c1208bc01e83fd1bd90bd617a82ef14ea0e0c5c686df0dc201fc0a1816701b24bd42158e9d1b7e23a603c8039256510ae97a807b014a1d0443a87710e5229d436f86e100fe050c0b380d9243205a421586111c9e234e1c8819a8e33234c6fe43839d663a4c3088eba85eb0bd4177920705ea0e0c1cc82ef24a21c647598e85254637ba38cc3a300f6494436f86e100fe050c0b380cd073202943a087430e8a21d443b88670e521c643ac8785104623a46ed9293022123a636f86e100fe050c0b380d9019a0e640d58015007236d46d0820905e647b2411c6df0dc201fc0a1816701b23a4c6d991eb1cf11e26269854e87070bd4177801f1c3a481c177801f0706383a244d36b0fb50e0e00f8e09041238340d5807b04d629d436f86dd0dc2029499087410e8a16a443a88670cbe1e843fc87850cd20a5c14d81e504620db4201847b08522eca17ac2ef0dc2030405a86df02860bd40b3802d088a036405d838303ee16a44c64445a65a2abc749442b9b6600e49a0438385de494437080c1016a1b7c0a182f502ce0e64066882300f21aa434e831d17561e4a17ac01f08ea030436e8e0f1c3a388c135807b1156100c05285a90e82198443a86690ff211fc2a98e2085df007c21582ef1c2e244c4ca82f500f209cc95942f59d320bbe21581430dca1b7c37186dd07060bbc13d8b99171a02042228449176a4622177c42b1dd20e0c00f81430dbe1b74474854f097628fc04084450892112c017839d074a294c70d8e271c124a0c01e83fd07ea1f6c3ee87e310ea21dc41587d10e321e241df83bd003e29d42b8822f1c1a06ac92b92a7002a084410182f505de12249404a3f87061b7c0a188e90a9e10ac34e86a7171a0e6426948e98d3a10ac35285cf1dd20e0c00f81430dbe1b744748081089200bc1ce83a514a6386c7138e2325060ff437e83f111ee1c8a474c42b1dd20e0c53a81430dbe1aa434e86e1173e01fc1cc8167063a03344748aa500f202943a288670fbe1d6495c8aab098e28fa5cfc01f1c4e382470e85b311552e6637386e50dbe1b845cc4b8d803e4c32474c69d0d4a173c7518a9911d12aae6fe8aab1d21208e74e8e791bbe01ec17980a524be4a7a1c1c0c1017602d421581430dbe1b841c18167005a036497a839503ee16a44118471131b100c4558e9d1b7e01e401c91e4904710ac1c18399072a02ec36f86e1016a050c0b3802d018207dc95b82e70b524bd42018823131a01e405287410e8a21d443387290fbe486a411c4770dc202d436f81430706059c97a80cd0732208c03c80a50e821d1443a88670ff21f7c3ac8c0f021e37da411c6e1016a1b7c0a1838302ce0e640668eb91d450e5637080b50dbe050c0b380cd07320e54238882291a718446ef4823a5ea29d44698a9900f202943a288670eb2208c2d98dfd15570bcc08748d391563a1474e88d31bdd0e561cc86a90d3a0c7435285cf0dc21b7405a86df0286) (ReplayFast.packedGroup 6 0x1b8c2d787870f1219fc2e78943067e02943a188770f2208d40d588e4846b0314023807d0dca1b8c3708235047608f4308809f1c9e11941c8918d170e19cc78349439d5638c41c8892b8cde287a3c4c143029e1b9c2d786e50dc61b8412f81850f1225fc0a1814f0dce16bc37281850f1206ac9288077245e0cfc03b879106ce08d41208d9c8f1349447188d81072205b44958705129d1e1e00f86dd0dc235946a28d390c220cfc4a945af9d260d9c75d414f8286053c2d78e851d3a06ac759801f1aaa1b7405f80bd0cc6199c05580b71c820e4449a8787132e082c77845af8dba053c05f80bd0cc6199c05580b702861aa434e86e312b2064c18e87890b5e0cfc4a1801f0dc235046a38d391a660e441798b10932f011c17a45af832649442d747898d521a740a780b7015602fc36e80bd0cce198c4ac81930f1125fe7168a651af925660a186e3107a232c4a1c0470d060bd63008070829f050c0a78e9d067e3acc37286df1c820e4417a89378dbe1b845be8b8b0dca3bbc295856516fd24d674e8eb30dce1b8c37091fc9267096c04f492b80ee3a4c6c08e3102da0e44911819e924f04c418e48cb8dce1b9437186e104be0614465833f124e24ac27b8e4914ca3652495c6df0dc22df45358391048235d2493c6df0dc238cc6c18eb702da13dc49b48cb8dbe3a4c6c08e311d4605b41c884f7128520f600f86df0dc235146a38d390a920cfc41e482386562e220a7c14f1cf20cfc0a18e7b0dca1b7c3708e2d07222df427b82f51d15053e0a188cb24a21b9436f882305ea031403b8919067e06ac052874310ee1d8c3c88235047a49bc4938169029e052c06981e0924f031493c49198dca159c36f8e931c623a8c1c884f70ab2302a411c6e702861b9436f86e308d6061417a88228f130c743c448238dce1b8c12f86e50dbe1b842b38919067e208c27b8937172a2ea45be8a6b010a06646ba49198dca159c7498d811c623a8c22783910ab22f82465c01f1a8a0cfc37286df0f020bd623a88628287050c17a8b312619225e76a86e70dca1b8c36e8d8708d60614227816d12b10dee00f8d650a9235741bd8d448f8f13dc3e348618dfa156466c45af8dca1b7c73c8ddf258216ba3c4c6e70dca1b8c370846b030a218419f8371112e0bcc71687891af9225e3708dd30f1235b2430ce311cf236046ef844f02da0bcc49548238dc23654724878982da113c49a47818dca159c00f86df0dc215246ae8d390e9315645d443718dbe1b743708b23163610a458a42f5828602fc76f82f51daa244c46583711bd21aa434e831d1d0202fc76f89130b66007c6a686a50b9e1b9c37286dd0dc221845dc8b69028e0bb44bf8ebf09eb04cc0c14371817e3b7c489810d24fe13dc465886085eb1a740a180bf1dbe1a942e786a90dc20bd47428ef325120dc418e8def05e62c845b68369166d0dc637281931c82159c77785590dfa33fa17ac143017e3b7c774869d0d4a173c35482f5063a0dc427a874906ce39e23a4c2f31dfe246227ac6dd0dc213d419f924286e31a7435285cf00ee007c37286df0dc61b743708d651d2237f497e82f301a62c8c58d8b21252a10a42d683ed162a3c1c589841708c90bd60a180bf1dbe064c41183711d45050e3c082f5261a1a740a186a70e923b54489861110c213dc76d84d325991d2634e82f50d4a173c3c0930d0d52050c18e86e1067e1d247428def1de64a241798b208e931e0417a930d0d521a740a1831d0e92225c36f869d0d4e1e22451c92706da24ca44bc33f112e1b7c370899711462c6a4cbc69d0d4a173c36e86e112323a444cac6111671246636e86e105e637f438c899691cb0d9c74848a3815e02ec34e86a50b9e1b9437186dd0dc22c8c590861108523a4458a85ad08d6119478380472315225e00f86dd0dc23504699932b1ac91d2619f86a90d3a0c743c984f70e923c123c0c2f50d521a740a1831d1d3239e46ef82f309eb3aac352869d0b9e2a6437c8b6c85eb1aa434e8143063a0bd470b8e091b9e0bcc34e86a71dca135c71184c70df62d6a17ac14305ea1aa434e831d045e1b7c3538ee509ae13d476a8e811db637a41d184c709ee2d5450c81e31cb20fd227ac6a70d3a3b9426b86e1067e1e4c0f084f51d0a3bbc17984c7163113d6353869d09ae1b840f084f71d160bcc58c84c11ded0bd6354869d063a3a6474e8e791bbe0bcc6ef86df0d3a1a9c77284d71d46131c27b8b5482870bd40a1930d0f0213d23e3c6e50f8d13d634e86a50b9e13d406486e70dca1b7437088971daa3a0448988e50b6618445dc8147243e25fa44bc69d0d4a173c36f86e1067e228c7428ef3112e16cc37e8eef0a9e2e0c1b681231641228e37286df1046218e2b5854a90470cfc36e86e1104618445e286fd1cc5208e3728f0509ee1f1e2b387c68f030bd40a187811daa3bcc19f86f9112d1e0634e81430d4a08bc17a84f50b9e0bbc36e86e110463a0448985b30c2221845dc81470f0225fa411c33f06ce02bc7488e4f035602943a188770ec61e4411a823d23ba052c06892448f8f1b7c370833f06f62ea42ac8e4e8e93184473144f5803e1a9434e86dd0dc235046a68d551aca0cfc3088d2282873b7c177814286e33aac352869d0b9e2a6494842f585ea08bc74e82ef014a1d1443387df07462a641f883ff1d410bd613f801f1a8a)) (q (ReplayFast.packedGroup 6 0x1b9434a86df0dc61b84353813309660a9c1508793258619a42358189066e05940e6802f07d21be47428def1b7e3bb46c68ee105e6128c2298b488df310a42d7c0a50e8221d48e244f587323a7473c8ddf00f60bcc052874510ce1d643c2810f0dba03340078a5303da02fc98b43f594ea0e6400f8d411aaa34cc13a82f3028635943088d44828701ec00f80a50e8a219c3c2814303da06ac6a2414384fe007c36e85a90cc219dc2d68d60811b02340a18e1d261a0e8c27a822f1c2e380470682711c1e02943a288670fbe1d0443a877107220a0c03085af035a07dc2d481a107e20fd426f8e208b5f383c1418e0d045e1b9c3718e0504b608fc4c78999042e16f471244f582863874046930d07460a0c70b8e0d04e208bc11c8e250802380436e80a50e821d1443a88670ff21f7c1f885a90cc2199c3348475255a388a215c03107d108e613d86dd0b7a4c0a0a1c2391daa023474c81430856244c3088e3b1d5e007c6a686e70dca1b7c37186dd0dc219fc3378c2f178233941cb81471d7e13d44c1442b9c761b9436f920708ea159c76d84f70ab233643838c0a8473050c0468061003e1b8c36e86e1047235547598e411d3a24d41c8833f008e03145c58b85126e1fac77986410c8e2e1c5c182f50cf90d9e0d681d6847302340a1823906ce16bc21586e50dbe1a74353856b0a8a134c098812d024624ac4a18e4f1da2372c0b5921c8b5f1b8c33f8e931d5638c41c8866f0df230da215c9190f8e0cfc75b8e49072223921bdc12109a50d9e046828302861b9c11c8445045e018437286e30dba481c05a80af08ea232c48c8047014a1d0c3a2887710ce1d8c3c887df19d20d9c330868300e207dc20b81ad08ca24ca1b3c0610b520dea11cc01f1a8e20f43f587868287050c76a808d1d3210ac4898611003e35340648e3b00c21b9437186dd0a72225c33d804700e2105c76c856b08ca3b4c2ae844d18ed050e0a1801f1aaa0324046842b1d3a051413d822f0dc614e433d80a50472032413d874310ee1e4498d92de84733a7400f8d5500c206940d481f71cce012c17a4143811a08bc0a1842b06ce051437185af0a7219ec052833f019209ec030874310ee1e44150823d04724b7c0d281a903ee0bd402586111ce916be0a280c90dbe0e8c05287410e8a21d443387f90fbe14e4334930f00c20fdc1fc8071009a3a6a29cc0c904f60a9a1b3c01f1aca0d9c6a2442b8286023413d86dd08ea198c33386690cee16a42158ed51c763b741d1840107e21f6c43a87f9260e11fa215c08d04f61b740a184750cce16a433186770cd208bc36f842b1d3a3bc41388401014a1d043a2887510ce1fe43ef847f14de0fca215c08d04f61b740a184750cce16a433186770cd218f4117814f01920a84215833c88671f941f8442b867e09c411e8669014a1d043a1887510ee1fe43b1879104724b7c0078151085210ac23d8401264510ae19f82710cd210ac05287410e8621d443b87f90ec61e4411c92df001e05440a58429033211f2215c2710192018405287430e8a1d1c43b886710aa1d8c3c887df0f9233a452582e7256e006c1bdc07107ee0fc219ece311d4e10041d183f10fb621d43fc847f0aba3a820a7c01f1a8a358413883a3080249920a1c22f02863b5476d84f71db638ec66a8559014a1d1c42a8829086614ca0a1c1431d3a0cfc7778e410dca1b7c34e86e10d4e159c5c78559175214bc2668ba08287023413d822f02860dec06482a700c21b8c0a7867b009606b417a81f6829f1b942b392f5029e0cf47828ea3067e18440d4839b9d5a08ea19ec6e50ace1b7c27b87c71d5621847184143811a09ec117814301920e6c15082a7047a19a433b833d014a1d1443387df0e8621dc3c887630e8221d43fc86e1085639247518f031d960cfc6748401071a2e241f885e1139d10ae27b85391c6210ac753433d84f603241538669054208f41cd86e50ace02943a0874310ea21dc3fc87630f220cf229cc33f25be003c0a8433d867a3a8c781833f25be100411c800f08f610a40a8433d8d3a1a9c27b87930606135c29c833f06790e6e13892491d4613dc66a414f8dbe1b8472b8e6d1c560cfc27b87488287007c6a2833f0f0102360468e1d0286385c9288e0f1c020e440a7839b1c4e383c352869d0dc619fc2d7439b9c2e382403d80a50e8a219c3ef8953014a1d1c42a87c90e8221d43d08391264e0a64706820b1c4a007c69a805d14ea1b84118824106ea2e1c6b881e3018a265c5c1414f8286023470b92511c1e380470e807b014a1d0443a87710722388c97c8e00811b053c0a18ed500ee02347578e8112261b8c33f866f04d202943a188770f221b7474c81ab0c2208dc9698a46811b02341cd486380ba012c038408d88ea3abc71d8e8104d2007c6a6805d00ee1b8c36e80a50e8221d439a8863017a02ac33386630d06265c17a8d87006a012c0b6844f25360232431c6e50dbe218a4a9c4750dbe1b7433486630cbe02f42d4854f097647a21cdce3b1d5e3b6c27b86e50dbe159c2ac839b18150dc61b883691699250e36e86e1067e2652495c6dd0dc20e0c9778b3891cb1b7c36e86e116fa2e1427b82358c223c120a7c143029e08d47598e4107223bcc37186dd0dc23a7419f8b851716190433f8b868f1304c426945af8b9e24aa11ac143029e494403b86a50d3a) (q (ReplayFast.packedGroup 6 0x12ec25f92cd1ddd02960a28163088a02340528133046a059c05e818f0706369c7228e49019e12fc3a043838d3a0e6435384d10dca15941ca839100f601fc36f86e107061bec0b243958dc23ad475b84bf0aaa30045d0836919850e0e030802d019a07d41738395021d059e0468145088a08d403f86df0dc2059c06683830df21d061ca81108df3391425d84bf259a39221c1c08d243205a40a28445014a08d403d8383072248921c1c08d0dce1b9490c8189018a1b7c370807f02ce0334016807b028a11141cc86f9070629d21cac75b10aa1d1c1ca46f980c20a0c06181f508ea0b9c4579294846b01ec0a28445046a0232052c07b0732007c6a38d331a720e4437c8d2f019e1d0c0c78d5d014a1d043a2887510ce1dc43ac81a1021e044417385290f251d0e03d92190df705a491246f9803e35146a386e70dc6264c06c8d2b04be294c120818f14fe1bec6ae4163828a02340a0801f02c647646a68ed51d023abc099807b04d236ec0678ed90df2486438cc18f1db612fc9a946f99db238ec740826909eb05a419ec07b014a1574915874082c702341cc8145003e058c6aa8e851d6639046f7813305e60e446df814f0eaa3bb443a877105df15740d04163811a0514928807b046a058c055833d0149058e046814507321aa434e831d0f2629d40b181330e320174214807107ee494403d8235072a1d043a2887510ce1fe43ac833d031e13d40b482ef019e370c92d8dc489eb01fc36f86e102ca4aac06682f302223a2425f8e8a867b01fc36f86e12432059c0b480cd05df1d043a2887510ce1dc43ac810f05e639ec4698e2c846b0e646e98de1072202943a088750ee206840cd8df30aaa05a46fb818f2431058e03d9251073201fc00f86df0dc235046a38d331a720bcc1c880a50e821d1443a88670ee21d640a78d2f01b24a5c0b2414f819e043a0a2c2ef00c202341cc86e70d521a7437181451daa053c0a091d9003e353438c8061019204cc6dd80cf1db201c41fb8e3b1d3209ec2ae816314ea4adc308802d1226294c05f818f1db6131c9a6416385ce043c15387550cd24ad20a2c2ef00c202341cc86e70d521a743718145029f0c5c0b192af0f8d051604682ef00c20cf495b802d14a6063c34e83990d4e29d40a7801b0156134409980bf0dc209ec0fd85a900624abc3728567028a39046f78eed1dde155425f8b5717420dbc661414580c201c41fb827b09ea051411a82a689eb01ec37286a70d2a12cc030807107ee09ec03f86a50dc61b7411c86630832168433483e90896498423d414f85de023400f8d551a8a053c3088d64867b02341cc82e709ea04cc19e8e9d1bde36fc13880cf021e1d6c42a87471d3a01e4052433d80f60bbc13d84f50192023438c8061054e19a40b1823d00e20fdc1cc86e50dbe1a7437186a70ad60cf40a2867b05ea07dc26981a50a8a476c415879710ae08d411b8eab1d461bf432842358dc619ec2e88669046a1be4718861126451be603d8e12846b08d4751433d89ea023438c82ef00c20324372856b026601c41fb82e70472106437c86df0d3a02341cc86a709ea0bbc06484d30a8a08e413d82a70cd209c49248ddf1d4e3a84751833d0aaa12fc50d85e119811be637283990d4e08e403d827b0d2a12cc0b186a50dc61b743a492c30b421e0405f86670b521be43a1809907d20e74932474380f61d0a3c0c07f0dbe1b8490c816701321d8e01783e88e930e6437386e50312486405f86f90e872a9c95546f98dbe1b942b5869d0d4e134c2a28dd31be637dc2aa84bd268913d6177808d003e35540a78d65003e3514308827100f609ec052874310ee1e443f48163047a08dc00981a9085e34f422792c31a55053e03d827b00c201fc36f86dd0dc208e40a785a90cce07dc05f802d02cd0dc63c2879285df02341b88ed5003e353438c805d019201c41fb807b1c760bbc052874110ea1dc43fc8ed90aba11fc224c71103410fd63a4879286e302341cc86a90d3a0c741fa84f51dd21be41b886a50d5206dc3b186e30cf611223b1c05d01921c64038839900fe1a94353841702720ebc06c80328e33012438c444981920e6437386e30f8e0aa21b8c3f50192017453a83990dca1b8c02587630cf60bd48c6846506e239047798ec508924a241c68b368ec701fc36f86e1054e1f7c05e8a768e3301fc37386e50dbe1b8495843718f261c64214876306e11be61fa81330dce1a5435486f907ea1b942b5813301920e6403f86e70dbe1a7437186a700961f7c33d918d09a611942a284770f020a8404f80bd0fb51e0614e824f0f022e623efc6e70dca0a9c15480bd049e1f6e0c492188f93180c33d4781831e29d41cc807f0dce1b9436f86e10312059406687811d0a39047798def1b7e3bbc6c682f30dfa05c4498478180f61c64052874510ce1d64087876385e639e43088e908e9310a43b1878106e113d613f808d07321aa434e831d07ea032437386e309ea1d2415087c784c21e1e4c981388f0b10a41b8478185d60bcc73f437186e22caa3a4c3f50dce1a5435481330df30b8c19b44f5811a0e64354869d063a0fd4064827f05de13d403c8a750096463c1fb8749054e19a433b86f91d0a39047628ef108920e3410789be8df31be43c947639bb6374c6f2838d05d22caa3a4c3f50096463c1fb827f019229d41cc807f0dce) (ReplayFast.packedGroup 6 0x2d2607282b502bd2ce60648b31809a4632595c59b07d214542594b27892a144c29d850a88c709bc0d584629647010c229808a928718ac4a143998b0a0e6258dc6f10cf52c6629186f4962b01e4138923296230d7416e439b80f209c419f839a955f1474232423585e6482411a4aab87520f8a552c819103a13e254cc48709f12a5e1c684f494ef069c72991f903c929d615982dc94df017c0c880c294d709f41504a65806e10342298a5f80ce4b8c0444a5d8c5a1892525c22d245126460c8827d132128661c2838706b22862523c27f054128fe19f814a943f0e1c50cc2bb236127661af89d38c6a09824e1c27d258526660ca894a932f15f43124995891a470a4c9c55d08f1263e1cf83ee9307195c061497f80b20f8a4b8c7370ee525661d483e692a7079c00983f090ef11d443b494b850a466a4a1c5770c4924de04380ef0ea21ce249ac6290c4924ce209855d00d624ae947819c9233114c04448e5a006105c7ff48cb8aba0672457c2d103b1225e05680ab070d220e2aa84bf033a4b3c088487da3be48a243cc4a301e121de142866490eb112c23d46518fd61942436c2e72529219e29086f490cb0e7c1f8425d8c5e096a12cc25d0de20962430c1d30362189242ec285070d216e173833906fd2166317825e88c7021c39e823687530ea41d386b084af014412b8463013d16c612b85b090af019418dd1ff25c10c4e18986a30635215692c83f089ab040426a485180f24b7a427c26b264d212603a92e6908f01744cb42f580ba0bd2422c07524e11e0e13787828a93007c2a4484180aa484241fc6df2341052e03b814a811701d4045423780f208da0a6c0770299054603b8150810f01d4043442f80f610ba216c07b0859022603a8088847701e411d481990da206241ec86d107d1eee43687ba8fdf21e43f7482f90ce2112409c86710251d4643387508e2b21d438a47e790ea21423e7c8750fcd1ed63e787b48f3f1f3c3cf478d8f9e1e323b7c7cf0edd2036417880c8feb20bc3fa476d905e1db241dc85b109d20d642d88408fe7216c3f9482d90b620d2390c87d0e4120ae43e8848905321f441d47cd8f9a216240bc7cd105920563e6881690071f3440147d98f9a1f623f5c82b10ad1fa641588468eff20ac3bf47df90aa20a23edc85510291dde42a87768fa721dc3e9477d90ee1df2348c8650d211c8642e8690802b1c8400a47158e2a00523e5c061256d1f1e1aa91c08f3b01648c6444181021102051c07d0145027e03e809e8b431acc2d042e18d6e0b82171c6b705c507d603081f48887020422144478102111a310c6dd0c4107f603081fc83f301840fc41f780c207da0fdc06103f50d36370834c89671ad4259450d8dbe1432312c6dd0c49143e36f850e8a171b7c285412b80be04aa04ec07d0139026e03e809a814301f4050459f8d66167a2d3c6b30b4d168e35985a28b4b1acc2d244b98d6a12e225ac6b5096912c635a84b0896f1ad425b46238dba188a313c6dd0c4d187e36e861e80e3017403842df8d6e0b7a172c6b705c90b7635b82dc86a71b841a9434b8dc20d2a3cbc07f1931058603f816082bf01fc0af416580fe0592288c6df0a21029621280a48f271adc8d447918096463a3c3c01f1ac91e1600f8d5c8f03007c6ac4761803e35523adc01f1aa11d6600f8d4a8eab007c6a34749803e35123a3c01f1a811d1600f8d3c8e87007c69c4741803e34ca38cc01f1a551bee00f8d348df3007c6a64695803e35822d8c2550de913d6976806487eb157420985b08733160c019439590b61e721bbc70306ed0606314868282ff0604379817e870718ec12d437186e205b40b58f5886e33e240b78fe685db4b3c0cd423585e64b820b3c54b0a9a1254287414390561f2a052c08d25b6023437083810dc2023413e869d0d52029418c81910709029617381430dc2023413e8385015602dc05891f30dce1b9435486a50dc61a9c0528167008e4b0c0388133036e060c0748033013a0f0c23241678dc2023413e838501560a8437386e50dc61b740c2826102664af4441870d129502961738143011a1b8413e8385032a007c36f86dd0a9202920a2c8750ec1050e370808d04fa0e140a18195017e05143088edf2429051637386e50dbe38347188ea309ee04cc2b28ea103064cec2aa89708287007c6a08d4504de18440a18d64814b2764606408d803e1b9c34a86a90d3a1b8c370808d07320514052831714ea059c6aa8ed51d663b146f7932500ba0e2c58882ed1d3a08c411a825f04b6264c02380c5035a0b7c0fc8071137e076411085ff1de10bb6354869d011a0e640528317028a059c6f78eb31daa3b141c582ed1d0908d63708a5f14ba0da45314167811a05140528167088a08d20b3c07f0dbe1b8471d8ebf1d5e059c74c816502d24872176c2ed040e26fa11ac08d028a02941ca86a90d3a0e6418b8a7507ea0dc40b38a53017a063c11a82eb070638da0b3c39902cd0e5604680a507321e1c37286e308d5059e06c813882c7007c1208d44814b05140468141003e111405291d91a9a3b54099807b1b76033c76c8719011a38ec0a28ed5088a13d490c40a5828a02341cc801f0dca1a7435380a51aaa3acc7208def02660e447768163031e3bbc2b284d1097e155460041639dda0e646f78dbf019e390490c816903361dd443387590222)))) (q (q (ReplayFast.packedGroup 6 0x11023b4c38d2449141e283889a8e7b47440fa414b867e09043b4814b0006003c39e47698ed21d9c982873b10a200140434eb98716088414d4eb789ee054239ec2670e793ad606981169d670eb43584eaf8152029c1d2805700653aae13781ec9d4f03140384b8f86be06145c780d911351876239861d075a110a40fc83b103d21ce41587ac8b131eb43da872110e6162436d4ea380c207dc01480c29d43123474ec6cf0d613a6e1db88b58ae21632343c6870d1222d274cc3351b4139b62ba8e6c9d2f1fd441b4d4d8b42167c02c8d4c9d2715dc3104e91857203e41714e8b878e0f5c019476380321d8a744c1bd051a092a742c0530145265e04089969d07434486f861121cd3a062b8858f1a97352c41c4e7980fa18e40e682609ceb43fc7d98241222939b62ff859e9ccf06f42ca4e63889e11347b44e5f805207d2348c6911cb320342524e578a4a11aa729c6550cf9393e7f08fd302da3d4a724c58f1c8b20b43d84e37855a0b2a5ccc6cb09a523be28d8cec91d706f446ac5710b1d0eee1dd88d502da05bc7ef48d5877601f47a7816b1f0122f635682e291771c2c38088ee917310a427c48a9810201fc28a88a8916f3f0c7a2816d1f8922d625388ad85961ed440748a9891e143a452d00d02e23d8a17cc2f9113916de2db86b0913b231c38388fe90ff2e641304861837a361a1ddc07d00fe3dcc83181711fa10be617c88ad1cbe22a41b488a485f30be4729437f9c8a420217cc3bb1c6e02c4059837f10fe0eec45680270256020403e82f911762c9c28a8861025e22d47228329113922d603f908721020ca445a486180fa01fc3ddc8eb1c9d0be635f82b1021a020403e807f028e3ddc84283450f821eec40482f90652218445e851b0a3a396445c88b701d6121c22884a8917b01f403f8f77117a419c0b88fd5020a395c45c487f8162009c09588d510fe22ea475ce491fc605bc7c248bb8e1a22ea3dfc7bf0f7121fe05888eb077622b4059807d00fe0dfc72c887f114a051c45483691c9d396672c8e5f86ca0dbc4664e599c6e051c03e807f1c9f393c8334e5780fa01fc24384e7094e41b40b88f7c91d702c40598389025e0eec4758e538e1a2292475c8eb1c6f1c3444048eb9c6e227246ac08100fe12542874845806e019c97188448777229c1dd48b59172139c45e48a78e1a227638088cc90c32184452832f113921861948325113d0eee05888a7115a02cc1dd86f106be0d741bf8860914f01f403f812f02fd2186040807d002e229c463889911420d9419090f71f5608c412188f910c2431a1ddc8ad004e02c409591c702d201f403f817f030a03ac07e812f025a149428c88d511d6229c46e88a107760c8c44a43bb890e020403e91910f66203425483b307720eec478894311f210a47d78f3721f208c442448ad916a22b2727cfd502e23dda724c16b02da3d5271dc16f1f1522d638388b49c6f01f41948e3b1c6e39167d5816d214138ee03f90811c6f0d941b688b49c673fdc841816f1f6138c613d8e269c5b014c04f4e2b80f2099c8ed4e27835a07da712c3a7091a0fa42ff83e29c4716cc1f94e2181a64d4a70ec44d08a63ed270dce1b0aa615748574e1ba2ca15648564e179f6600fc7fc4e0f8e1a30b2700c7091c0138363408e099c0a382438187071869382669387111871381638487011c031c3461b4dfd8ae2164a6f6c07f236137a6227844d1ead18b6313862d088137962018bab07e5378601b844f0111377e20183f28e7b0904043873d25b11e8e02087a290f3011443c4ddb86920e026ebc0cf01a63d1a6e5c27d070d371602c80329b8715fc6dfc6cd0d6136ee2d286370c72028a6dac267035208fc11b4db38b560fc23d1c44f048a022c3d182969b5719bc14d4da78316037c0954aa7954e04526d0c2b306ba0b7a154c0c7013d0a8e15480ad05452bfe2928099031126de4db8aff137217a45804aff8be617944d849b7961626dc2f68afe9b3b027412f4d9584fa0e226c6c51b0ad5361e2b7858e9b07147c2b24d8181fa0b7a6bec51b0de935c628d84b09acb12542864d6181b2057a6aec48f2385356624784b09aab18a437a43eb8c621a0a1f0c3e1003a0faa6a8c05308b635361d283e29a971ed41644d478d5a16926a2c81f0fe611526a0c515091e12ca69ec2b5236134e640388330b1a1a2c2524d35839a0b8a699c6030b3d34be36783169a57123425a4d238d5616842cf8059074e0f8a676c48d096533a615982e099cb0f642d24ce38d9e048c18b4cdf8aee187a66ec6cf0246134266cc57b0065335640e8809094d1f4e3e987fa998715ec2bc8032996b123c2854cb3853a4d5a658c3570de9326608382e298ef03fc259417381da05ca47bc5710c352306460870711ed313e24384fc80171f8c93191fb1536002c0f34c0f80f6477a606c01903a5302e28b850e846708cc2da4971833625c40434bc580a602725dcd36726920e948c94bb585b201540ec4bb38e6e1f725d7c3a3080e2eb61f88bab945201a255bc4c7156e46b408b4ba9807e2e840a7822d0e692e860b88086973f09ac1c8837497331adc35981d8972b15f430f4b7b84d60e445bd4b8f8a3e06225c6c03d07fa0fc45148066970b011c04e4b7d8316037c0af4b6980b2075c0ea8031020e0fa25abc66b0b56193a5aac2eb021d2d3604389710339) (q (ReplayFast.packedGroup 6 0x3f82969c5a50b42180c1f152b380a20272921d22b254a2884921928124fa4acc35992d301da4b6695e92498e1a4922969d2d925764b6c3838c2307724b4c0df89f2a5b7345c1dc92d3037e294296cc70d0e022fac61283b9259e4b4e7be868f906e20e43da880d0d1e0b32967c1bf13e91a3e34784a8a59b1af460452c79efa3a5c22a455b8e261c144a78beb01da0ee42ad52c1864627ca60bc70b182d156e2ad84aaa57b262c383894ca5772fa43838c86a5730cbc19889eea56f0cc44f052b58aea17f42d049a78666269a959c51319614ac61dc91b8a55f1b2c2e252ab8dc20aec6e1514f87f2453a953c419009a1082921c51902ae490a952c5172529287e0b08a1ea54713744b5437d85760df41a5529f850a19fa658c6e119614a6e2fb85df146d4a6629784f8a52f02fc1c352958ac64a02949d2930e0e1c04608529398261c3467743478f860d1a948d289250148ae945870724554a2e5fe870d195d4a2628e856294434a2c3838a20a5034a04942c70b0e1a1c0460e5281a5021c1c941c7131a0d4a0661c8705183549f693e927f8e1a3f4293ecb0f0e0e2b6241dc83b11ed49e600e81d8a4eb125c01952738246133a938c4a924df203441b526d875a0e942cf526b893200ca930c3d11cd9497e0c580df02c1496e43587af100e0b2c34784a6a4b30cb419089cc98bf19043238c5e99f719043238cfa987b13842758c3ca4af00cc161925189321ac27a1c4011e85313e2438c4f237e1292924c701129d491e196832f1491491634986f4a46711cc33f4c15982a1c1c3898cf8982b30943828c14a4471c1c3868bca97e32fc4383871319392fc65f8870517f92e8e1b48ba28c372064426861a8e1f1c3c388871324651c3e38787050e063062387cc370e1e307257ed22315fa1c1c5674c65876e46ea62ecc5d18c9490e28686990dbe32c2920c3dd039e1692558cab10e061c046904ab19562349260bc70d182d48ce6828707183148c627284e712a93e167c284aaa45f1c4c5fe922b8e022fea914c7011849488e389870515b5312627284e709b23122723d2230aa61574723522589ce136457952239c86156477a521f89ca139c57051f395b23f463808ada971f147c5c7414b84d6052a595c059165521fe374887e9d7309ac75c423584ea08d24a5c07d12953b7e1068ede9d431ad47504ba1807e2e8279bc6330d05214613888509e1709cc9534849806e21226c0c1b323e5294e0c78fe290db0d746c0485d807e3f42292c5251e15211e3178e92872706441c9483f832a21722a4c0c5108d007e00f883e81771b7c3708165005e1b7490580bf2692063404640258dc21b7405c8021016e294c117805f00ba1d0437d80d3004a1b7c05d93491e6e01843a382690a921e142a784bb011a21b41c45205856a481266fc62b19bd141e0c78506a15f16e48574e7986b639e274cc0fd1d313a9e0238ea6a43316cc0f352158de21bbc909c1570a1a1abc8d852118dde158a27ac71309e948260d681f4a40b0d541a548618bb221828ffc27b03f547f6419878aa3f300b400c81d8a3eb4d44000800d145947ce17e81f8a3db06b40fc4bad975a07a28f5c6ad0b9547a62bb862b0b4118b63168620a3cf1abc18c51e580964ba20f3cbad03cd07960d3820103c9477623a81950a953aae0d58eaaa3b301540854f7d877237f271dcf7d1c7641b28e2c51b0965466e36286bd0d86347a2f3c5e72335470e62e8c630c7e31a262ec6430c8231728e0c6cd0aea17128d4c0c9054d3d0e20183ff1e8546868cd8c5b0be627ea8cdc5f50be228ea283c0e70a0d252e02e80c512954646209855d08fd0bb6069816d05d92e160628b84a31b123c286518b831e358287cc6b107522d562c08032885b0e84226842c83d709d417481ea9497292c97042ed871a0bb45aa50c3854218d41534f638a3e0d7c7b146618102017c188830b23a21ac41d680328cbf197c0608660a15f1a7c34b86a50d564744842c27b03ed419e13586732309418e029809aa01b01dc801c4bd0e463b52769c5b31da53ffe29084b69fcf121c2524fe38a1205827f0c1d30b493f7e96c93051c553f5624f86b09efb05c40b58f7c8e4b1c9436d4fd38e6e021a7e8c17101113f0e2918cec9f6b1aac25b4f1f87f23c7a46fc0610d96172a2a4c527017602dc02f805d004a0084353869d0dbe1d049a58a5309ae131c2a488de8e3f1c7c23e434384620d0a7c4c35902c13e1640787b5059d1c9639284a49f030b3c72285949eef09bc92b4a77840629da7b1c6350de93cde02e87550176018402e80252696029605287609e371f8493191ab153600240884f158aea1682789c6ab0d3e134a786c60d0c1615d42d245cd80ee49ca2e4c5cd0d3e1722785c63b013211ba783c35907093c161d1842c9e0706fc54f4eff9dfe3c54784816d1e253bfe77f8f0d02de3c6a77fc17102d63c2a5d6c013000a2eb277bc6310b3d3bce2b7858c9de32ecc0444eef8c721bd25c6c39f17193ba60ff82031e61352e6a58d869dcb4c6414b4aff86be2bfa770c3550de93b7e104820321853b766a382dc9db715d42e5487f8dda21fa38bc72f0fc24d820f3c71703cd3b6635586af036d0d361ab834c9dab0e7c1fd83ee9da709dc0f34ed1803a00940158031092612d21c9c28107253b2e05780ad0ccd3b1622d8ebb874a) (ReplayFast.packedGroup 6 0xc864d083209433065450c53a18d662af6317835f0dba4e72190c321157a2b6419389b8a73f2b64585829313714e7628f86f4a64f1e3c3b849a1a64e26829cdcbdb09c6302221ad197177210d48cf5399979e138c5f6526fa4de32fa9cbcb3d0e0e2dd29cac1c1037e26729c9c473012527fe2f585ed0bca27fa9c8c86b0db54e3e3008418a3fb0ab48fe538d8bda27c25ffc487090a2ffa9c5c3b925754e26636870717ad32163818c84a70f29f43838ab8a70b31bc9c1c70717b14e06940937f8a3e15aa9bec1bd14a14dee057854ea6f3121c2458c8e903f207c65f537784e64aa29bac673250d4dce36586b116ab15fc5aa43258d7e0c92977d2ef00654dc601881d6a6df30441968a2aa5fb0ec497e5243a48620c29b6c4971b854dae9648478a6734ce44184fdf835616261338fde864b0ab419287210d22162443482c90b161b6a9adc5d50bda28c294cc833100e23549b584a6a4df4d6c6fe499f8382267a682d26f1ef91c9e393883099ff10a494c40938102024a67dccfb19fe34124cfc99f14b54dae07581b905c5092612493658f3e20e28fec1c11d0108ae8fe822aa6c7078c2da5361903e18529afc031093d4d76254926f1169361e2eb8d86a6b746f4418535987723f9c9abd26f0b2934e61dc8d38a6ab0ecc8b1844f1f6d4d46141873ca69b02bc2a65347892e46029a2c497075d4d0e2389366a683125c358533d8e9e1f7299dd1bd09f54ce68de921e97c30ab40dd8be0a66b3a2c2cf533385fe0d2a67fc63f19fd4cbe2388442a65b0ecc8dd4d338c6234ca38ac7150fa20efa95ac63125694cae31885a6a60f1fcc4054c4f8852313a90fc487197d36fe00d803107c52aee09184de93471acc2ba8dbe93432684194832b134526864d083331575327664e84eb18892b7e5b084e516892b7656e8ae115f613945754add95be487c2758adc95bf2b7c2748ae8969f2d3c2748b42a5834c9c190d30706424b02993c32f06620c944df4c53865e0cc44f14c49865e0cb451a4c3d88e2153226fcc53189230f426f5325a16e15648b94c9ba6160d2a629cc9b264a314a64dcc891936138c61f532589ba13a46234c5398a6136c66044df991e137c62153238d721afc35d8b6ca6372b6c19989baa62f01fc1a75315815e151a987c5530aba42a2986d0a70ab24562985c2c1058600ca0c3c07f00fa061a984c189018a04da983c9cb065a2cf2981c33702694bf629192fca603123425852618c6e498294cc48b25314bfe1d28446a5fb03fc25c52fb8c6a32c2923d24718614be609984209ab314546ac52f584f619f2978c3d909614bbe36685810d614bb602780c7013514ae297852b198126ae19989aa86fb0aec1be80d923614b9e9738172a5d302fc0b052e7a5024b1e28d8562a57f1ab41a552a5865e0cc44fa5295876212da948c515091e12c46a09215874a015c1f252138c6215d42fe859ea4232fac0428a7ea1f31b2c35850cf9c920b3a426c6cd21f120f6426883d0b690eb631883ac9cb30aec1a94d39916a396441b4d118de6147c0b091b099e70ee48674c83890a32da600c70b0e1a13746004be58772313a0b9c1730dde4a525f0c323059105ce0b9928115fb360c96c4a939a2e1c1c6114a7b877234e250fc1b9010609824a2c16f08a905ce948817286fb0aec8d8837d02c11fc619789ea82e705a40b99367088e030405f802f1fc2156e1ab817582c2287c1a7417382ea05cc9088bf082e705d421292150ab64afc31986ef16121fc44a2817319061c1c5f249458c623444382921119e51fc631a8a7a8ab705d490a8afd15262f843f881c107723df48678837101a156c3838705242225122adc6332422156c4bd48ada492262a255c8ad09551fc60ba86310dde1fc25f0c17524261c1c3828be0a48712143904be18c6648445f052138c66484463d871317d5433e076868f1bf93ace3868bea952705d431a86ef15261c042b1876c952718d45498a7e933f06fc4cf4a938c6a1bbc3898a9295fb05d49088afc99b3169c2d083dd19b13a6e15682c89d2f4bc43414cf9a6021a0a63cc6cd06312a8624a8cdc82eb4a940ba4a938ac62a8a534c5eb1d352576300867a927f115474b859282e70ee404281729243115474b88b48fef0a1c31e867e8def01440514175a4561fdc0ba92bf24864b9c92187f702ea24845348a93084a24fc4c58707128e15c40e083b91fc23df42218831006200741d2882b03b6433c37b8614927f2574383893e94d31fdc9244921924a1c1c49047f78a320d64909417582ea28823b7c3ab1d6505d692192e702e91db655c870515410b2e2fe92b50b921a048e092dc82eb49f4921842514d21dbc0ba87050596144c3b68085258e33da3b6c70518f10b2e921927d0ede109453487f7257505d63b78425248649f453480ed25d21bcc289850323620aac15d8c87010a4b1c67c8b6725da0b2c3d9876d0ac205d2976c32314794ba63b78425248649f45348c870fef021496387f18ac630523b7d24324fa1094534876f0e0e490c53e476fa4862ae20b9c0ed08aa1fc43fb88090ede12a40b9848302821432534c70d0e0229a45f58085184a4b1e0e083b9258d4b9e1d68fe108850eb6018801d07593f8606080af1fc14b8e2b986470c294b7e0428454859b1ed416652db9a2e1c1467b4fe1854248ca1d6c3ad074a))) (q (ReplayFast.packedGroup 6 0x19aa44d28f03410d161588344a90f063c0af4f7380f201dc7b951e184da47846d5530d96e2043a3ecc7d90e7d25de02581d903a618e42cf492da61e4c32483c92d120e078c4bb4cf199e2327c2738d0aa643002c1f8800d00264c82a42d0af1c6216924c9c3ff1325520e1d2932e9d2718ac74954818de21a0aa3fc28303f538de0768e369dcb3b9403441db80b210ac0ed547d83e2074aa3dd3cf006603d416f547986aa0b8a9f7c2dd0de21682566c33505662b349f75477820a12d2a3ac1071b4151ce08882faa73311c422052338d6e4e62412c533029a48fc412461fa466195c30f54718de612caa37c05928094fbe19a93ee8f871f0c27d4c49989251bc191832d167d51be56d8327157d00563f28014a8db47440fc5423807203440b5814d2846019aa35c4bf27f151a62608ed4a8cf0e8c1f7546581a20532a31c5550339518606f8a52a8bf0e7c1fd84a30779463628a918ca8bb15f4a24545b834e215206ac0d5019e129aa2cc19b251f4a3c033545787a634caa2ac2af0e41514e1558720a8a30ac41b282f6a89f1b3456f86ad063951361ab834aa8974afca24c62f0c41511e318944587a639b25dcd3670c662ee2a21c1d903ae51061ad82b3066a0b7a6d5c26d1b55501e3149406a87f14742b54c778a4631da920c63b2481339631b8ce4929706544a553f586ae097230bc5130c2d135e28c84d699af18e466b446986aa4fd2233c4690dde119a75cc26b23b61ea475c4ed389460f0242ac5b310aa3b4a516c717080646ac0888011000628b2a1ec04b239150ee405882d1ccd50e61af939ca86f0d6c37a543580ae0f8a67cccf90cf511b603e808108d950ce03f80810a1d50c609384d2a85f4f0c9e8542d8d421a8c074542b818a027aa14c579079a167aa0ad41517f5426e84d911b072e429aa13cc2d0ae630caa12c6ad0d3e0c5aa11d23f0e55508618a811f0709507e2e186b0a83b121c254541b832a0e1256fc6cd0b9513ae2758adea75f1b3424993ae99af15ec0e385a0996f0afc44d452b8a5632dc66b53e7a7ce30e2a0cd0db04063ccaa0bc6cf0246134a9a0c57b27fd466e36793409997466c665541597b2136c6035247a82a0ccc9235415958a0cc44ef52b78e024962571cae3065a281a563d2b7158d2bde9b78af6959b06b48e749e7959a0cc44f353998566370a88ec70d223921ce32c8620848f08c41234719a73213742748bd08c2f14ec6b241bb846206ec439861682c71d540b1871886b31b841ac939ca82703fc6a0541187da334aa07c3cd092212da928c6cb24a14ffe31893fea80318c42d28057280150160409404a80318c4a0092d2a81b029c05982a08bbf17dc2ef8a4489af055426b4e9d892a3a72a05c27f0c4150262bb8631280f19543104245a1923ec412291129ca718c42fe8e52948f2a0453541dd9d96291a0b1c16303b924660218918a7eb0ad416f4c0d831a226a38ec02d181900960128185031201fc9fa80d90e3a015c0469405874a00caa01c4470af250061d285a4a7ff006c01892d2a7fb18c433d53fb822200248ef53f9819e044264ec70119394fde3088236a7eb00c401686df1136483c05f8b4fa69602325a0c3ab088113ae5a784eb16814d1e35993e10d664f449a353f39e72444c10490e0a6f702ac9bd53f194860cb458253ef8246473c69793ed850207da61ecc3d0a1d4fae0bb813ea7d30a14333415382a6060a9e9d3d3157138862638e20a7cf2f2c1b28b74a7cb133c26f53e38aee18c431253e185663a729efc3330652273285ad0b522b20e448944f1d88063c72641c519093a05546418cfda65e143a641c51919fa1434221815523492d0e9bc8c8319252d065a08b4309ce2d129eec11f032d4f6e36693afa7861ac29d4d3a9275d2c4e1b48b12a48f0cbc4d24c6398c617845014f23971608c46194edf939a27741b289f48f2b4efc3ca89be96f32de47918edf21792bce5798c5394460cb46034b07a48e2c1a4d5c9ab15962b2619889e49353314c5648333135106ee0dd8a9ea7b30c649ebc0e30d614f5688990c9047e43ea9e9cd2504622f2a9e8c6cf24a14f3e15b82b900654f0e15e93c2a79b3b2c33f53cb866e046c09b53c9863e04fa9e3c5430acd4a962b5928096f34a945bc53c5a2ee456c37e9172a7870afc01953c18cce1a029dfc36d06de273a9dec28303ed47568ea808ca77744248ad833f211926ae19789aaa773078c86d53af97120dbc59e4e918aba428265bc52d196d2b3e74882e3056e00ca4d7cacf135d4a9610a81ff1e4d496692c92a514a20cb461c53ad8d9e126415f86b0993b4ebc9d68c9ca76f047c09b53b58a3e4a029d5d3ab17f5473e36791ce9caf026472b53b38d5e0c5256fcadf16a14ec62738b16a75f31bc65784e51a0d4eb627484e718a9447661c8bdb09d22ff2854d13722260e44851509b87160e3484c4f2d9e5a0e2c1cb90a89e5b44741c6909a96f3435476f8f2c965b2de41b78b2ca75728541968aeaa7530db41b48b24a74f064c18953a181b60374358531b8c5e1b7437a5259a6362c3a67ec5190a1531264dd925913e9306e9d09280959f312460d833113d126be57d89af06662b3a1cdc1ab07352e3e51a81e319f902460618091171d135e24e850c8253150c09484d6a74b29341968c3499971aec66553a384fe0a9a29fc53f0ad1) (q (ReplayFast.packedGroup 6 0x4d942c94a0d93be17ac4f54a0b8e0230224fbcc53065e2b22272c6b50d6e1394573497585ce20fa46fc0cf022507a60d3820303d1237665181bf142913969128aee802b03ac00a813f0d6e139419b46e9837e243a272c0eb002a04dc09184e50dd2139c3898c068dd303ac00a813702461ba42724789a496286a374c6eb0ad6300466044e581d6005409b813f296a139435a922e89cb1ad435b88dd1911005600a94b511bd005607586eb0dda128c37484e50f12005437586b70ad613ba4a8c6b709dd1e2672584171c7913be2ae89ae802b139437586930d32005425184ef0f123b340988df90ad64fe42ae8a250eea232c0b484d329651e262728015094613bc37586930d6e1a643c484171d8215ac098855d1bd6134c9fc8aef144a03b43ba88ca8f1303ac37586ed0dd33a9c0c4856b0d6a1adc56e80ed246225e4274895089df1bac34986b50d3238d47258e3d0262105c2b58974802b1a4c34c801509de1ba43c48e348dd352d400a855d13ad13be35986b50d6e282c64581bf15cd0056a5a84e5002a13bc72d81311baa033c9fc87570ebe1d3c40a86e91d4e35dc01f817101e11ba61fb855d09d913be27286e907ee27dc76681311bf24fe43af881509dd27de4fb86e98d6e1acc0ea86ed0dd23a9c3c8825e93ef0fdc20b89f702623b042ae84ed1daa27e691b881093ef1a4c35a869909a6157464440158d661a4c35a86b70d3238d47258e290262012c6e881d9019e0694717807909a6137c20b8e3d008a51a41cf801493af1acc35a86b7192e28340df8ae8936f28a4a3347d18fa20f024d2c56f12fb48042c6497589a6137a4b1c73710b9254661f80ed12a113be276870b09dd242e91b87d0921315ac387490588b60fa2449c6b3112625f247dd467089e3bc2479c44b0ec523b6380911c91bf1ad45f848d9817e1ba48ce48d78186063c83448938d661ad44b184e712e922263838cd289cb1bac27288891126288c273856b1435224e4458cd3296a1c14660488b8dd61acc27385ed0ad632ea444c6b5296e323a272c88909ca224c27484e711ae22242e886b30d6e236446f80ed136e26c444585d51365237e2e886b3121217942ea890d1116242a46cc9a501da241246bc6eb0ad6174435989f9145e235c9ad489389ca22242e880eb0d661adc4dc8895112603b448788ed0ba6236446f86930dd21a64057919d0999237e44988950dd23a5c37488df0d0523b644486b7137203b448785d101d623b446bc0eb0dd61a5c34986ed0d32134c26685c50b96048446b44e589ca174444485d90bda17bc2f489f701d61a4c37486b70d3223ec74b867b0d06222c47a8b0511e603b44c088d911be11d426648df8dd61bb44eb488b8dd219ec34b88df0842196c037888a91f7174435986970d261a6447d85d30842134c26685c50b9601bc091812108ea0a0c72f48d98d261a6409088d909a1222e34b86930d32134c2e285cb0246048444549f781d61adc57080ed12aa23b637586ed0d6e0624753813f026e2376091833691b7197433e488b8cba397a272c8890dd61acc44584e909ca15ac67b488b9116236a46bc4750506235c0c480c50841236e35986eb0ad64b6a46cc6eb0dda4c243749069031e4672445c88909ce17cc37586b3111615ac628488b8d321a4c26684d30ba2222a46bc05f0246397a445c19300be1bac35986e9084215ac67a88ed00de4672444c5d10d661a5c34986b50dd21a64444888b11b2328c46b85e10bee17cc64f8c4129723282445c5d10d2e1a4c35a86e90d3217642f685ef0bd2329446d88dd188652e465548898ba21acc34b86930d6a1ba434c8889141e222c50a85e50bd6175450989f7142252e626985c5099a064c23a865d01861a0c0648420a96f1acc35a8c8b0bda282aa5ac6eb0ad5517e022945ea8671bac34c80b52866151aa59c6b50d6e25ac57780ed19114d8e3639362a96351fc8ff867c96331ad41af8b18a95f06fc19182ad1d011cf62e7873d060e1ac239ec2810e7952b61d58505269152ae9d08032a953013c05154a78c72073478a542f8c721682978c40d2245309e29092f0970750bc019484da78621325a0c495168129e653c8c2704622e0a98cc26725512ed60d68bb49c7f38fc10a9318a94b1234a0b54a38d6a1b7c28a86f4a943144c28f8160a8a31bbc379825ea857011ca155407969e0e940464727890e15c41dc858d08521c9a832c8ef0a36015c25848b9891622e27f4c57d280d176e7f485db02de41929d9c6370b4d41ee29184b6972b19545ca50698dda1bac0c14fe982e2176a7f2c6a127653f6e2d693209faf01e403b907a966f30b45c1836f166d3e1e0d6830d050207d27c1c6c703c651427bcc52109712e8e6028ba319a13dd67ba816f02d63e1a7bacf7902e241a2689cf5b1fb605b47f44d099fae05b47f248559eae3d340d3839f07f621522edcf8302d63dd22e9c5db0ba529060b8816f20e1174e6898a3b149a174c52145db9a12290451c85db146d29062ea85e5148134262f085ed0be63422689d4a11a26177468554a18bb217a468d549f8bde344a468c61111a1397e72f80c2a93b088c03547a78eee1e9aa4dc1fb03ee0c148e8549988e2142475d549788e23aeaa4ac4f302c14c6698c8294a92716e435846fb81761beaa48c7770341523e26084eca91b0e8c1f8548b806e) (ReplayFast.packedGroup 6 0x11ec2268d8a91e708f41fe803d11e52bee01e8e29258610346b988f3a5ca2c8a240cd9f174235aa215c6b30d6a006c215431b8d661bb435b8635196608d603e91eb04c1046635986b70cd247e408c823501ae036457d833705ce0c6c7348dd51c0638a4970875f2356200c39786b30d6a104c2ae936111e6120218dc6b50d6632243b18019005e0f9c37582350d6e2bec2b583f708960cdc17380d702320334334831b1af223743948733045a200c0898dd10aba1202644c1190d6e2bec19b82e7046a036406b831b191238646f592e123561cbc2098d7899131adc57d833705ce08d406b8119019a1bac18d840f1af21ca4399822d100615ac46e81131ba22bc6334919086371adc57d833705ce08d406c80d70232387c5788df1063635e257dc23501ae0464031813c846b08d408c86b70d6647e40668e6900762bac173811b1be2043c8d5872f00ce2bc608c802f00321acc35a83f707ce10347714aeb8d6e0cdc1908ec6846b1a4c34c8235146b04742694235823219a435b86b323f208d42a88a351b5200ec5184a35807228c6209847f1466019a11ac0630469284672d8db711af237400a42358d6e1acc8fc823511ba38a42ae89af2796396a08cc6b70d6647e400c802d0dd60a7c14e88d700e20fdc08c86770c022ce40fb8a1102a604b408e811b01be0c842b58e3520d2396c7638db70aba2374a594a118d6e1acc8fc80cd0dd61a4c34c8337026604c4173856b09a6275c6f88efd1d0e16cc13b88c11551275e11a88dd0982375246ec6b50d6e23744eb84d909c22baa4ebc8dd0d6e2bec4eb48dd8d6623744eb84dd19ee06fc51a48dd8d661ad426c84e111b908d6359801509ca36a46d2855d0f11054e349869909a61acc34d86b706320c8472d8ec11d9e3b1c6f18e7d073e13042d9945b15e206fc6624119853e235c01080270d2e1a4c14e86350cf608d432d80c30b960064038867b0232284401686eb0d261a6c37686990f9652d42698a31062e04cc9b28153146e37c46e08ef51c8e131ca594a379c8e222c26084bd1be928c6349869909a600b43e58021004e1adc4cc82ff143a391c4d7888b1bc6131c764488b8d6a322450d888b1981287635b8ec71c8e26ba508c5a907ee03345148df905ce043c3af87e507e6130477c42358c6a0a7414f88d70cf60084013802d0d261a6c0fb82351452046c18e83191bf226640998f011b8e3be425f8014846b0a7401681f70d6e1acc8fc8a11046a241e2d68e50846b0a7401681f7142218d414f801911ae284c03886b30d261a6c35a94b508321d8c4838319026616b46ec8e871b5a08d400a4a138d6e0cdc19085ad1cf9284635b86b323f2284414e802d03ee0a7c00c88d700e21a4c35a8699296a1064734876319e2241c2698dd509822872508d4b5053a00b40fb829f0032235c03886b30d6a18d420c87631422241e35b812d023604c406f8aff0642384471a8e7d1d8e36dc0b5855d120d284650986930d6a1a642698a1d046a37646f88205142228c42738a42846b19ec0108027098e130477a8e87233a26640c781a7040a3b5c11a8e1e943b33242f68a1c94271acc35a8a3719e2081474348d780321acc01786b511ae0fdc1f383f91a9d235e69b8d5305ce0a7c066866911ae035c698810f0ebe200c5094d538d6e0cdc6a94a1381e6284c240855d1aad354e1908d48942700bc00c86b30d6a112c1f4809d1a9e114c69448d78d6e1acc8fc8d3b053e00640178021004e1ad414e86350cd2284c9b286771ab61fec23d844b07d2353c22684531aa634a423888d70139356e6b1802f0042009c34b869b0d3208f493b86211a8609cc0d482370c22354c238919f0186142408c80e8942734b469b86eb0ace356c95685590ffa1ffc51287770d6e26bc0ce816b1426384406f813894271adc35991f9066e0b9c08d814f1baa275c0768a131be22bee26e8afaa6cb0084013869b0d3246740c9818f01d13b9e964847a94531adc19b83211d9921fe018801d10fd102e514840b08123be2514c3f71dce3a9c2008a289dcf18d41fb86ed1dce4d941304ee79dce104477153658dd61acc35a83e100b211ac1d283e6a6c335e448d8e60a6b74d4c78d930980220fba96dc351031a0d2a925c18f0a02482a66ac48719aa13e2918c36906da2c72917c0e502bd2c4e1b68b1298ab2d4c5ce836517f92e9e5d38b5b06ca30225e9cbd317b61c4c62a4bd38e0e1c145e9516788020fe41ff9166a44b0324900c04d00e143e66a683e088af115c27f9496a0d7229c44e4fd9891a43e20c3c10706ba148c0c34f7b866a33a2253c48509ba129a1ecc63707b1344e71d8d1286e3020403e807f06e23f6483581711ef53f66040807d00fe0dc47ec43d98a420f6423649d980fa27628f5c0170052076288ec42926c213e24cbc62f132d3ed635186ad0b890eee09683ba9de301fc15d83509cbf1a8c8f54e4b8a26143a69ec68119eb430c33d4cd982da0672650d26307e1327e03f8c9786ae0d3a647c07f06aa34f2645c63719b1314e34f86a327dd3146018802f0589310631b859e987f14841ec8fb519c9302e017849b1816521c2854c0186ae09f48d8818d01852fc60408942960b0d5c9fa8aef84c22ba6063809c95cf1bbc33d4add89c20052564c709180928be1dc88b49453100c6af4a13802a4fe46f84a0f8496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc50c86eb0ad61adc72389af1bc63a547088ec91d9e01e41398e2089df19dc20c44e58dd615ac03086930d6e1a642a4867b1332134c50e8e47135e378c76684c1111512060f4890688c7118c09e401582a605cc37586b30d261adc34c8337060600546ab8137176a34ec2b588dd0aba134c3c484e4802b04cc0a986b7066e0c0c00a8dc10d261a642698480802b1adc0a9833705fe0c0c00a8df11dae033c2c58e9e802b04cc35b83370606005425d84818dd61ad42b584df00da275c0f4c6b30d6e06b40ec415382e6054c69f8e8703d204cc0988dad11e637620f4c1731a7e3a1c349869b0d6e39f41908319025a52d46d6818983d226ba0a9c1530312118e0b98d5302461ad435b823d0cd2355ca5a84df07ee15744d7847f1a921fec09787371a5a2e8446b8d29049e34ea0c4c1530d6e04b409894b5031237042778db68313054c09694b5026205cc35b829d031226bc35b822b8e0a49620f4c6b50d6e005456e84d92755062676386eb0dda0a1c11e88d71cb64b0c0c48d851d2a05c45d0803f08c6224c39c92a111ce3aac2ec822b11a9054e34b8153023208f433481e90efa08143fe87fb144a1cdc2408783898204523bec6930d361ad435b813300920c64085832102d236146f1855d235e2d320f4c6930d362bac0f4813306311a5e0b986691a62355c27ac4c1022a1d7c205c803040b15741ff847e83d3363c6f88ba91b81054e0a9840b0d361a5c12781b702e6046437586930d6e1a6411e85cb03d213d419b831d0efa1e0c1028d3b129615ac2698a371cd11e0e3c18d4304de3f6a3c1c07d0dd61a4c34c805d008e3a9c099894b006615ac20c84d307860e944eb85ad140a3bac2858e9f0f0610a4513477d9abe3a946fc813300f209bc4808dc689eb1a4c34b85cb0d361adc18c83211452284c72d8205139107a631a867a82a7093c0b9867703d2054c3be84f51a75054e33b824f02e61a4c34d83191aa63a9c2a48b3907ee054a3bec1e90cee1e6412781730efa13d659c84f48efb1bac6988d4300f22a9c6628d5689eb1e6437586b30d2e1a4c34c85cf0c1215ac27a84d313ae3a7c03c91f71e1513d6099841a83d319dc12781730dd61a4c34c8d631d4e152459c83f70ad6134c77e81530266275a0b9c1190d6e211457d8173066e0b9c27a82ff060207a433b877d14ee1e6613782771d511df673b877d1d1e01e48d5937683d305cc35b833709ea0c0417f82e715f6211408c840b1af21ca411689870efa07a410188e70b5a3a923bec6b50d6e37640a792e11b5a381c0bb887489eb1adc0b9833705ce2bec422806302321ad43be8a97026e21d40b4817709ea382c6ee8e9f149638ba27acafb00c61adc0b98845066e1df454b81370d6a046443a817705ce08f40d487991c72374427a8dfe8f332bec03186b702e6211419b877d152e04dc35a811910ea05dc0b482e70f32379c70a8ed7149715745254799908a06a457d80630d6e05cc09b86b5023221d40bb833705ce08f43cc8df11c3e13d627a92e08f3321140d48afb00c61adc09b86b5023221d40bb823d19e23734428879910062bc2678cafb00c61adc0b981370d6a046443a8169066e0b9c42286eb0aba06743ba8a25022a33162b588dc952f0b9c09783031b6236e46d6827114ed1df635b8173066e0b9c42280630dd603ac09b83030efa15ac46b477d9d3e3a1c1378a768b1701e490b44f58eae49dc428440d803602720b9d4b5152e211474a8173043a3b3433b8ecf081a1ca42018d78881b09cc03c91de82e72a5c71a884515f63a540d4803b02320a7c31a823d00ca1cac39787330efa1ddc40181c3081a05cc0b484f503391036334844b080611ea0b9c6eb0d2e1ad435b86990cd22f1404e8ec1003a162c76686770c4210340b98cc11d852a5e57d806302321ad435b8a9710ea04fa644c3b9090a4d7254bc1690d6e211410c832115f600ec031869b053a4fac09e8351023e048c58a8e43152e0e1476b4b1591ba27dc2724afb908a06e4483c6ed13a523ce260801490ff01641f4417388864cbc22380bf02e6057c2864875809e042a422c40310ea046435a86b7047a23cc48388451c7a3624424816902e247646de48458d661adc02c81d9035a1ad443f83e90896046411e866915f647644228d670072019c399880308f52bee35986b510fe0fa422586b7047a05a44248d7f1af64b143fe91f1254201ac108820d1b2e361433b83371b360b9c78549078d6a1adc7148e611aee21240b481711b52241602b810a91e721d435986b5049e398402988f3074a2412479c875049e39840298e5500f238a408c86eb0d6a1adc34c86691cca241c0338003007236a4085817702d2380c2878b151cba15ac479876b0c96053413984f71ce6477473549078e6623ce40191911cd121d614e823d0cd200f457d88f3049e103403391f10e661ff443a8cc11cc921d61278119053a18d433487e510064ab47358471191221d434b9367120e188433b8e6e991313cc2848c891c05241e220936700620e747f481f7120e0fc2644c6b50d6e019ca11872f1b521ddc027810b02d2232c73448f3847a0a7457d803d0762046437586ed0d6a1adc31a866908de23cc6bb840d10fe019c3998803255a364c64484751982362c22084f30a1235bc0c2942323b2359a660c44d08f5322634b8621265e) (ReplayFast.packedGroup 6 0x224e78480bd12a2224c10e8f4b241238c417385a9080e2c547ae818f1e8e4b843af91ab0fca1cbc90d489392a23c247aa889305ce4b747a5803b00ca29567a791f12651224e7848407162a01ac7ae8729031e08b444949519e123d5405e8f51044625441738a5502862e7c7a7833f163925467848f55072209ac9048f4b12a238fa58ecf47031e3d7458ac4c7145923de1398f4e8c5b141431694ac80473d3c0d68f4b0052008c1398f6111ee26642638f5c91ef09cc7b082671ea21eac45848f3832204aa244c2ff09123d4a3f6c2e70fda1ca48f8898711e63d3417f8f5526523d3a479c407042216b45d647ed880652740358d791ea208447a58f4d035a4b7418187ed1e89238e4798f44905711c47ae47ed84f61004835806105ce0bfc18282fd03ee3d542d48b8d1eae1fb47a58d790e5248dc11681490022043a3f6cd691ace2864066858b1e9d1fa67a280c904f60b9c1538f5b0cd213d47a443759e920c441858d691ace42bc35880e306063d4c1868f5505ce3d3c08f83748fcf0d6c8e5464d84f638c40fd8a1d1e9517e601d841500d21ccc40187310fd21ca43f3923711c63d8433585ab1b6611fc23d85f91bca48d41cf8f5908aa11c43f68f5d105614b4326865304e623da471c03b082a01a4399880308ea3d7433888e295f7018418586b10752038c249849e95e3200c7a7807904e6192a575c27f25ed2b761c881a095b320bc7a645af8cde16ba509cf4512eb0c347aa47ab8b7a3d7c05780ab015a029c4ba8f09146e3d247a8867304ce08fc10b82970f56200c50949758b7a3d7c01d8407043a01a439480ab045a48dc01d85a900f235a46b38de5029212ec00891df04e209cc7aa8f610b82170c55d8f45098e043c4ba8f5c95770c3409580e127ad22c60648f0900f202bc0558403145a131c6bc84bb1eba1ca439991f123be200c99482731eaa3d8443b86691162153254bc4bb098e241a53bc7fd0ff228949fd4a4b8b5216b433286771ebd28de02e80c9018528a603193c8944f09ac8ef4489880e089424483f086eb0e3403c827125521da498f81691b5e0dd47a3833902bd287610c82031ea60c0c7a64a1987523712508c07b13b22a6a324c84500f619247a889d914222a6a509c2051eb5192659c8f5701920e8c03d864907e2498c3fe8a9b198209947384649967237a40648f5b074601ec4c987fb0ff24da48ef842f04ca192497b8f609423276403d91df0ff20e8c93183f10b523d6c4c982051bd219a4337841724023d84502c0ad015e19924ecc2671e9d275e25e8f5a93933d4410a826d0cde0a5c4a8c23f1e9d24064808f48920f04ac7a24901835a096401480c9003601c41fb827b1e9e01e40308539218619a41308357233a3d741c292ad1eaa200c138864a90ab46247a688550efa3d3a479c4c11eb52376339847e91b31fac7158f4e8f43100c3d0814891af11c4a564893a5c23d1a429c079266120be2d9866f1eb63d2410283ff0ffa498c3d083f08f9b2d8c7a247a187463d641cf8f57001a0e743828f5f04da19bc32591db0b5e200c982844b08fe1e843e68f5d292e14145958f4b1b6a3d3a3e6c66f08fe154c7ad47a188960e8c7ac839d0c1e4cbc2ab8f5c8e0b09b433784010f421c146d582210416085c7a98f4d1e9610c47a48f55105e36cc1ce800d0746192c83385af1eb21f342ac844b16ae3d74307932e905f09b49318a9b0f4b01e47a747058e0a088410582171ea63d347a584311e920e447aa47058cde09b42d584010f4a1ff4429847f0e0a194a3d2c66f0b561004417870d0bf51e862d5840104da19bc3d287a10f56498c3f388031b660fcc5ab865311d211fc1ce83a30a5a183c2258f59265e3d72445c7f91eb6081443ac669235121161ff8f5a8f3304c47848789880a3d6a3bec77d1ebe083c2dd42018f223d2c09882011ea51df603c82770b6616ec59c8f57073e08047a5879107ee49922ddc1311ea516de2dd85b68ddb0fe42018f408d2f15a494045db8bb6393a349cb37177e0d945b6454996ce30941b28bb689df13bc59a836f170113be1b68369163d13ae59b836d06d22c82272c553203d12069d493e688c74ea4231836924620db49d84463965a139c599836f16fd10ae1ab92da88172fec4a680ed15b106269e18d2e82e7122c88e415397de2f7445c8bec8233426c8544099806206d49ff83e8810f113c7738086802b05cc00a8d370132005408c81311b4a390c4798dd08233046400a8e348233026400a86b7296a36940c48e428133005437586930d361adc34c8133025a15ac71a8e4306420c6404c8e2909a62c5200ac17302321ad435b8669002a0b9c6a981530092042c0b48aeb0637232c205877a82a71adc00a82e706420cdc6db823d02a636145d0873b0eee05c44658aea82a71adc00a82e706420cdc6db86eb049e396c2b588d715d5026602581e8802b1bac2b5801508c6054c0308099025a10ac575830d063510ae215806d03d22544508442b8d6a2aec275431b8dd615ac231829f0cd22bac76b8a1d023e048c18d943311b211d42388b391dfa3bac771827900f611341fc85ae81331bac2b5801508c6054c08c86930d361ad435b829f053a18d409c8049021607a44ec8481013205dc1a8842b062e0c845758e951c223af42ae833f163910ae09c8177009201c427281f70856)) (q (ReplayFast.packedGroup 6 0xe4c7a681ed1ec220bc7a88a371e1208347a98301112d07b607080e303d6009c6b48d6707263d341cd8f5f0b6e004c7aa80b70cca0e1c33b83011ea2081c7a941eb80263d541c98f4d01be3d1c03b80e1071202bc0f581ed1ec211d42398f5d1eb213dc4228c0f25521fe43ef855708fe1226381853483db3d3c4178f510efa3c241068f5313220d4415041eb87263d347a780131eaa037c7a380770712033405b81eb1ec211d42398f5d1eb24aa48ed876723f63adc42d88e683d70e242d9885283cb0844035401381be3d1c066801303ca1d9c0f5847508e607b47ae41eb80260e4c7a680e301c2009c6b48d6703d616a42db8f5f07363d3c1c48852873702dc10582111ea228dc78441eb8026037c7a383931e9a07ac33341ed9eb23adc19f8f4e83d7183c1cd8f4e83cb037c7a3807707124aa2009cf6107263d3406f8f4700ee0e2454d926323b647ec2d984891ea60ba40f581ed03ca20bc10680131e963d4478483f107ee1e42244c3931e9a16cc06f8f4700ee0e2454d91f124c604c43cc921b1e110e4e08d802d03e90e261c488f71ec1045e330811687131e2413280cd005a122423a84731eba3d641c481fd05ce21141c98f45098e4834330d1ad28cd0e4e016878904ca0e240fe830d0cc23d521c4c48908e63d641d184751eba1e24066802f003200840138d691ace16a42de8f5f08020fc43ee923f07120ce49858eb713a2039c7a34389891216a42398f5908ea3d743c48265019a02dc7a782711eaa0e241c982e70f572adc7a244898f12099401780190042009c01680b71ad2359c0618f4f04ce09c47a88f55146e3c240fb85a90b7a17043d58f5f1e9610c496e8f5305ce4f6c1868489044a039c7a2800710ae3d1a4e8c5c1283d1e267a6826f1e9d1cb68018f568cc309c47a7462d8c5a29543c480668c5b001c001803b021e3d2c3af8e310fca16a40a4441d84f22a6a0ccc55907ee06647ad8b1d15e2190c95641998ab20e7c1fb83f124c61ff4956866b1ebe3d6c58e86450f4a263a02dcf57073e02041fb80b708e206647b0805b019228dc8c4827d1e9a3d3c7aa85b319424ca202dc08108e206647b08f57016e35a46b38f09083a2e342d485b31e9a38c413d9189215e3d2c02d91ff03ee3d3c0168031116218b43308f44833311c47ab80b704fe28dc20e8677016e11c413f8a371e1206642d48b8c833321dc7a78f5500f209c40cc464d880609cc03c92a923be192c8d587290fca274439685b31e9a38c48ff8f4b05ce00ec034864d1e8a131c984920c8e5b01e4139872c93a3192c3f291df0e52100c2d4921a931f2ce44a8cf5711270fe4933485183ee3d3c0d287eb84e64fda3f4c0b71e9241ac3248f5908e2462451b8f4d04fe16cc7b0475780f208fc943455f9e360fba10dc0b704ca09b451b8f5083332a6c8f8891a816f02dc0cc41b387f2263a0ccc1991e8a3d240c98f5d0ab23d6c2b483ff097a048462340b783323d140c58f4700ee02dc7a68f4903223d5413a8a9b24c6064c7ae80bf017a0fdc70986691eb612f41f98e230b5219947b041999eb63d242ae81990ebe28944018775089208120ccc0b71e9a1e0c0cc82f31ea906660c8818d032a3d146eb93111eb902de05b811f036502de09c8f5b1e8a06cc1738f49016e13043c187570eba48fc0a187e903660bf417f82e71e9202dc0c78dd7031e3d1c7aa8f4f06a60cfc6d78a3f13a206642a189d483673d2405b80bd03ea06cc7a7821b1e8a3d6c26087eb032a063c7aa8f4706a60cfc4e885430abe27523f5c0b7017a07d40d9821b1e8a3d6c2608f490fd33d7426785550ad2286a10dcf4f0322062c0c981211eaa3d1c1a98f5d1eb60cfc25e89d0816f02ac05e87e91e8a06440c98f551eba3d2405b87eb24123d2c0988f531eb62c7c10d85551ec23d7c37e8b31163a3d5a3f5c7e9023e3d123f4c7eb0fd202da3f5c0bd03ea006c05580b700e20fdc7a7807903f616a47ad84c107e64d6c3f0827123563d54088818d1bad1fa63f585a90fd216f47b080ab16623d5c173839f07f22c541f88f550fc206340ca91ab1bae48347ae47e985ce04347a48f5f0fd23d447ad867309e91fae7a480ab017a389c0fd8f4b05ce1fac7af82171ea214e47ad866909e91fae5988f5b1eae1e0c8d69468816f02f478480b71c4e07ec7a58a1d04323d147a982ff12a102de4498f5f1e1202ac05e85a90b7a16fc7b08b331e8a06440c581931eaa3d1c7ae82790dfa01dc5c6922d23b63d5c93b87eb0ca619a405b81f5034a3d3c428823d051e04961528f50816f02dc0588d691ace07c450e830b024a28647a54b339e122cdc5998f5d032a254259bcf09015602f40fa81ad1e96085410c8f511ea60a84861826106b60cda4a8c9511e912cce26382e7022a46ac38b48939e1202f410e82251e963d4c904830305fe224a595d1ad0229224e7a288931e912c8626091e302292c7e1b18f5b017a062c7a3811f026248240fd81f51ea63d2c2de81b31e9e0d4c7af833f04361b644ed4b1d897a3b5429b87df0fc125467848f55017a254417392091e963d3c99491f10f1235e24a8c8931ebe3c247aa89511e9608547a88b1d162a3d8258ec0ab017a4bda58ac279162a131c7ae818f1e8e375c03b8aa8962b1e94553495191263d7c78480bd035a482471385a9171a3d5c02c859b2885) (q (ReplayFast.packedGroup 6 0x16b4011c00b1e12008c0308f4d0422223c01180b90d9a01842e88e5f00be0c6400587ed1e1102e601181e7017207aa0f3c00b1e1201847a6821100be3d5413a87cc804741ac0058f09002635a46b38023042208741128f4d1e963d4c96e81ad060a0bf450c8125971a3d5a011c00b1e12008c7a68f4f1eee261c394806b001610547844023824a008c83585d1016e46247da800b1e12101c83580131ad2359c0f38f4b25ba06b43668a191eae0e2401e8baa824b41ac0058f09024a08667a682191c62079c7a5420ba3a207da0f3c00b0bf23c22092c0231ec2002c7848277080e079a011d06b00163c2405b827f018610542398f59246a1f94399812503ca2ebc01d8f4b1c62008c7a641e580163c24108821d1e9a38c47a54125a0d6002c78484731eb248d43f2873308ea3d7420a80231e9a170c033800b1e12004c6b48d67000600f401d8f571e964b740d68a1905ce0c2c3d5402380160794784400b816e0174835821b1ec20494011800b1ea209fc11f865b0185002e01181250b52086c7b0800b1ebe41ac02e80b7080219cc1058283018611cc1bb8f59042f1ff402dc3a31941008e09285a904363d840058f5f20d601740098d691ace02b40648f510802016c7a68023042e08847a58f53009648240d682fd006627441ce83ab07e23d649318a108047049410d8f6100b63d342e185c100163d7c0648f510ce610042d48f49016e35a46b380231e8a131446e87fd1002498c3d483f3109e12ec55d8f548047016c7a6800b1ebe03247a88673080204942d48f4900ba004c19d88dd0ffa20043fc92630f520fc41c483f3109e00341d18f571eaa477c7ac804d0046501219dc12501923d442d4800b1ebe2764200833b246e477c00683f0867719cc20088430e1617ea02dc00b1ebe03247a880af015a41ac1cd805a824b002c7af906b024a3d3419d80ad015e03241cd8f5100b7131402d433b80163d7c0928f4d0b5a086c7b0906b1e92017405b837504163d4413f820101863d64200847507463d741f891872559082e7a6906b00ba02dc105833b0185082e0058f5f041616b410d8f611e920a147a78f551eee46cc427437580163d7c334823f0ce63d4211fc21b27463d82092c21b1ec2002c7af906b00ba02dc14193bd1c4e3d3c00d8f4b047e030c03883f712020dd4334867302490dd67a4821b1ec211d47ae80791c26099c9658f50847f01e40058f5f01923d44133823f042e4dd210dc00b1ebe16ac7ad83751182002c7af84010cd641ac7a482050ffa200c93183f107e60e8c25e8f591eba11c410d864a86eb002c7af87051ea20324200866b0c7a41ac7a480b70b9246247ad82050ffa498c1f883f3074612f44158f5880b709a420085ad11ba1ff493192a112a5002e0058f4500b63d444ec8f5b03330ffc2608199001a4d6a0ccc3ff0725016e835819900b63d820cccf49016e08041ba405b96723d5c835805b09ee3d6c20484bb1e92002c7a28649073e157c26184ce80b72ce47ab8f49033219247ae805b1eb113de59c8f5700163d147ad84c11eb610247a4855d00163d1462385690c920e7c2af84c39eb211c410d400b816e130c7a88b39019241ac27b820100163d847ae84711eb6016c42a87911e9513de7a483758c923d62005c4c31ea241ac05b82011ec2149c2618f5116723d5c262800b09763d241fc839f07de1f8493187df0ffa14dc23f81990c8619144c78569119d0806239827f146d002e7a48f5b098a0ffc2618f5116723d5c1cf800b1eba15a425e88e107de48dc39682651115002e00980b702563d243248f5909863d441ba8f4d16723d5c06480810fd2016c2388389040228dc132800a898b3d242ae8f5a89873d244ec8f5b0aba04c47a9839703421dc43d291de872713042af438987f221921bbcf4908e611d47ac8f5d0c9221142ac88dd1ebd0cee7a68269105e3d8423984751eb23d7403d83a3108a2a6c93189d707dd0bfe7b084731eb211d47ae8845074601ec0d28013016e077c0d68f4b1e9e099c11f875723b62a6c2c48673260a498c6da83ef07e2184c54b84c50986131c1198f45067625d210cc0b7231201968ff8e311e9600ec17f8f53043201948f88f4f265222c450942ff85ce0c0c17f8f450c5a3d52174c26d1e9e01e456c829b9eb610148f683031e8a13049ad423b8aee16920f6c2830b7a3a8a009c7a503da004c7a28389019a4d4a0f6c01311c507ae05b838682a315442a64013802605447b0827f1ea20a0c7a681ed01be3d1c1428f551e9e0cfc1c481eb11ce0ba47a981311e121e640358f490e521cc41c887c50f520ddc14d41ed8412081c2dd8f0883d7037c7a38077071247da0a8c0df1e8e01dc1c4922d01be3d1c00981eb1ea209f47aa8f4f067e09ec7a681ab01820e24066802f24ee48fc11d81510c1e184427993491eb107ae06f8f47002620bc7a682811eaa01dc0f58f09005a038407181ed07263d4c1c591e08727037c7a38077071200b418181f90b521e6493441ed9ad2359c111821f1ebe3d4c18181f90b7e524a0f5c0df1e8e004c4178f4d05023d547a7833f01c20d4c03b8f49072207ac0988f5310462dea0f5cf551e920e444e740218b6607aa009c021016e004c7aa83931e9a037c7a3807707120e1c7a782e723ee239a0f5c845264100860138021016e07ac06180131eaa) (ReplayFast.packedGroup 6 0x215a458c395049522be08183d5096922ae0f881b68cc711d4331488f8d961234266488b8c7632c2432c56f26c5216e35a8d7c90af180c34148558762484a429cb07257226d41998ad490a3214468d86471a41214632086431a31213e68f8d270c7e3492422c33528f604048e545b58ae6191c2da484397fa03b44a7483d87a234ca290c521096120be29d856890573a4489b48238e3a4762105c31706320a04105481f8c621682400c429103e18523fbc14706891fb62b784f68fd30acc9a3423b8c5608ea3f1c2b110bd1f668e58a7502020d9a3e6c043077a1f6404447c5832615323d5c39912691ea63808a4e830b1c0c52841578f520a140ca8185070a055c2b591dc830b3c1c0c247a98a32147c8ee46758cea1bd23d2c5bd28fd1e862ea8d4a860311c4180479982be05940c7850a8f13398c825477f80ae25622e6c4530b991df60768f848eaf180c8f447318c061682396c4bd0e0b0fbc4fc84ec8cf30d941b78bda8ccb103c94794628cc3232c54888788ca717441bb85d28c9f0ee49ae464d81ba49d2324c2b324664bba322c0d902c118b6027809c8c4f06fc2f690ce84331bbc37982190c27351c17145fb8d6e4f3c5a786b08bf3189413084731d89170e2958d068b7700b400c81d68aaf18bc1ab8260844f1fdc11345378c6645ea29ac6dd1aa9145e32a945c8a0b19644c144f7877216321edc3db1ffd1316159833502020b82261c2b3066a338a0c1c35f03051056091837503e207cc1cd8393092e134a1cdc2b3066a338c53a8793070a1bcc9e34393866a0e6c1c944078afe17121cdc055009604ea1c9c03301ea510a1bbc5a10de229d21bac2b3066a473a19dc2fd03e210c4a0393d114310c0e1ad8d3486030e949a442ff9f120d2a179c6350d050ba6335866f225d0a6e3668316852f0aec65b423f8d421abc18b42238d663bba10ed2e30ae620f210dc48d184d08661e683df095e2b3a0fec6df0a2e07ee35b943683db0f3c7bc41eb8c7216920f3c35d1931079626e92b0824b06542a640b78c5e1892054c63b1cad024e356869f062901a622d92fe80cb014ca02401388b638b2005c013001604da02fc2b528f100d605681f48043156429b401381263d340348f5b006a00840058f0900be024c7a680650d961ca405480a7002635a46b384131af2246c7a58f5725ba06b41858a18812700d425d800b1e123d6c2098f4f04de47d2034c035024612ec01080ad00d216a40fd4069a46e002c6ef8f08806b00d402fc0210016032a01ac013016e04ac173800b1e12100c01a8f55061a0c047a68f53041a01ac3948987175a008405780ad00d100d60108013016e04ac17380af015a00d47a6805f00d316cc5258f6080bf04947a7403580163c2400980b702560c0c5148f52804300847a740238a020582010c0231e9a01e40058f0908064c4c01040238042002c78480131ad2359c0308023016609941418f611e9e01e4201870503ca3d7c7a581ad006a16a42df805f043e3d4c0348950806b002c7848021004609941418f611e9e100c0f28f4b0e0a3d7c01a8079022e3d5c01e8093043e0a6c7a941c38c6219fa049c00b249e3c2201ac02305063d840108f4f00f20994059800b1e120fdc0f28f4b01260fdc0058f0900be16a44de91ed035a01840058f09002600d401e80331eae0f1c1b381d905d21f9a02fc7051ebe19bc02f81c28127002c7848021004609947a783f703ca3d2c0d680b300c2004c6b48d670446087c7af8f5303ce024c2df806883cf002c20d41e580f200ec10a89bc822f166c304409380c2002c78480131ad2359c10a821f1e963d4c0d691ed060a01a602c859b115e2862011c0610042002c78480b700463d7c83582230ce6105406180930e0a3d8417f847508e607f47ae8f5905ce01ec0348f4506060c347a98eb91ea901a6263811728ce000c3f2873300d1024e7af85a900163c2420a80210e0a3d842398f59246a1f94399949c804700840058f09016e35a46b380230b5216f42df85b91ec209b4337805f0386085410f8f4b1ea6236421892090ca6193c7aa82fd0c1e1bf43588f5d11563d6423885050125070e0058f0900d200d4003803d007605247ab8f4b0fc6166c0d687a903ae08f414b405f80163c2439492370f41008e010828700163c2405b8e271e9600ec10a80690e621ea44e481f705fe3a8a010cf511e9e00847ac800b1e12100c0e180231ebe02dc02f8f4d215e09ec75181ed2312189c153860111a23d8202fc05f00163c2413788aa8043002c78484030386017c0118f5f002602dc04091891e9a00847a782a715d609f47b08f552652498c95083f31e1612ec17382f3120d049699492a11d5500860e180b7010246247a6800b1e12008c7af86771ec209dc010820d1ea6080c7a586791ad2359c7a7864d1eba049437a824d05ae075448a8e930b3611bc997412580163c247a7864d1eba017c22b81248387017c0118f5f00163c240608aeb054e3d8433481c31eb211c47ae864d1e9d070e0058f09246a498c3fe8f5b040a3d220d3d2dd04c101a6201806880bf008c7af8aeb1ec2017c2d98f4c8173080c0d3803b00d2070c3bf873080bf16a40118f5f1e9e02dc02f8f6104e601e413d8ea300163c243268f5d08e23d64965823d1d5a214202fc27b25ed008e0058f0920d6008c2d481e50432)))) (q (q (ReplayFast.packedGroup 6 0x107414c9263047a090414d80131f79044e0d69405057e07a4a2181390b320f441828d110d623a4c24e92fe80b7044c02d8b2f07ee0334173810f0ebe1f9406c82bf009606b44e185a907e6130477d8a5693873f5c473411380b62cbc17383f7035a0174a3781130dc21b7c0468c0d27da16a44e1411380ba06b4a37804b03d2044c69f80b31c4e16a403f805b165e0b9c1fb89c385361f848d5878325c2423214dc3f3291a13048b74113965e012c099805d035a044c02d82e70d461b34187829b03ee4ef405980bd04ca1a04745803306ce07641e18d3101fa2e146b089d71a8e350c0cc8b6716f5016e597811307ee274409689c306c6012c0f481ad00ba37ec55190391c6204cc2d486cd284a41049d0838d28de068482b805b0ee9270e02581e9035a01740968dfb208e2a8c81c93ed061e0c1c4e185a91ede295ca378a1920ae01fca4690130fc21ddc66c4a5781ba03d44d181d893a32cbc08983f7009607a40d6805d1a9604b46fd904708624fb418390410b520e5c6a980d901ba404c4d189d100ee0d9c830823d04da295a6a9d46f20ae353ea46902b24c621426a5c113072209ac096902b154601e49104b2f82260fdc0d6805d25ba07d454491ed025a3234132828302662e645979061154640e48158d498cde01e48c24b2f8d02350c6a38b2f072213048bb914705d619bc59d4d47833244aa6a1c19922b52cbe1c8838b9592301a089c1ad00ba42dc096813320424294260811325ba2a248f68c8d213a42ac5cc838b05d62cba089d0b7025a40842608133214a012c0f481ad00ba044c84281f727da4ef484e8b63215642ec340838b24b9044e1738e4d07ee16a436683f30fc246ac75a811320e2033403f8d3f94323a2c16a81d89a6f470465ac1ad0096510a5b8cffd200a3fd41358198908334dc5b8884121752dc68b091e5201632d485d8335145206b402592dd006a47b4887913124c20e44a158fc102e200fc120897090834584420812d20c121060d68841229a0e3417591770aba2dc43c14cb5a2c228a40d6804b196a01c401a80ad2382389a65ad1e5221e402c85d914d145234fc7e0942b196a49848f64d3f84e201e469dc1710ed134de51481ad151247049f64d35a3961bc42cf429b9c6204b414d4d31835a012c02e8c9f06ae481464d834b03b200bc2bc82bb0c722db401a4d03895a4662667d1d9120a1692230c461178932ae05b8473289127164e28d03199e1364655429587220a52696c62f0b0a1882694c19920fd34960b7836e9a030d5c42c42ff85fe0d4a67dccfb1a010186030803303ee07d424e89a29a2311cc9de8ebb093a274267bc49d01d12ece0d9893b97662c8a3d3c4bf25a10d260c68349245d0dbe3d3836f127516462b781bf0b2133c62c18585020531ee8e686da90cf1ad443349f9a5ce27e2551c55d20b525ee9e28fbd264a2a8c4bd808518f5338e2a99324806b00d40384ccb80ba0124a554cc581e605fa660c04d07d132de63784db19a524de01f824101a205bc49b4cb5a396368412a891699331ac416f80dd1431325615991cb0d6212b44ac485180f2099c54d484f90a2213a641c51d0d0611ac0638c268b4f18e430185a719ae3a2a283c5072316492c2594c478d461ab42e34c2788d6418c23248018916051c4004c0f8cee3a4a605c6f1256a17f4126868297bb11cc75d45918bb216425eac32d1e052bc60a38af0977f2bc43dfc7bf14a92ebe3e19280975b1f0c9424b9396262e4a5d5c5ff1e292e762398440972b1c1c3868b7491fb1c1c38688fc971b0e1413e929e95f332540768af88b4f169c2cf4b81805e00740854b7f8bda17dc5ea45a79986073c2d34b6d99ae4cd21a2c147090e0d123e1c6f30ad50d163e1834496c71b3c5b1429d853a19fa5b3c5d30c0e4eea5b1c4d3166708fc14088e0962b02cc9e18b3295832c543808ac101da2e6a575d07f0cde423a561cac3127603b45ce48a3967e1c0459e47a786de228a14ac2950f4e06821b7caeb06de253a5adcf21026240725abcb57025e04cc78c4b579f9604c478b4b37a36e2412599c6cf244e0622494c70127510dbe1b78928963f12346b84b158e0224e2583d3a91a4d2bc61b2834495d70da41b2893095b319cc335909e95ab1ab41054acfa22219bc89c4abb8d5a0afc99a49a7865e269a2a4c11d1e2509d613a827121a109665e2825889df13bc2a448f381c223ca3ccc7990a1d2ade35f86b916b52abe94e8c30952f14ac677410381ee040c019484d823621322dac6c10b69199601e866495231ad47ec4437886e302a52ac3271f05292e03c93188c3f18a430f498f805a263a012c6e1004907f631d81fc8e6318c439844078d96101a514c04b06cd0806040820082c748f40b14a1d8c662aba509c4bd1da928460b5946493f3145465a49d98c522e524ebc0751ee5275624690649393062c8f749bd8c024b524dac05d2879267e15f93d8932318c4969498f8032320a012c6e70049261e163899e9307144c68849758d6e4f824a9c6df1d3921ce314887292a31ae466541298d9e04a2483c5eb25352406a2881d491ef01548e448e783f207dc1738265155105e602983a508b60f92011c18f01b205e401148e38a12467a470c6a123cd2366318865b05951bb61ff86ec8a4b105c29248d1820a33b2467c1f71c6215ec2d048578c62) (q (ReplayFast.packedGroup 6 0x295c1c983c3089e085c23d43c39c8237bc27a8eec872735b46ba84f51b210d360d6805d20d607847458cc501520f4c039804b078e4f0c19d81d3019a0b9c2d483f7026610c467b834d25b2344c3dd8113116e0e4c56083690e02102a1c9c8b707262b0a089c113021d0e4e45b8af9028e229219dc33501ea04e20f0c05d0096105c83580a903fa170436682e70b5201cc03783f703d206b41b381d928860d6c16a83351d320e4c64c8317073a0f0c1d283a70dbe02ec4cc862d1732095492a8dcf1be637dc6e98d6d03c212f40b6896884ab10cc3af41fd8d9a06b48e085c506ce07642bf835b108902a60d6805d015251bc0fe40a9882e2a24025825506ce34c40d681f505064b7403980a883fb105c0d681f505060954544804b06ce34c403992dd0026012c20b868100ba32345cc8265018202f42d4906b015200cc1ce83c507ee0d4c0a889c50aa211fc074cca10ff902a602581d906b6105c7da80bd00ba323407a80e906761d8c31d825f08b602f407a833b0ec602a40fe920a867731dc6a0920a84ab01cc0d6841700ba32345cc81f50506099406080bd15124b742d4801307ee237c12a833b0cd605421b8c07900f6441219dd10b22e201e443a425591be105c1e9868117320cec4e2856908b2153c280856a82a3054447290b082a3054488d915504aa44020a8c15111ca44120a8c0792652384c32592631006523423f815122d90d4e339866b225a0cee339866b033240ea039c417002641ac0d6804b00ba3e1c096813100e60cec96e81f523da323405e80c105061a047da8353077616641e988df06e24abc08c84590a9a27142888ad9083a1b641c68f2d261e170a22cc5691c96153a20ecad9159e0e443359116877706b41b381d906b60b7a1b8c59907a63a4c9578371077630d43818c38877717cc3808c3686e327cc4df89f113c627bc4f289f509ba4efc320915c8677510c08d8e8a860b1b345cc8f13067608fa148ca4d133a0a444f942e983ea0a0c706427183d206b4a2181390b3216741e88abb1d160c1407386b10dba1b7c97f808c82ff10c409c408798424e3461a4073a0d606b4025805d0262037c745836703b20d6c8e582df03ea47b402dc2831f69004e02d804b035a021c1419209288606b404393bd0b52107422c83f700b6004c174807f00fa01cc7e69057207240ac8098f6f291a00fc120816f1fa61f72039c07d00fe06b49de85a91f0e04c40bf83bb06e2449c88f827100e50eee84b83bb21fe440c1c6888086e3099c03990b322860dc490e407380e621d2174c3c7010e0a0c90481ad277a170420e84590026012c0f4805d1d160ba47c380e3011a4f6a174d3bd0b520fdc82b8d4f2071095603d948d04ce1c8a0b3c4750a9d021e20e84590026016c02581e9035a017434080870b1607dc9f680b30182501ca21859907a63a4c74593ad0236416c82b903920c240ac308866f1a42333426e8ca6810f107422c83f700b6004c0d6804b00ba07d454491ed191a02cc05680bd0182501c7da89d1131e1bc4379825510da0d6c51488410136309c2cc8e8b255e021c2598681027215ac06f81670a1e25ec4e289c105d2338c2e14087a08244547d98ff921fe450c70b80df0cde2904120808684ab0fdc025805d03a6076411e82551d160c8482091151f6645347fc91431c2e037c520866f010d263e7da86810096017416f81d303b251742cc83c70b3a0f441e98e8b255e097c5c2898f0a9e360c1909115229a451c551c66f138927468f685a9035a07d4132813120ae239603d88758e46523222cc05b035a012c1d2887511ca07d48f680c111be0d9c0ec945d06b6110c22d845904bd237e1d288de91cb0e9402d81ad0096162c0fb80c12886237e1e88e93088521d61d2804b00ba06b4a02808103d20a0c2399209240e4f0c68883d11969107602d81ad009601740648e3125ba09ec55994430b1609441e383d1083a0186030847326951076025841d25ba016c0d6944301922acc11e8e310b161704127827b03d221d402e83f71c9a3fac7c690b3029e00fc5208086883b4b7402d804b035a510c1e883c701922acc11e8e310b1616a412783f700260ec429c86690cb63fa4221841d040a11fc956905b22e61544091811f0a9910761fb87fd0ff6498c39b948d11ca2e847dd429b8cde11fa009c05b07ee004c14d8a8923da16a420e90b709820fcc93193f91fde4ca47fe441d8ebe28943f2841d09820fca14dc2e700b60fdc0d6804b00ba0a6c0fb93ed277a02cc0609443078e0f447498e8b08860334087875f144a1f9420e84c128ce441c9949156883b4424994915a8537004c1fb85a905361d7c3f283f3098242da14dc58b0b820b9c02d804b03d206b402e92e128860a6c46f84c11df6053c846429b9b92053c7ee4061810211cc2208abb00c1053e1e3807f1d16039c9ed41138982478a009c3f700260b9c02d81ad0096107471385a90b16044ca2183c707a246a4334865b2812110c0a784f52009053e0a791ad0535270e19a813882270fdc009841d1c4e162c2d482e7021a016c025805d196a0f1c1e8813908622dc40a7875f0fca0a6c08984730dbe11022c5c05b1a6d10761fb801305ce016c132828104f62dc40cc80cf2212162c8ad4013835a4b740fa8a8923da02b413282830b52351c0cc910922b645dc03c83910cde) (ReplayFast.packedGroup 6 0x14949b381510cde446c89484c707150bd617a839307820dbc2258b851a250bd61c590a7125a3fec843816b12d50096025802500de0bd4704441d89820f06263908b22ea44a403b85ae8727131c2609158871f1c244f842eb85d60e3c59d870916790e2e4948ba680b713045d94025802606b4025819b004a0acc02d81f486f30e4c5ad4229909e2544114870906f2191c5848c2f0f7a2f021bccb0d195a293c6688bc90bc2137463d42298e1230a468e8bbb0f7a2c0a0f0c169170905563668352815302a40a1c013083102a60d680a923da07dc05e80c10286154411481550d9e15340f0901f0aba416214ac1030969055611481430aa206b405481f7018202f405993ed23da012c0f4805d06a607642cb8155052a36041dd854a852b154406080bd16c615320aac1ad009602a48f693ed04520d4c0ec860302864214267829503c205544968391203d0d4e1598335062d0a560d693bd27da421414a86071d260d4c4278c07187214b482f435389c20e2a14ad05d208a416481a866f0dfa30da114c1430aa206b405491ed009604b4a2186030e1d077e2458bee828706b405481f7018202f405991ed009607a402e83532886165c301814306220c2c09183bb0a9e15a43874143815247b402581ad06a6510c301858703ee099417393bd27da42142e8801307ee06e40ef8063078204e44e1831f03a608f421b84330286117420e4143852a068411487790f16050c3d78b9f06f22a7c380939e88bb52443eb4437a06a3f1c8139033008a01e41cf84a323be1f42219c391209210743e9829a878302a48f6804b035a0d4ca2193bd0b0e421400983f720323f1480e9023203601141cf84a305361f4c1e0441d9f9241148218045073e3b4a1c6c02f14a50d4e0d680a903ee09948f682e7277a4fb484283f7025a04cc1a990192046352480b435386a610741c68391205d107681e839720610d4e1a9903120923524814435383421de43b8877b0286477c401837900f2230423f86432059078629383530aaa13920aad0190aba40d2054c1ad009607a4009806f0b7e0bd42ff85b90b7a0d9c0ec81e102aa07cc054870e86e302040bf884481d306b402585ff03b207cc1b3835b00de0bd48d4825e81530acc1ad823d07ee15a48c186b101d20944961945d2326235c03080a9190a45f2074c35b01d201f40c1d4510ad503a68c185511d3216a402e8845073a05fca1f8b8500c203a423c415583c2012c2ff8367035a07642de85b900de0bd42df85a9002607a402e92dd03ea2a2490280b3017a030413283c30866055407a80fd05aa13540af839d03060eec06e837087771b7c20e418387ee149c2b4818308ba10dc1a9c5592039055602e804b035a004c2ff81d903ea02cc21981e10786099406080bd06ce16f4a2e8a89240a4b742dc806f05ea16fc2d481e900c60d4c2938463077615a40c1815506de11746f98b57203a1ac40b5833b0f2e40420aac5270ad248141fb804b00ba14940aa936708ba417481a866f02a1118e168813888bb154c2318c55174e13746834437886e40c481a903320761bf458e443788ba417480a900d20a10d4e02e804b035a004c2ff81d903ea02cc1a98433892651da1a9c05d009606b40f081f501660f0c06080bd086603742198551035a07d406080bd01662a2402585ff03b2481496e81e1058e16f42dc85bf0b520fdc0f4805d0dbe144c1a9833b0d6217ec917839d086e2e1424d8f672062403c6928fc6893711747e78f71202a24dc816445d81d20a6a219c05d009606b40f081f501660f0c06080bd25ba17fc0ec85bd0b7201bc17a85bf03d20dc436f813905a21076358833b893a0cea1e1cb99092e49aa1b8c54720b240dc551905e86a706b40fa80b3009617fc0ec81e106ce16e42df81e900ba05520c1d031208a2a8c82441558a321b7c09c818305a20554358833b893600ca0f0c1ad009617fc0ec83670b7a16e42df801303d201740968131288611a41dd92dd03ea0be435780e1279e517405e80c102564d1426681e1067614949b384ff0a12060a19dc6a9170a11742d8427184e22d944e38333166909c61388a3b064e308a138c32b065227aa0f0d4512549066e02581d90aea25da0bfc3ab246502a6386870917cd01ce01780e70bf50186731878908a63daa012c3bb05be1bc47364013835a017420b801320d600948f693bd210a1a042e98e8b009616640f493ed03ee03041e983d111be099405e807300c202a206ec54f0ad102a6a0393ad082e1a0405480dd08b21c3a054c353082e1a041fb804b1386074c0548b8528a22422054c23d0306147c4e2837102a216ac896915d21720e4414c406181b209c2012c073082e41ac1fb81ad0096017405481f303fa07841e3859d07a23a2c030833b03a600941278b85128603cc0cd817f04e1066e0798169019a0174025906b03fa07cc17385a902fe1a0c0cd4393872241120cdc66307261d943ba819b0786044c84a90a7147e41b21e1d01910a2405a1c9d263144a52341f9810f20a612f482a419b833a15640cd88cb21690d36487832d1299085e9d28b0a829f2b8c5f44025809606b402e8417002641ac05481fd03c217040f480250ce2085a012c14f0dca009405d421780ba012c0d680a9082e41ac0fe81f303c216741e383d100c24f0c74582e70b5201cc1fb834d0272))) (q (ReplayFast.packedGroup 6 0x4c01280cd014e02bc05581e900ea018408682e700ba0e4c8568aa723be2aa42638771019e459480081330a9a44f42a88397034101861c480610fba161c39b8367047a2c8a066cfa9224601d4449402580260174025800d00e202b471380a7035a00d40fe879101d240d402e804b001a01c40568e27014e06b401a81fd00260092030c45300860fe41cf838912160efa012c0e90096003403880ad1c4e16e40d680350d9a029c75381e900c637cc7b6905d203a01d433780f30266332c81f8397021e0c1c06683a908ce0184012904c821f05540e9823d053103ce0d694430272166c909843106f241341fc8bd681d3012c0068071015a389c2dc81ad006a1b3405780ab014e1e4475381e900ba3e1c09681310616048c08c94430776166c909854f0ad203a40898143021e03cc7df41438ad203cc80341138ad203cc85c410f80ea05c4087915d0ed24522087c56901e719bc5eb8c1907f2386a074d0991f52446c7f9911300ea34ea066c1ad0096003401a8071015a389c36681e91f0e10c418380e9027102a61dd86b105a201de24984df00e74dec2b4401380ba012c0068071015a389c05381ad006a004c0fe402587f22f32009c00d0f22004c012827304da43d2012d12d04ce442a009c04b001a01c40568e27035a00d42d4879100260094039902d04ce40ea039c04b001a01c40568e270b7206b401a86cd015e02ac053879103d201747c3830b024611141dd86b10a9e124c02dc56909bd0096006879104f209cc13690271f0e43ca009c2e7098204543af87e507fe0fca006c04b03d206b402e83f7002602a408680250266050c00682651c4e48242d485bf0bfe16e42de82e706ce076407a80fd05aa0554079805b00fa093c5c284d50426112c1ce817f00e6130459583f080e703343f0926323561ff49708aeb08f5016e02e804b035a07a40128133028600341328e27241216fc2dc85bd0bfe076407a80fd05aa02a4086815501e60fdc1b3823d05ce16a40098073021e016c8b48fbf1276033202dc0772112016c7bf410f84e62c8483b92e10ebe1f9406640f3a41e118c39e40cd871252348b1407781a6044a039c00d04ca389c90481ad0096050c2ff81d9004a0b6c2de801300ba0dc437186e508de043a006c0a900e60fdc263800c80e700940548013035a01cc22580cd03c242148f681f727da01da006d35b001a157a03bc133021a2d8c06080bd01660b9c31e83f7009606e402e807704a205a407e80ff01e6074c0ec88470c720d7c2d3825f02ee39646948255086608a212ad06d2106487483b425185ce01dc025805d170a09444eb8d2923be19bc3fc847f0aa2153483782052115094606c82971ac200cc6ac9205170107860a186011c1101de03b9252821f00940d6804b028617fc0ec80fd170a0b6c16a83670b7216fc05483f703d2017404080e909aa0eec36e80bb24764d0c9b3825525b903a604086b10756332a066c0730896050c01280a90026012c0d680cd0bfe16f40ec80fd170a06648b484531f7d0336039844b004a04cc0548013035a4fb49de819922ba452485c910b22d201e4229876903c23efa039c073019a050c01281330152043402581e9035a01743d281f5151247b405980bd018216fc2ff86010b720f0c0ec82d50776153c8af82eb2295033603980e90286009409980a9009606b402e82e704a207dc9f693bd017a043c0cc915d229242e4885807915522dec3b480cd01a60ce40b4815f211d0a5e14b82ff11350ba603c807720f9094608683f7035a16a42ff85bd03b20b6c0aa821306e223940cc9170821f066489640e9828601bc71892dd04f61804152824f04a203a2039c143004a04cc0548013009606b402e810f0b7e17fc30085b903b214e40394255873a0b9c2d4847702fe095492a407385b60b5408683f703d206b422e81f5151202cc05e80c1240a0f0c1dd854f00e61074174445d81fa16a431e810d05ce055410986b106e2118c22e83f3291a0e24260916288c701fc8bc83bb0c8911763f0926323561ff497088e91a51043e31e8143035a012c842810f0c060d9c31a867e85d316bc174441d80f201dc83c410f804a04cc8f680a9021a050c0d681f716c62ccc06080bd01664fb4842863d00260fdc02586071d26213c087841d0ad2153c284845d1a5201dc06988e688bb16bc337807900ee230c448833320e910762a682e90b5e19bc03c88c31e5a43f2174c1992251043e099810d284a0b9c31e83f700ba0ebc01980cd01b2396422c810f0a9a11743af841d125a1f945d1866f05d244a222ec84f0e1233ea21bc0b1191e0e12219c84f10a649644d486470c82137466343938d9e134c78986a70d5e0b42012c013083206b401291ed0096510c3018e0885d351a4892415188522f92012c025035a004c0a8819b07260ba401281ad002605440cd8431015204340aa43c1851a0a4c55a4393866a4b7217ac6bd156d022e22784792592022a039c3bb00e5054602581ad0bfe510c0a842d1a3362e0a0a8c025035a012c2ff81d905a216e42df8431015207a402e81f5150a481405980c104ca0eec039819902a101ce039889a82a316f42df802508622a140d681f50182017402580a9021a02cc1e181e90bfe076416885b90776153c2b4826525ba0d9ca2e92050b520544847917500ee38820a8c3f705ea) (q (ReplayFast.packedGroup 6 0x1a462c086ab0afe040c259467d815e34f22cec25b0b3a097a33cc6ab0b8919c6319867a8cc72dfc506464d8dde19f2324c9d507ca2c7a321c65b0b9117d62fa85ed0bca1ea2320c53b1541186e091906b0ba22e64355927315be150c2a081f3018601bc21040f981f200ca308c5130ad517ee1e281028beb1c24975437186b60acca20833506e20b7224ec3572895125e24b849c8be3178c9c245e78e022d1c1958a028bc71c043868bda8b7f04146a042ed8a3a0bb22dcc5b9165216e433c8b768b732e4c1b28b13168d16c6158834784620d1a2d3c25f2346167602881d88b3308c430d425584aa315a1a3c4290916051c1a384fc8b23051c65f458b820a3dea2b0c561089e11347d64561a276114c7d7455f87561ac22a3c5230ad514e60b086450b76017a296c0c70141039e72285908123039c048439381ce0e4a1ddc0e707750cee073833a85a3039c168429581ce0a521e1c0e7078514960738cf08a43039c47b410381ce040a28cc0e70b4d14460738b148a0b039c426450181ce2db227fc0e7108913d607387aa882b039c20a44e581ce193226ac0e716a9127607393728433039c10c449b81ce1922249c0e70a090196073806488f7039c50c418981ce062223bc0e71801119e07393da88c7039c661445d81ce495a219c0e719351076073947a87e7039ca0243f181ce1fa21e4c0e7279d0efe07393c28757039c985439f81ce322a1ccc0e71d150e5e0738cb28713039c4cc437981ce46721b8c0e709a90d9e07391808187039c061403381ce00ca1a0c0e709250c160738c8c81d31adc07442ffa67620c2176c63b03f50bae0fe9448857f0284063867e853329ec9c84297828e2efa01ac861037a0a3401a883884e717b42ea89fc84ab17844fd41518ae210a424383b902a24ac4348880b068220ea128c42517c9092e016935e848f03b4667800a84534afc05b421581463a14028823a83fb039c1cc41e98c66464a0f0c3c90a41041e08381e70d5e41ea0cdc287010a092a0aac63d2239052e2ec8ef28287144c29a411381a6044a08cc4f30881044e279814c81cf23f4073410f8c6a07ea073c0e71191043626e91b881e7085479440e986aa14da073c7011189033606680e71a1617bc63040e78bc6176462d40cd940228ec2eb8a4281531ab435186a90d5e172c9a88fb481231ad49d084ad11ed01de2bd81ad0b410186024807080bb05b40a5405b9f6605c485240358f3e091a012c02513fe468462c85f7147100960128c6b293e2932012c5e7234217a450040138e02247a006c1ad0096003401a8071015a389c36680af0156029c3c881e900ba004c2e09207004a0acc74c83bb0d621e5c02d806106aa46c2030c04b00e22a040aa405b80ba012c0d681e9001a1e4403880af0026481c0538035015a389c2e0802505660b4436683bb066a16f40968afb1a6a510a012c04b035a003403880ad1c4e004c3c881d90b7a066c2ce81d31d4e0094048805b17ae1c245ec405b8e1a1c44635402580b6017402581ad03d2003401a8071014e02b471380130b821e44057920703b216f40cd80770d9a01842ce81d3047a00941738ea702660bf450c86b11556039c57f8d13012202a4066890d0bee2622066c5f50be2243a054d05b216e3ef45d4900480b7017402581ad03d2003401a8071014e02b471380130b821e44057920703b216f40cd80770d9a018402d82bb0752332c09c4077879a4eba02dc1ad001a1e440258071015a389c00985bd033601740f48035014e1b342e080af240e018402d80eb0271016e02d805d009606b40f4800d006a01c405380ad1c4e1b3400985c10f2202bc90385bd033601840128ea702721004665905b216e451c7de83a905da0c1c8ad405b835a00343c8804b00e202b471380130b7a066c02e81e9006a029c36685c1015e481c030802500b60c1c182807680b701741d48a190d62332c073805a80ef012c03b81d28123302c12f4077857e012c0388a8105ce02bc05587911d4e046409c91d902d201dc2a8854d08024c9203bc23d0802416c85b8fbd00ee4c3202dc4011fb900960068791009601c40578013240e02b471385c10b7a06b401a86cd014e07a402e805b03a607640cd859d00c20e4c012833b07764f6c17e82bf285204e4482943909bd01de0018970804b017402581ad03d2003401a8071014e02b471386cd002617043c880af240e16f402d819b00c20e4c0ec859d03a602ac01282fd05764f0c15f81392852476404884de80c30c2c09183bb15f5016e36680a700ba0acc054402580ee1ac2009c1ad0096003401a8071015a389c36685a9015e02ac05387911d4e07a402e81fd0b72004c066802500b60e4c1ff819901d20184819901b1ed219bc03a82051c261fe48278a270a9e410c18383ba80c30ffc1c4806124c63d9c7b287fd0aba0a6a074cf7100c2414202dc04b001a3a9c0d680350f2201c40568e270d9a16e406680af0156029c0f4805d025a0c2c08d8123077600cc2a78ed100b50096025800d1d4e06b401a879100e202b471386cd00ba029c0fe85b9004a03360f481ad0b360d9c0ec9443176a0d6c91d8c94804b004c025800d00e202b471385a90f223a9c066802501d20fe41c492630ffa3efc7c58561053503a6012800d1d4e3eda012c1ad001a3a9c02580350f2201c40568e270b52) (ReplayFast.packedGroup 6 0x56600980fb02b2174418580c10c6a196c3218681163607d420681a682b3004c31a85d102b233e2137c51906b60c120acc0130db241ac2e88cd701f6056431a94a724264ad44d08337076206e494282f30cf61f0c2b483970f96063c0c9883f069e1c04143826f174e137462a426fa1b640f487b826f0331056624c8013175a178483581590a320c160e6867d01ea0b8a0acc5e1002603ec5d684990c9a1adc83585d101520c140ac8b990186047432e84d5255d0c1635b80a9060a071417192f905b912660098bad0c6a178407d906b0ba2126428c80190d3633e2275c4eb0d251a6e66b886724c21f2c6ce45818d3602a224cc013175a03ec19b864d0ba216040ac812109320c14267801b021645fa2c0c63520d617441cb80c30cba4abc2c0859c82a7054c5fb467d8d5a0adc15c85d5873234ca009c5d1002617541f586310fc91756009864c8b8319f42ea85ed13d91646243859089df35945be84ce87ab0b7c1e3c3d5078a0f221bdcf2314fd004e0098211a6fe4a120c8c1950322133a0acc6cb06f5004e07d906b0db2004c2e085e124260f5c1e383c90c624ad40e487d111b208441aa91b102ba05642a786968423178436c926120d61c0407d8013256a07249098e8511b218c42e886830f3e3a5c99b8a370e1a1cf45108307171629fc1188f1104223e62255d3df13ea0cac59f4395828e313a1b2c0fb09de12ac2f686bd072a0d944e644ab81f61e542f684ee872b27742f68bb686530cac19489ce850f1fa491541d38e1a066e3808b3e802717842e886d9288e498490992b507620f5c0dc81d3035a219c07d819b23ae0a1c19580130e02296a009c0130e022a3a009c013055a12aa143c70114c5066e31885d1109a1b5419587010da6066c4928ae515da2bd4341808523720a1c458880a83372f843d887b3072a20340cd8967237225ba0cdc77d18e6066c34146d581f61c0436a86d316a624c43be8abe90cf1b2c76d484d8e021b54369891113761df450b484587520fa22ccc2b10b312106983845489571b4c255478b8f16096a255c0ed095520ee082805e8f2f17d46a045f78c76219a2f0c73d0bee178a2e0d2b50392484c83585750d66174436585e10b821e5c1c094070d62126423d47978dc24ad490980590aea1acc36587968fe31c1c62547e9a4fa1df496c47d78a6e4a023ccc5130f311e7e96e88db03e91e5e1d4845c8ce30d5c31a86e10856096c12f869b1ec64aca2f0c6b70ba202a218bc3cb1881038e07183168bbf12643cf45cb8676142a07dc0fb1c0914062bc857b01f10dde31c850082770cd41bb40fb861603ec2e8813b0d9a4ad43d587d686bb0d749ce430b8e021c8c2f08e0e860f1c34908924882c70d0408191c482774a146c680fb27024a142e8816308d6177c07d86310ba2348c9098575294e2cdc3cb8d4d07d603ec2e891c1256a1b3476d800d0d6641ac14f813b060e0e246e186e50acd04ee3668edb011a268c17e830b027511ae31886b30ce23cdc28e846b0b9611cc67c91e9049a14d22e5d19723aa094c29b446b8ce21acc90992b50cb6302c1e5853708d62d3a0b1c0fb27024a142ef86b320d617443669213256a01642e5802f07960e9c1d289151d0a4aac76d849b001a023452381628b97484c95a80590aea1b3431886b320d617442e58797077e07c43388f3719060eec32a865b24f62ee23f2d2cb19f11f5e2e884208fa74ef431047d1a0d617441cc84630b3d1f1632b8eba8f7b07dc9de92f48f57003476d47a9a54625823cfc6cf28611e5e3188ef712fe16823c5d2b304bd177e38085df18c511ae31886e10dca4d2c5c683eb08d6093c99b47898ae644723bcc70d2451108e742942b084503a637080e88ed31c0461645fb9a8217ec6ac47658a261bd23b1d06b0ba218d41cb86828d231fc44d8467d983e17844f54663806200740eb427384e6198a07dc0fb0c9b193438086628cf3463423885f48cc728f42f08d0c8c9b1c04139c5d50bda291212ac90704e6241c12a45f5891e14542e3c79901b2143a2e0c65b0b891536355850a8a0b02ac9a6441f8d6a1ac437284b2863b1ad436f848f0d6103ee07d86630bea529418e8763032a19e40ca867d083d119e0528162883f1744835841f0d0226f435a86cd0c86171c51b86ab0b0215fc21188af0a0a040c09b441f8d9a41ac2e881f304fa171c3268690863b198c07d85f5294a41ac2e88763063a196c2a681931b1a513c20f854503e217041a086df08cd0c762e8831d03e61a0433e80ab19e919f62e881f30cfa153220fc06d07aa107a3b1c5690c35119e35a906b0ba2106495383c508cd19e632d854c8c373054386870b0bda27a207dc61b0d2e17d433180fb0cf2196c2a69281015617443e1937f0ad6106421086ef08c2003434189d3266d19e62fa861b03e6174433e85f50cc603ec30d81f30d2e17442a680ab1a79186e34b861b032a17442fa86630c8603ec2a6461b8ba217d433186430d2e03ec2a68193289d15362a686110a9d0c763218c47063a2b9c2b543c3924e0c5207dc6cd20d61744091861b24e62e647898499092a19e456f91dd14b207c426183c300da4edc20f80fb12090c7636687c50639135626a835b03960b8c02789d28e7b1c04391c70d13e91bf62148bde8db31c0438686bd93ea17b461246638e1a198a07cc10901f1))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa474986088b1b100c79c4185830a29322b6c6210c4602040fe40f381e63ba47928209218903ce86c80f3217d15962cd86ec8a7752842b5421f94061c04500420da17a3e6c12190d0840f4fcc10f8207041a3cc210fcf29043e4362287d37107cd12e68e184b88a030fe43ad44f9880213be2018f3a89bb281c2148a2a8973317c63644b388060fe479a44a781824a32241d0e70b5a453221bc3b726ae3192194cc5d18d10c1e3808a08860b123c34d83a50a1d04360e9810d14410c0e03e826084df20847f380eb0762184a086c10d287e4a120f6d43f25010436702870d021a4a140f6826f26fe20bc15486bf00261c04253922b25260c1c5f58487085212ac1818bdb09d20ecc39243038c62180c34184231f764b2c9b341ed9c0a1c340869285042210dc13786bf00260c0c0f687012456312456d9293060e4b645f582ad1c6e121c21487b10f5a1fcc390845510aa509a0f6c10d250a09bc1088437163e3a1497f870125260c1c5f58c49085207b2181c70118921a4a137c70d04dd08d631a823484df3824086928500260c0c194848326fe0734182863928061c0413792b5268230b40fc922b17d64a4c39e85e303c610a427490ee89073824009810d250a0c0c19487010d7e4e0421b89a124562b6c924884325260ab471b84870f5a1ecc390880d284e215425443298906382438083290c86129e380922b184a49245f59293145e0ee42438429106220dc32791bd0fea251490f449989d20a62241c70115b63094a57873c886f144c593853b25ce13ba194c51f0aca48ac6128beb0a4e14ec3939292860b144c29d83050f2613ba182c5130a7613bc267812f00bd0c0e942810d163e3824963882f0c6a525c28d86b5175e216c160d2fb04e30e0404641ed866e3eba086c70d021907a67538b3904c5054e07f83571bda0b04081410d9c0a1c0425587010fa24a140a981ed04e21c6410886bf00261b6c0868c0910d6212c40387010c621afc91584852372129c1d880eb2426178c181830501d207a450e927b084a19fc31e86150c3215cc53c430590d6201c99683ed17c50c0e31885a500be15b43f18b8a821b073495a8c09039a21ac40387a9021a129c1d880eb060607aa138c6310c0609bc3418e97054207d62b4861126f507b61908153250a084400986bf066e36340f687190db621ac43787af100e20d413881f517d909c691591b90762484c1388e370c9a2b120f6c70103da077e0ef922a84e3240c2da894883eb1e7c56541ed8c06451a0a9c15303971c0425541538ef207b40e586bf002615c4384815317f2301436c848509ba21ac43487e303ea10da0a9c211250a072c0f681530e021afc009922b060a15c4419858d11aa13dc53483b10bc609c45ef84dd0a01054e38486bf00260d6c0a98bf9180a1b6426e849882a71c0435f80132456054c182c86b0db6077e26e8c0882a7190c0ef835b0ae2004c419885f11aa0aac0dc815305c509c63199193122e106a0a9c0eb1036201c009864303be50fc2b4852702a6193c35e41df97fe077a0f6c1cb250a1afc009851b020a12cc25c8483076207b418282b10f9609c2182c31f0f8e0ca20f6c779020a1afc28d84b90e020ec400988b5106220b48de886f0db64e6c08285bf03da146c2598483258e149c94983050dfa13e2182d29311722faa0e5c3210fa208440e58ad1128e2fcc41f80ed0f66203418241cb8fa2004c93e8571055a3a040df89e30396279241fcad1128e38dc5f947e986ae0b023e8cd8d25091f2e2b8897c86071ab418147a9979e0fb45fa426f9cf209ba3cfce3712810b0616091b1085619121cfc31706ce0e7a3bec63903f51b6636d84dd15911b5631b8f0d27651af62538bde8d37123c67e918c8d271c0493e877923fa29fa344c1bf1d3519e616486890db519761e482dc8b6b078c2da894e8cb70f341e4464d87da2b4a321c6df0a26043a313c2092221140628081bd14e60a64538450193c60a644f043d98e022faa1aec6b706b9095667283d90a0230fa07cc6af01f1033612a80cc813306b404c439f862e0e7a054c603015117ee45485fa84530d5c114461b8a8615a22fcc3a71a050c5e2bc83168bc30c2447945af8bf2188220ac6cb08291176370845c8a330cc4313421d8c8e087224dc6b7093509b613685ae88ef01f423b44e784f6233a04cc01b0131138e3178b0484ef09dc90c4433a62e10ca270c701060d13563d484e709c2257a24cc86b10d210de2b8848528a64a6220ec63510b510362fa8443017e358433c43db87520f1e02b83e883cf4ad470441878d620ea42569434820f061c08383c703cd0d960598436864b0c9462584dd18890c9627184e919210c2e0dc82d9252a165207cc2b701f20f6c1e441df83be2fb2182cc03094e2fca154c10511dd004e0098e04850f093c15441f586aa2e1a0e5c4dd090a0c920acc13f01ae04f2009c013061502a61e9932a80271784009815903ea0d6c05481c5039641ac1438341083a0f14a3b4287802641ac0fa85e102b20d6c0548635288a072c0e2834105b2471430d40a98d6a03ec2e880a9020a0b8a0facbad01f6004c143838102b218d42f0944506ca268419b8ebf03e90a1e00985e106ae1b840ac8635288a07d642d861a834f20842538cb882b308440098159015602bc3b14159861605642f092610db1) (q (ReplayFast.packedGroup 6 0x4a045f58a7f030a18a41548bfd0772399c418883710521fd496f84250c46276431e8865185901de3868701006a0e04086873d03a61384704821523d24ad43ab84b9185a2f6c0f18f9d00ee1d947d1418584e617b42f98fe91a29004e2e891e9002501de082821911a100d60c281cb006a01dc1ed879f0e0e0a4425a8c22806b06140e580351c1219f495a81f98e0e1eb447387b28397061401a86af1316321c55c80850396345c1a181f9195e0ee4148c38109023e5474290cc83f3041461c91c52505072e0c28035056e1ab44c58c87157202145288b750702120461c87111a4e18c495a85a503f2347c74281e31f3906160e580770522061215cc6290caa25720c2c70105ea09cc255877924561c340ef818480ef00d4357810500ed072e01a839505720adc086823b23d20e642e881cb07621c0417a83250db621ac40385e324561c348dd8c088a5b506486343958baa043201ac03501ea0e5201ac035072a52a429683810902079c2d883db0f3e3e522d8c98b190e2ae41a180851f2914b61488034893712ac5bc872287b70d0c38389f30d9229f21a1cd1726fa2ae2148c10d1fd238220c2c29917d501de8e29280806b1adc36881850dbe0e54148807707b60d0c1c087a5021a00d424085b124560d1c1dc90cd0e0e06f455c4343830a0d0c70443478e0e29421a1c6b7250208ce3e181428407434c86082031e5501de3688185072a0a4435b838100ee04342408233268204043e040778da206141ca86b700ee040424d42918dbe1adc084831d03fa17d2119c2a30cbe0a3c4279120830b06141ca86d10d6e0d0c704810104661b740fe8290868704141ca4185872a1b4435b81050fc604340c288d70a5a18c49a08903280607e41a3834310ae180c3f247e38dba1f8a1cac7f7250108ce08687a524562d0c296823307291fde3e182e2893f0a3487942918d62127c3b78934851f0a3c14847e38c5615dc462449b88c606dc1dd433b8676126a0dac1b508c602cc0fb47c188c60eea3dfcb9708522ec2013c0270056127a01aca8b18fe32045038be9006a2e5a1e0c0ab26290a3e1e08c3507820a3a3dccc7d19b610a468746c9837a308a31fc0f5020200ca2eec42b02c114e615a83552362212c29c459197d230c42148c10850f0144143429d890e0a721e3c3c710fe0b8a14ec3b912f90a3e1478a7c852f18d414e423384662dac592892f16962d742ec8147267228ba119c5710d9208cc2c882b1052e206461587c111b516465de8ba51762176469c84bd0e4d0a5e15885730fc620643dc881d14aa30442c8894c84672e5c4ad8c7f17d20a5c63a4185821a1b245a18185072a18fc2b9823316b22c944978b73169620045ae42338ae6237c1588233103217743df463f919e346a119c1e30ae608cc40c863f0f7f1f043fb4185821a0612364c6c916b21b145b546c98d8e1b2466445d597e2196c11d459981ea16622d8cc2313e616c45fd45998392166203bc62b03f212e403b4395821a2dbc6188395130916c62d88a7c8a5b14b44ce45b1967a30ac6038b8905621b1c2b7924310c1166623185d48a5b28ac524890f1446272c4ed85b1140d0e564838bc2868f25cc4ad896d12722604497898526f210a436285988687240c14688f70a5a0e54158890706861efc1a34395968a2d2c5ac8b5d16de0ecc26d8394920f339c14b8d188a5b2ef45928bb1172e2f0c0f18429010a435c2968fa0920726745308aad14da247414b8a9c91fb25e44b284d912d923de6498b51194a285414b8b9a91e716ec2b645998ae61662473c3ed180d2396a088c6e918b23142d248df97121c445e347f793122f1c5838b730fee33aa1e4c6370d5a0f241ee85a48d43050c94044b5a71648aa1eac48d19da12d437983d48b8f1a84351869f05ba1bc437985a50b8e36fc1f94347868e2ef246dcbbd130233845788b6a868f26046648ce118fe0d1c55645f5881a1dbc2fa400b9eea342400548d9877249ba46bca7d129a2cf45f48c07171230442d88c30919f1c4461548018c7e2002272c56f09ed134601984e501ae1342464c4e3009e155a462c3a91fa9230e380870d27352306380870d252628842148bea89fb122c27e409386ca024a45cc4930c4122de37685e2916300cc21f84f4914b51c48e5489b8772269227ec14709f9224658f922a91034a443cb487590b64a02436d1b110961912433c4031e3d217e5c582b1167d13de1dc927109ed008e01191b090ab44642518ff0909b0d2c1c3884b869606348d8465b87be196a1c5c5b907160fb4275483f87fe453a410c0cb01851fce06092968f97160c49a47b398561c1c68f47ad8e024e0a392caef04b51c6638c872519451ea63bc8a928f4b0434549479fa5b21c1c53e808517d11d9624084e90eb73154596836906da2c5a392c3b3076e31f238cc3b5076e31c237ec899046222ca36cc6df0ec9193e2018f3e8b870fcc49a452b890e193a21cc43914b9143661e850c8a5314ac2e18a970a52334a35ecea705ca098c024918e8d370d9ca1486ef281d1a4e349841308123cba349d2f11e61137626e8a488a1f0164287464d87f2100c79e461992ae1c044aa4497a4a2125c01946158dba15f45484613a5fe023491e8a95256516b63d2867e8b1b0ffc2c644b98f4a3a4a194c4b9065116ae2d685ab21cd16fe1fc90ea8b6b) (ReplayFast.packedGroup 6 0xbc0b042f588d20ad443642ad8e1a2684380803503723f440ea810d03a6382415685170f4230b200ad3f505ea00540a142f58622138c356801d03dd00d600980350ef102a6054826082e714bc0b9403585ea00d41ec8333060d00d6942870105ea00d4195858b24b10cae386870105ea0c7c01a80fb24b229d4192922b181227d41ad83b903ca50ec53f432589860e6c140837486470ee425442f585ea0c7638683d88623155c2718351289a4fd41058019031a0584a508cab0a7a10f42a64305810a3a2217ac2f5006a1c34380873d066a09cc262835b0146138453f81bd1f250bd60cd803501f61c0493f870d2456210c1dc89f5037e3e020cdcd8d250100d639e80350656074a01ac70d07b21c340cd873d0bda1c0401a82c7037e0ab417a833721961e843d8882d0b2a0ed42f1829d9c12180461640358e7a17b4380894f03361afc08686dd15b6233470492810c520c145ed82b9185a15bc188803510be0d6c321885b18260a745fe43118d6e0ad41aa805f0a6a008e0118568860b043431485ed0dba0fdc1da830506b6216c24c8bfc860b23340099211006a29fc02f883b037a52a41f08f96810f1c3408685c1010e0ae44ef42fb970a2f1420d42f78bb2219217ac3230d110ade2c1843883c312440f0426f815619c20a7c4170f55035606a814e843b1b0410e420b818e11da0f7c0b7195611020dbc3b90b29024e34081811d95004e0498012830f0fcc2e54127824e082a009c211002505764f6833115a503564d38ac680270adc00940b981720ccc19788848173227c19888868153013c39240139c12004c06a80a9017252944614013a5021c0417a80d504de004c0ae818712a21b6c435881b036e230438692932492302427e8b8a836f0f342068d4082bb0354380818702ba3aca0c3c6310b4a1aac6b8415d84de035428d86b325f6004c17a89510db621ac3f783b102ba2304270845482bb09bc06a83cd07be18c4370851b0d6602e405488a902ba118c019881f030e06da0aec15d060906de15d848f063a06dc0f78311293604f217ac0d5294a02e2172c48d05290afe2bb862b0c4a1f14749426f81aa2eb411d85770c5609bc3128bdd1d25035606a82b780ee4ada06ac2b701aa077e380870d03bd0ade70480d50172048c15b88ec81ab01dc00980d4856f3c4c398429190862b6a06ad27d2456035492442558e1a2b5c198838e83ff1aac3528ad483d3169420b85a083cf1e5c6a08d59074a1032081c1231e2502e69c080b881ab03b4343925b0db502e605c8baf03ce04348f4823b07a21b7435987d70c1502e606a810d0c5647a411d80770b0e02e45d78103097207a41eb872483d30c8419b8baf03d60e0411e821903d20a42081cbaf021a18ac0ff40b9821a08ec06a81eb00ee47a42bb86dd0d6602e40818255092a2ebc15b8dbf236e0b1435886cb0d42182a15bcbaf02060434137c62b2945095603b810d01aa02e411d81eb066e0c8470292b507020e2c89b410380ee043406a80b9047607ac1c08103166e46dc0b28337064244dc7fb908304aa0dbc2dc816b1d4e3c7212ac381226e38cc1b741ff8dba21d20f5c4e300a6155a05cc23d23d208ec2c383f7082e0cdc19084b92192438405c8f3881ab024c940943f021a47a4702860303d6035412a86111939035606a8103821a38145f885770c5608ec1e681fe81ab350428a810d04760f7c1e685771c0a2fc403b86b30a6a0d8408183ab01a907ae03b810d23d23814301823b03d64d0459b91b704aa0cdc11d8bf11162013409f42559c0a043411d82550cae3aec4a141eb80ee043411d862b0aee2fc436e86b3079a0f7c0f59281091e216c41783610da2157a0f5c077021a07ac70241ff8c4a110405780bf117107ae11d91e91d0a12e419083370cd2095432b86771d76444c8648fb121c2450413481ff0f4501de03b8e791c0a0adc356867d03d6196c476826f07960f22137c2b7056601dc73c86ad03d6196c702867d021a50bc35486b3256a1abc351946d0c720d6c13782d328021af466f86770e02126a137d28100ee0d6c172831f1c0a190c3808e05256a0adc159932300261b6c435880700ee39e435681eb0cb618e41ad82bf04de4a4a15fc70d17f90ade03b835b05ba0adc19a810c856f4a04702823b0aee01dc1ad86390c8616ba148cf3321b6431c1ff80b884e70cd453a42198eca16e203bd38100ed03568f484b9036d01de03b8093a56a381203bc07701260cd43c9409380ee035404987311c11061e59c93cd240104ee1f68c0881ab01dc19a80930276182c06a8f7b098a03d40f6807714ea1b9c10c82b30d6636fc74281872802170c2e3870111821c34270837b1f4902860508ecb057d024e2bd8579066a3dec26280f50c7e06d4049425599be18ac33f92cb1d7508662c58076830b2c7c94040d58b461694318860a80ef01dc06a805f0f260ad41aa86e10d6604342bb823b23d218ac25c80f5025e04040db83f30c7e337c1d483a70b6e1b4426780230de9035603b803504aa004c086860f04760ec41e887010e1a1c2439e81d31c1248ac2f184ab10be1afc95a84e90db630b4435886f10d2078c40388350f6e0bdc17d84a5237203543458184839713a47f3418589d6078c9b1947304f219443ae407797e2043201ac03500ee1c34380810d0ef21cf496c81d31c12))) (q (ReplayFast.packedGroup 6 0x506c0c440d5804e08ac074807f0aea040406e86390d660b6c0fe92b5242617f492c81c7039e11ac0b180d5236e0f8c12a90f91a464cb495589d9100a1e6442991bd19fe07fa03fc0dd004e03a431c831f02ba048c08194a500fd05760ae810107da0b6a0fec2170e064962074c0e903f908ae11589ae85b726ac57942ad966e04e212ac9a9275507fe0ff8af682bb05749f88c2a842f095410b400b80160fec68942a1a7da0d2a093c6b30d561a942bc81268357151432f884f0a520ba48b5900921224434878804501a206ac38a41278d9e0efc0938032847f18e42bd81c70b49083e599823e81c7038c35840dda56e03720ffc9e7065e0e2a0b1c51b02c60d041e684b081bb4e0406e406da56a048c35986d507ba01b48e781f1072503760ff820f01ba38220ffc20f0d660c7c15086cf024652940ff8e090c6201fa150d281041e3824156810105422bca156c6310d6615a43e188570db20a8e99b92cb0a9d0a861f687b2813318c42739485013207da147c389274e0de2107c02703fb28ec580832d184506c631887c88203491c5008ae1065a2f62074c69106660cc456840dd8d9a484c2fe92b51db60164a3e407f8bbe333c09c4073835a1f4a036c3cb07ba0efa013c06d004e2272036c06d0b0e4a040398325082a2b32039c06d1d324a0415986b7004e0c7c03980dd0fce0d6c1b880eb01ea04040828a75006215fc0dc833b1686382403f80e902ff48ac51083c9257503a628e8537041e49ec79b837b1b31037603986cd250201b41598587063e0c3433185bb0f861f6427f8c79062a06c408f80dd070a260c2b540dd8d9a0d0a039c06d1d324a041598027063e0c340dc80730fce0d6c0e280eb020a037470486350c862d0c074834d02fe07f42e88e970cf60d844368385084204b418941fd85460a3c95d40e98c6a07141ad8e9905661adc28e82ed01d2083c156817f24f60c541a382851b3103760fe8e0880e70c3403692810d6e009c1da82db02020f7c03980bd018215ac28980dc841f14dc2b186330dbe10d2039c0730cce11d42b440738b0e083c2b586ef0cfe144c03982a087bf161c2dd86630dba382431481430a6e13d45ce88f2876b01b41cdc31f25020e3e15987c305bd0d361cd922a868f0acca10838e861b01b417fc31f175e29d2151cca91a321394640420f8ba6083a147d22b19120f5a107c607051e0a8c1074225868e27ca107c65f041d08861868134841f213c898406d804e01b40eac89511420cb4463406da4fa4a049bf82210ba24a0410781d524b2009c18f8e090e0e18d4a1f87c3296a27cc33d80d50db2176431e936f0f660ae4036885313ee15c40b94221804e4964940870713e606fc206420f804e496421c802724b21c1c3d689f3037e10ac01392590e0e27cc0df87ad03aa382431a9281069a161c35a851b19622e24a1f80d5294a22041da89f726de1654297814709160bfa0eac027069a4964940858703aa4e541ef843708761744a1f842301aa0214107870713e5083e110820f044a3e447c78f0f266e4b2c037918888774e5492c8707081b3634915840b287e03541dc840c886f009c92c843708731c1c3d685ef13e510de013939524b21c1c3d6819b085748ac20583b7081b1a3c2ca43df933a0cb453e43db81da28520f3cd5d03cd0e3e159838f06a50ebe21d83c5075d0f266828322855f10a455282af24f90e6e3d983d707920e6c3d643d79112301a1e4cc6f19a6347c1cdc5d7086d0e6615d944c83cb321c1dc8cae83af239468f402783ca005c01480270b0e075c1cc80b9010201f474c8273006a1bc48cb4399917607962c381e5256e130c1ba928105020c9420a8e2683cb07b40f243958d724b320f2c0fb0fa24adc74c803503721c04386922b17d630241dc935703c907f6321807303f90cee36f833a834f01f412f415d82ba0cbc19989b282ff4ef4718867e804f4a142c38027256e0c9456684c306ca1052036c12317321a6447081f1072601b409e4027a56e0d6c13981b9063e1f9c08280eb250a03ec7028643004e05fc4cb81a682ff38140139285256e190c1ad827303720c7c3f3810501d603ec1b881a700ff1b740bf89d8804f4a1495b8e050c860c7c3f38105072a01fc04080b1016a009c22c4395a50a4adc702864300e60d6c139831f0fce03ec0fe86430372041407581a78dae0e5438081a6872b202c416820b91aa28820fec6430c6a0d6c13981c50fce03d40808e99041607f443987d3072a0c4c08f88b8872b506c2b4438f95060c621bdc5bd25f60dea0d3c1a717fa0ccc50b438b866626b21bdc6cd18f20c542e7811f1b450d8605e80bf0ccd0d0e14285ce847f0e1411f43119fd2033217ac211010d0ab634e9244853b1c044c34227806249e2105c35505e9021e0f6808683a730b44fa886114fd025e1ab93f50aae0adc03e8097075610cc3f9820a8277178c380870d027630b2043c587010e4a020e5c3b70395021e18e81d30bca17ac2f6808683a7382408686dd055a00d40dc8629053a0d6c321885b0e1a1c0439e81d3252648ac2559359077213a42ca8bdb106220e415c88290f1a089c616429d806a1bdc33184e11b1a074c35f870109561cf4386810d245621fc1dc82991f7213a45ed82b9053a47b4188422783c6089c17b432b810a0c460f18f9e860f0ad41a881ef0856) (q (ReplayFast.packedGroup 6 0x94c93b84791e4e112c22784530192437c86e90d5009a19cc8728417032d08e61368f27019208e2136c213015e094c3fe882708f211fc225844f08a6437c86e8ebb09e61222129c2130501052606390d5029247c4120c85121a1052606390d504824344428825324c60522129c0c51e4e084c3a541498426031c86a829b21ce11fc33480c51e4e05242d48a04848303147938213045e031c11cd0d504ce4342117c7fd0ff247c48ef800100cd084e1ff90e083573fb409090de832f0e9422183e521a2183c2cd8db5217904860b4816d20e603647f140bd8482434205cc8d321b502963fc87710aba06841499190803f007c0524095812a18e4359919704a602e204ac6a5270218e404a8317285e167c1e880bd24f63a9c1f587550d2a19cc9c484110f0102f637380bd244a097a05ec6df0d4a1a7436e869501764d2423984010cf617141948786817702342338a890862009c3ac40958d4a490437386df0dba4e0431c823d012a09846dd838300d22ce404680a50e921d843a28363047206a48e98912812b1b9431c859b08de4e0493d8639017a025411e81970dca166c23280bb0242084c0d5875484271aa4352869d0dba1b8475383c324c220f4086865f0902244a0d5c6fb0e921be43a3833f1fbd04864c6800d0f0d02ee93d84450b3602ec11781210eaa3ac4006826c832f1b942cd846524f602ec11781970e36084c4cd81ab1d6209b673d85b3112506ae090871a832f1b7c36e8285272504862cd80bb045e112c0908ea707ee09b2090c50104d902f631c86e50b361b7c36e80bf017a00bc9a48464817b18e4372859b08da4e040e382e90b3649ec1ce80bf015602f4372846d01761b7c35286dd0dc250fc176819714de048437d87490eaa1be43c2874307223a32090c59b0896161c753812d001a0fdc930883d27ba048408681aa832f02ec93d82ed0dc21a940cb838105ce0bfc753883d0e1d0bfe05d822f0df61d243aa87850e82099c91c42ed8dbe1a7435385450326134a174c59b0dca18e423742db8d8e1b045ba42d1856a0acc1c082c989020ffc32742ad856a213206ec2b501b90a3e01385e6850347c4a4540f387fe03ca13bc5092731055e4a5815684d31dcc91f8775144a034c968814d097613cc2a242558056160424b424b898a01c211dc7f117a108aea4b85628413004c9c241f18c0617c20c1c1f103d608249b38c0f039e1abc9c08697282e15149bd92b3030508866378bd906d22e42104c1f10c06166c0578863116e07fe376938483d70eb422086311fc1073e31881eb04560cdc11e81cf03e207ac2cd8603270219a4190810d03fe218c9598217181e082425985b883ff073c08686dd03e20c8411e81eb0b36180c9c085fd0c6219a435980ad015602bc14f8441005e156c628876f0da212ec0ff913304122ecc5c28faa83ff2ebc05680ab015e1104017855b053e16e42598b8504bd073e0f881eb0b36073c0ff80af08824d9c1d6829f066e0882104d13321b63ccc888803d04d20ff41048ee484430c84301938104422e1410b84812266420486d8fab2222428402182690b9908ae48a8fe108810886259938483ff07ac0f8860310c6166c2fe8337064212cc5a28c6f14022f64630836d277107ae0f893810c62004ca01823b1d7602bc2398b3103fe07ac19b8321090244e486d8f330a5a100c13b41ff8c62500c11d8fe11d75073e9c08631039e500c15f823a839f165c0e781ff005e05840b280ab2566085c52992e6842f0d5c3188e930cee097a0ffc1ef088d073e48a871d25d2110202ed113226e43ec7d890a300ba420a0e3c1cf038e00ca0fec027064107e6098842083e7135447e41f183aa4a020ebc5130a12159a0eac6310cf618742398ef71d761acc3e186d883a3180c31881d10b4a2ce433f41d18f2219fa0e4cc6118de191c63340d781ae0ea4290418183024f020c4d11b21d2082479f41638d521b9c171415d859249f20acd2cb0c3d02de1a886ad016d039e0738bd48277113498e4139845a48dc26393092621049e12591a2821311a48da81d882031e5476f40e9909a0a0490240e3a3fe16b206ec84d04fa481205cc63722f501fe2018efe80db15142949144804f01fc0368c8f004e0d9406e8bf11cf2229ca068895118e23fc459889901720da424f40dd911a22fc19988f080ff01fc03640b98dfa23e203fc0b903a901b6036807f01ba038c35386e109860dd40f9941b19b9038e03f806d05661adc06e936d063e130c1ba81f10c7e03a417040dd80fe01b456683252501035606a86cf05661adc2468ea10212474409340d585661adc17082df03920744373812705a101fe036831f01ba382403f80d5242617f407186e125ae501c52383ea81c70374366807f0aea01b415986b71c124ad4909805903920eec18f89a308f617e44cf80e301d3003411040dd80da01fc074810103a203742cc8e0881bb04ec06e410185fe01b2074c39b00d903760fc81d681ab0d6c0e68a7480ff009c3d4406d80da037401380e9063e01fc31c86cd0bfe39b45d58575029e05641bb407f9c1208ac03680dd004e03a431c831f0c060bcc66b867b0f7a0a7c147856880db4e0406a807f01ba009c0748639063e01b408085fd03f904060918575294a0ab42cf406d824615d436686b30436490403681c702722e04268845d0a22) (ReplayFast.packedGroup 6 0xee87085530042437403083f7000204b4793803b255a11e4334844b178a3e6c03a80372916035c39491df04ca0a2c15390d480771ff43ff822f23e21ddca45806b1af206847cd8289217a49ec86a4021a1c201841fb812521c6154c8498021204a04b4793891b0cca1ccc0b4880301c24c72010c553097e044c010853309e600ec83980d30f4e220c3af81691006038423c403b81b200ec070816108f206343fe8a7721b628941b98114807705a40bb803b1f35044e3ef88170ffe1dec23c81130339049684983b100c20494812812d08350496870812501c204ac0a4c7fd132504ae870926328d10496870816911961dcc39b89191f3605dc1349072822705a407040058ab20012070c0010896114c3168f9a80df0b548ec406180de437487080611e4e103c5e9406f811601bc26f90e080df12ec87080e11e4e01bc2259093080a264c3fe926323e24d3a037c40501160004a1a83a521be01bca338f9b0fc22f143bb909302d2232a070c057000201c2030c00100c1022e87083ff17a64384045841b05d2022c86e83f721c212840d980e10fc1022e04583f721c2128400083cf095a0f1420b8f2702263e6c63b862c8227522c39787330eee200c08984bd21c6424c2ae8cd9132641cc227827721bd044e38b80e18fb613b405ec55d2125022e045848d21ca0fdc87084a1083210841e9812d212640945cc855d0ba6523c3348079902601e2045d0e507ee4384250841908420f4c0969093204a1574260948f1976286c40985e900f31ff423f406f880a26dca454063847a022a021c4530f9901062278478807b2c443c9815e800306ac7cd80c51e4e031c86a800121c6424c10990d10ab201e41338a4b10a2384c3bb91f103420a4c035403b88a64dac48c4005833a04e43b840018076084c0009093000a43740208f27123600f4394872b0e5e051439b8777008641cc031891928b206747cd8551018e0f0486a84f30722053486d80d301c1018e0378f9b000a065c86e4043800a43740208f2712361ca43e78063007602ac072816114a6010a037c00521ba0104793891b0e521f3c0319093007602ac0b6812520e6437c072816109e610b2020c063000a424c01d80ab018a3e6c020816d02e241cc7f680e5169205840248d590215010600290dd018a3e6c031803b0002246439a8145008217841a4937b204a044c83940418192018c109806f0081018e0b4800521ba018c7938a650481018e0b4800521ba424c10980c9018a43547cd845312321cec39f8777100623a487381570171001600290e080834354849893d21b500160318f27018a3e6c06490d50076424c10980ab0aba01040b4816d024a41cc86f80bd245e022c19c80050b124342020c0631e4e03147cd909311961dec401812b00820e9486f844f132504ae849855d00c63c9c0628f9b0192435405e8b4c81c317848124041818a3e6c01d86a30d5e029c73e8e7f008200fc85e8fed01b626d2031c06301c204f2092c17105010386031813f0076000405580e102560acc15e82bb0bc2436c8498eaf21c2437c03d812502d224143cb937a824b24cc46580a50eea435412980c71f35010e2798124800312ec00090dd00863c9c48d8729246e06ca092c42d21bd010e00090dd018a3e6c0218453097606cc3ee93690e6e08e2000d0e10002049401d86a30d5e134c84980c51f36013425d803b0426029c184812d1fda05c401f88fb21be0e941d58a8c824b000401d8f27029204948124149a12615740a4875f144a200c3ba84492321052625d803b022a4b441738ddb20e5049618488968003424c86d90e1024a3c9c06490d5072209ac0008f9b0aba01d4910412580023e6c03a8213006e019c394827523bd000610980c5018e3c9c86a9093072243841fa80d70002029206bc55d291100ee10990e1033e3c9c0d58f9b018e4354849855d0076035c03390db0e5e0e44a4840d7824a06ac7cd829b21ba014c870819f1e4e424c2ae80c721aa05241098e7d1cfe00ec0338a310e6619a433786731006439c872847910ee112c71285b68077049425d829b21ba067c7938149014e39f473f803900763fb485e8a2d204a132c26480d6824b06ac7cd90e1033e3c9c84980c721aa052410982ed00ce01ac00080a5024a436a052ca2701490bb60d58f9b21c2424c2ae80c721aa05243978777024a2b7486d4125815e4dec3088124853706ac120c1971f3506ae849819f1e4e00dc870814904261574033872f0e661ddc4018cd920e606ac86e829b0896113c120429b842611e20d5c19f1e4e438401b821300ce1ccc401872b0e6e15740a480ab08a6246409d885d03550a060908fec833f03147cd80752126032486a90e102920a0486e82ed0896113c86f83a5292e09dc279907302da067c508814d1fda034c14d419f8aba1dac3b3814510064aa43b882050516067a176d093018a3e6c87081490426264c3fe87fb24c64da439b885d1fda08e400383ef05d3130414dc12d204908e60628f9b212621747f680ab011208e40b4816d09e619148394281a12603147cd845313261ff493187d528d2517c812812d1fd909b68398241a932437a11cc0ab10ba022478281aa832f03147938213007a019c8f880c7048243520a4d0e30292154c8704149a1c605247cd909300ea084c05782391c26477c54d922d0ff2)))) (q (q (ReplayFast.packedGroup 6 0x2603090e321c212f402080031fda002483980d1007e3e6c0b4807521ba019422d80b90aa608ec412841709e643945ee85ab0b92360c65e404180c2438c212804080c3018401f8f9b08b6437422590e100063fb4a2f87d50ffa0362030c0031fda018486e8471001241cc01f8f9b21c2018c00e804708823c9c279840f2846424a031c06121ba00fc7cd8001013a05a484980031fda4384004907301a21982030c03f1f36000473e8e2d08ae520c5e2802186be4c6a004c03f1f36020400180010012438c2388509031e030c010816914a6482c0168019005e0394234809d0136238ca26845f06ae0e2413e88470b390086870803f1f36002487184710a123b1486e80031fda008481280cf10f21d3491b946880430024871803f1f3651849f5803f1f3600248719461212605ec28489c901be11c476290dd0002020487080470042112c22f806111c610cc1c4856c80c310240018fed094601141ce83bd00871f540a44021807e3e6c02390e10012438c849855d0a12037c2388ec521ba10240018fed0946063c040942b27324d9c1ce82eb0e0a12ec0b34009807e3e6c870842500063fb42a9804100d2424c030819d0eea1dec512880328d640940c580df0012437422d80b9255a010c04080010186018c22140098aa606743bd88030eea1d443b88081084a000c7f68001081221e49568009008600848ef4069807e3e6c212804121c2154c0b48b850896116c86e840908f21ff49318a1280c7183c1328047285600cc11e81a51a5a434411b9327014901862aa80031fda0e741d290dd09460fec396403f80063fb401f9092809b000c7f6803f82e200fa020d0e121be000c7f68f270072104c2a9806714621ca491b80430082284c86e4043a1be11cc33690e6808343842a98f270826000c7f6803900ce1ccc401847908963aec2798f2721c2104c0018fed0072019c39491950aa628c425e87030a6100fe031804100c63c9c02180031fda01340689073007e297c225844f21be0e9413b90e300c2424a031c043011201640018fed009a033c81280d120e6062c069803f00021e74872807107ee424c870855d00d219ac33990e721aa080413f90df00c60a92034c06921c10226041820d00063fb401f909321c215745a6404d8086000c7f6803f01ae0e9405c804d1e4e297ca45884908961cac11e874f01e203bc25082c7011201640ed83e30b361082044c0830419013602190e101ae02e40018fed007e0224225804d01e21d343a98145102a02f487184bd0aa613b205ec3a500063fb413b949720e613cc5089092809b02242258043009a438406b83a50102000425083e31982105c87280bd097a1304871902508e24cbc0c9862b0aee030ca0590d50ce601a205ec0d301ae010c1d280890896013425083e3082e02f487280e10cd619cc87390d504fe46a2070c04321c202e423f87fd10261b4c27840bd817a4382044d0e100063fb401f80890e7e200c06cc9932125035e870804300063fb401f800121be113c04487390ea203c406b8f2701b20fdc90040d980063fb401f90e121be113c044873f100611e426c88fa81af104c52f4043a1ba010c20490e0808743740018fed21c2004648c87390ea2128c43c80110085034e870866900d30c6c849406588b600045e280031f86000400180d300a6116c1d283e901022f1471680d701b201a45ee84cf1a5a047403240d98c72000c26b81c708c607a409f40d78002116c7168053074a0fa45e28c1b265d01860018fed02e2156403040d388b62f147e18d5081730fdc00092010081029613f82850172435203aca13267a21e2035c4bd21c100ee1f58791103d001e48d8a330275000e870800721ba0fec03580030aa2038403a84791e4e1ff4096926328d24092003c003014a084c00390df08ae15a2003c06b000202942308f9b0006144c87085510746001c793812d204a130484983ef00761f8478d816d23561ddc8398783034219141b5818d21b5001e0358001014a11847cd948b0e66200c003408b86ce042a003c0030aa2022c0038478814b15ac001408b80d6000431690e100061544209933e80eb01ac001855101c2246c519931c80d74dfc00140619256522a020cf270826438201dc19d098200143b840378ee20a240d0402184ca030a001d0e1017a000a003c44f1f35000e01090dd21c201841fb90930006105c09690e5204a13040cc8265000a1fe410288dd0cd246a486a4005a46e08b41f780110221000e849800521c6008486e90e100c20fdc7938003000e3e6ca458037027a1ccc0c988030242010486f4007800201f4316844b08b6437c03d84790ffa1fec8f8936900ce01ac6bc8007217a10bc93d8e8321aa0e2405290da80073c9c849800521c6008486e90e100c20fdc0b480371f36232c3bb872f1af242f4001813c806f00dca45872b0e5e1cdc3bb80891bc23364225826c800705a4793800521c6008486e90e100c20fdc04580011cfa39fc0bb817d04ae41cc46587750ee61dec3bb91f1247e200c0338003029a13cc8d384210e2e264c2cd84bb08962da409380fd050e1672002d0e1007605a40029025025a3c9c84984bd28c61ddc38b4005807605a403083f7000a424a01dd09300424374030803b21c2409425f85530a4e0fdc09e8417099e439409c8a1b102213c43fc85f32559) (q (ReplayFast.packedGroup 6 0x74409b406b8f221592034d43f000e4d0c31886e1011a06545c64067836250fc00393430026019c14387910175019ea1f80130c621acc033824d0dea2b9c2cd943f00261e4445b4067a87e004c3c880072596043499b93fd0b2e166c02a8065800e0434a1f80132702153c58f8823024604da02ac3f10a9d014e31e81c280a31bcc1a5834f05865282025c7bf1785010e112802700860c9c0f18c310b220872017c5612575003e0058527000e1acc2a792cb08e24bec04a8aaf0ae60f5c0078c8719de2f2c24582ae801f15cc323929302e64aea005c6c10d8a334a004c58d044214b2003d43f0aee2fc4004861f000e014c028804b001621cc29f8820801715dc003805300b20074004861f0882337c017804b00aa014442b856901964e045f8800f07121c042f1869310ce002c3268391129d00be003805300b20024025885703fd006628d86ed0031001e0048857005e01c400381f4803330ec5438955010a310c3188019048e2b82017c00910ae00bc2f8404587da0f5a017c56b001218c433f851b0a26002442b86ed17ba1f2c1f14009981e07549f140079286001c0eb8616800f00240038577005e32ac0f5402f8c621104607926c80131acc318800906b2001c2bb861f27c600bc0228441003a0eb4936809d042d01162bb8bf10c62185c0ad88b8805f394c9f185770c3e01143188007015a0604071882f112e073a00cc019005e1c744c84063923a24bc4c58923121e1bfc43d8be0808b1acc31880090aee1b7415d86cf0d62466c4a981ef02b22d0431240099d2618c42bb80090cb2195ca0480450c821b3c2d28073000e2fc436e86b327c62d0409486b101862a040c140458aee18c400485a5281201cc00386b3175e0e040a181cf0c49002615f86b30465001e2bb863127c6001c301867b1a6620bc5ee4007808a014c0e693e3084a18c4a04857700e61b745f883f106ba1bdc0ea859b163e001c30d85690c22482c29380090902086408085b90eb60dbc27587011c7616fc66a81e316bd00261c081cd0dee20fc30c87bb02660dfc147804d1722310c1a28c4c800f1b7402280530aee2fc41f893e3070207542cd80070202193410f40078c621b741ae804500a6073437b857717e20fc4a04807327c60e040ea859b181e187c58f86b300120b6416b8143088200bc0b280630432001a031c1890c9a1eec979922b17b22a1c146885480130e0410382190c9a00241478bd9064e2d12004c0090c4e3cca029c7c30aee18c42d286b302860afa022c6310dba0ad40298355008a008c02f404586aa0ad48d880630c06011436e863100a6144c1ae925f099d018e36e85770c62014c28982bf0b3d011636e82b50aee18c41ae80530a260c1c10a851b06aa150c8d8853b008a018c8db8065063a1c043868bdb17fa13a49aa40658c621b741ae86030aee2fc41f882b506aa46c40228cdf0cee014c28985fd00e6166c18382150a361ecc95d80650e0e2ae4657898b14a231bc1d98085051a3e9a032ca7d167a2f645fd894d13e60ecc19540638dba18c4029851306ba15dc183851b0b3e46dc0b093370d0501867598c86809f013c028805e80a71adc770403980720002026c027272d011e05f80af018202d48618379054d01161c68276807717f490992b50aea1a7405d814f0075010e5ba8327187101063008420807300e43d9403f800200e62d98482801f063c13b849319bd001e689836e80030004849400388ea4fa2000c001001e01342ac8f9b000e4374001844b178a05a40ce80390ee9000e00785590012437c03d800323be1c7c3b88448800700fc81280030073084c00490df074600e2001c04d1f36001c86e805300fa003c2ac85270012000c7f680010eea1ff40ce81a108fa05a40b5828b0136118483990d5049e037c92f81871db2142a01fc00f0ab200fc0208a250eea1122020c0031fda033c988800e807f000c7f6800f0ab211f43fe8a2528d64382003c041009a3e6c00785590012437c003803e80830fdc0268f9b001e156400490df00020e8c02190dd21c212f41f787e124c61ddc3fe80411195010e00490df0746003c2ac844d08f21ff401cc03924c60fba01cc06b001f00e486d827521c6003c87384750072436c870800921be01ec0018fed0002477c3b8804d1f3601f4021816b20e6063c061827f21aa0e44177404380120cf486f400f801e01347cd400f8426003c86e803921b609e4870800921be01ec000855d0c9621f4401804182d24cfc5e2400f8012437c03d90e10072436c13c80411e4e000c7f6800f00863e6c22889632459010e1fb8ea6801f438401c90db0012437c03d827900823c9c1d080031fda128c0228a9b245a1d443ea9277077a112c2288f9b170a50ac0b4823d10f2003c3f590d08083103c926842680734384871800921be000c7f68001009a15747cd807d0712439c0208f270072001c20980671462437439487330cde014c3c7880321aa4cfc04f8287047a434485e81a90fd50106870800921be000c7f6804121ba113402180608083438400090e3009a3e6c03e838921ce084c00490df0746011c872841700810186226945e808f19ac0238db2808301340204047a4c61ff410240419d4e3e6a01fcea71e4d002601f8f9b0082011c03090e321c2000c7f68001097a002404e844b08b643740d9890b28bd) (ReplayFast.packedGroup 6 0x4c11a852505ca011401c91ff072e07f419b81d90322000401a88c9090220ac00b4039800626545d793010dde471c42c80590f15009601880388007123445791c7132a52941e280030c5e009428a80390096133c9cc8f130c49012e08e925f00660fcc05b82f8807318bc2c28066804b0194001c48d238e265400188af175e1c9431a8e088007000c1e2848d115e2ebc219802520d60f1424688af0d6a00e48d18a35006500e68e38039023a03dca168507099d00e63658995238e079c97f94a5000641ac1e283d3076212344578033038a04343d9848103fa0cdc93e913509ba1ee42c880e70095000e0018191238e2654a5288971b960962001c191078a0f4c24688af238e0094a5286b500061b2c5cc888f234604742fd8033234a0be42a5805511dd000e0c894a50072000c4778d4100d1000e1e9848d115e471ca5280030702015608287e903b1000e257800307a6471c35a81e725f6181a01cc003078a0f4ca52848d099e13343518039020a0e040a989f90c0d00e608e83c5091a22bc8e394a5175e35041c08ded00aa00ca001c19107a6123445791c7132a52945d7806b000633b46a086ef0072133c92f8109151a36543c540399a8223bc0c8848d115e471ca528baf0a9602d425383d503b247e402a400380d652940828a83084204b4267800303fa043401c406ba5f20644a5288ef1a8201a40fc84ce80d31fcc2a54025932a52945d7848d0dba1b8c34e86a50d521b7c372841f26024bfc0468a95238e00943168260804b1b7436f92ff011a1b8401281911b29019e3108b9d0c4901965d786b52635018e2bc934480b3031420d4055835e17748da40538c1a182432a85b480a3066c0ef404d81161972022c491075d010e2ba81b48083036c037400b8d76002a01dc027095500ae01392c080531abc45540258dbe184a011c285052d007e31785ae80330c440124017971e2d82009c57728ad003e28e888a800f1844003400994424aec2149292800f15a400c800f000e17f41b086310cfe006400785fd000e0d84004860320d6005ca1f852700ce1ecc2b5801307ad003e00480190bfa180c83580170a4e50fc003863102ce008c03387b307ae003c009c51b16860fb400f400f8012059c009854f018200642fe8631004641ac03387b3287e001c9a186b325f6003c1c2808d0ef9007e3d98c6718761e246264019801241ac3188019002650fc00393430c621acc05580bf031e06540c9808d1ec60fac67c92b52426529c6058287069e00a442d86cd003e053c020402983fa043419b848106fe4af200fc863166e04da009c007001218c4151801f0bfa004a011c1670cfd007e00482a307d500669bd8378802719fc1b08166801350fc003934320d6007c01485410c6233e42e8801303ba019c3d980430ad61bcc00c8017000e50fc9a1906b003e00a400981dd0a4e150c2a0863119f24e0405080670f6600ac3c3803b0012169476e86ad1e2604bc17140098026001c835801f1b1a50fc00b85430a8218c49a1802919f24e0405081dd00ce1ecc293802b0f0e0064379803b0c0646dc004827d02ea2e32004c0071b1a50fc0ee85410c6233e403a86030a860144112820300124f4c01187ac80774d0c2cd859700aa372c06e8481257638748a940198a4e005c2a1854120d6007c0038631287e4d0c0148cf92702028400981dd00ce1ecc0158d8d0c0607f493e856b0076166c2cb801880771bcc003943f0f66077403a803b00a209f46e585df02e900ee112820327a6288438393870ae606ec5c4402ba702180c064886303a201c453581030a921ab478980490075004ea1f8631000e4d0c835801f0052150467c93810142180c2a180170a4e19fc9e693e90056218c900807100261694081854900921ecc3568f13007715ac16d8161130604c424082e10f76018a015c6310cfe50fc003934320d6007c01485410cce0a0c67c86030056004c11280f3041100ae2a0943f000e4d0c835801f005218c433f93e919f24e0405086030a86166c58f802b0e3a47640f8816110ce01fc326869300ca0e444a6402b8b2e166c9a191d527d20154902810d090219349c240298d96484c2ba92b50bfa150ca1f863106f21a0c06380c90076108401488ef28520242014c0590aea1acc1f18d231b7e24544ba8254803f15042a180070c620e5c00f93cd0bfa1a0a00fc5410a860e5c5d79381287e18c43c54017808a02c405a854f008a18f4318867f0c7a18c4165863d03624e04053801700e202cc01580290a4e001c31886b303ee007c026810d281a2ebc37a8ae71cf2216c039404d91ea23fc32388f8808b18f4a1f80070c62014c03380690cf617442fe87b300d6011403d808900fa010e021804c811317f431880e304f6035404c407d80a618f4033806b0c6219ec2fe807d0f6501ee31e805300ce011403586310cf617f43d981fd00f601f62d9800080f717f4a1f863101c609eca52809880d718f402980670c6219ec2fe81b1000e01ec0e4802307ae1ecc1f681c8804718c433d81b10ad61bcc01180c910c604cc45e81d08047150c19a8dcb0ad61bcc011812f00d60b4417140238ad61bcc19a813705a6008c164407b8c7a18c433d83371b1a01149c08072808b18f402980670c6219ec2fe87b30362001c02281c880eb09ec04c40738c62177c0918103199e))) (q (ReplayFast.packedGroup 6 0x281a010c00d13e5005e50a800da502005c3bc802703da01ac01086ab0922123c0f782f501f60034435883303da009401a81b904150096016802100d6009c012863503da00bc558402d85ea0034435883301f601ac97e88b4804b009c01086a7163201aa010c02700da008403580fb001a21ac419802d004a07b401a81b90b2a0ec46b89284804b148c083830b28e9008603581ed004a00d407f802100de01ac0f68025006a0034435883301f641ec1d888b5161206fc38689ee804301ac0f68025006a148c0108026804b0034435883301f601ac0f680270b0e06e411391eb0b2a0ec40378025052901be07d800d10d620cc2ca83b100d635c446a8c16804b3564012406b804e01ac036c10d250a00a4043406ba45603ec006886b106601ac0dc81b70e1a07b41ec406b83da084401a40278422009c14e806b24fd009e0358087001a21ac3d7883301f6009c2c7868d02b901ae043800d10d620cc07d806b0e1a1c0453f8c3311d627d2035c02d010e003443588330e1a381415c870103a501a6374892280cf0ecc2f840658a3e00ec704405d89b617c202dc00f2501015e0e082ce80a7282c603402d800a00b2014c0291579000e0148002804300a4010405180521b62027c0290a6d01360148534808700a433a403f805226d201ec02906b100ee01492fa805b1c0401680111c0100b63868779010e00eca09802d0be21de491584e9007a17ac0f6829907b100f635c86bf167d00ee2f887790bd64a4c01e922b09d2072c40688710e0200ec59f86bf0db500f63bc92850a8e021a019c0111c11003e014800e806300a41aa86e1000e1b641ae8538805b1c0401d40298dd64a9200dca51037a345a00bc0071c090036380870d0e16307407d8027001a1c341ca80510db5003670280070e1a1c04612800d294a2ff427481230bc64dfc00b8c2d0ade006c5668324801b529438680fb004e1c0436d86bb185a38140038c25001a1b3c00386b7000a0acc300938f287e3bec953884480374a04704937f0e1a001c612927d052214644fa4017800e2e64a1f938f074e21fc01a400da4fa4b3c00b4005800a4e142f18005866a009c00284b300360014159800d00520e3c0968c7922ce1824003860a8053013c00d800d06ea141474c82b30f223a9c0028027005211a416f8a810de60c4c7f284b716fa137c02e4029825a04149f283f92279006e00282b3004e2c4467482dd0f261bc437980331d4e013c096846f01562a042c580f50ad600d4107803d1a5e137c286806c800b0acc35b8027000a0cd40168029098a3dec139858b025a1b9c4ac86cd0c12006a014c005005a00c40144033804e1632018c11f066a013c096800d015a510423483850a1e3f94452402d800a046c08f81231d320cd4159802700523a9c0279225025a029c0568f7b08d20b7c1c2859b16fa1bcc02e869b0bb615ac0f94029804e0cd42c6401b98a6033427740058566009c19a80290d9a006c0028a81009e00b416e811709f100b600d80051502013c013833500521b343678e9906b6291c83184f9066a009c304860b022e01dc003858b0eda137c122400580521b343678e99066a009c018835b000a1824305811700ee001c7bd858b0eda137c86490fb27aa090c9768fb0800b00c419a831300521b3434f8027005a4894002800d2902194a018c335062600a436682b3004e0b7408b800d09f1006e01486cd066a0acc1aa801b00620a84189403180521b3419a8793022e00e4013830f007e00b4027922501262812016c335004e13e200dc031003500a619a82b30d6e0d4c18c836500521b841aa8793075206b427f402986a60cd4159831906ca1adc0138a81009e04d43ac810500ae1dfc07a83a907c6010c1b38033073e1ac401480110c15006e016801b191e0d5419a8e990f8e11a402683e680931cf4112403780a64542008c0072501001600890a50192445475391470aba0ffc10f8049025a41042608199000a00da024d0a50aba44547d98ff91cea016c5d0873b0e7e1ddc40181a305260812008cea700e20124008805b1ff10046900913f00e201247fc8ea71f660fe4008914680c70f6c4dc40598772351490f405584923df2027c8630495012e02780a2808b0bf499940398f661c343b487b2805f1aac247849103dd007e15a80e8802f03ec01386db0cf21a147244013975e471c58f88ef13aa004c10d83cd002e03dc5f88639038e1c9200bc51b00262ebca52821b163e20bc97f80390445004e58f8baf0a361ad400b882f00264a2429a8301005d004e00b882f0c762c7c000804502f2004c21a856880270114040801703c220bc4ea88ef163e52945d7848d0d6a1b7400f86cb0afa185400993a108ba03e4162401f963e005c022800102f20204417863b11de2ebc30285f11e86149412f8791003d0116a528017175e17dc01cc6e104e1005e00b8001030a12bc90a92811c1200bea528baf0d6a0b0420e401791de4a02009d1a30b0a007a001c5a704b500064ca8baf091a471c00193011a563564a3b86ef0002004c00b81a700720b9411f80a9005e240201cc6ef175e018c1138263005f016417d4017891a22bc4ca91c715d2000c6958d590002004ca3b94a5083604cc08681fd005d004e9a1841b025a133a000c48d000651dc6ac8d2b163e22bc8e38995294a2ebc0128e091fd2) (q (ReplayFast.packedGroup 6 0x22c0168056801b4a0400387a917aa0122000c00b000a48ac03591f3001a01c400080872502121436180070f52002440294550ade15c40074009a50200040438009004900369158003005e014c242806d000a47cc0059281000e1ea49c081c100ee1a3c00a84a8801748ac94080070f520ee401140058022000c940922b03da020400287072446002c5108017001a004c087401783da02041ad92a508524a0400387a90772000404384850c6a147c96c814724de287c02c400ba502001c3d4800106b6000c02680170052002c96c82b913b2051c03f8250800b004491581ed01024a0400387a90002021c1ad800300d601c40028a21009a005c014800b25b20ae44ec814701220942002c6c3000e1ea431a8571000a07ec006815102e6017431e8647137a00e2002c0130a5e0012008c1ed00924e0400c80110f5248ac00d806f00da009c1dc8085037a000404392810d86121400e804b06aa0ad40108a21011215c47be80eb1062017c23487210cc646c400f9203078e369c4518f9f05e23da2010c049270200443d4922b003601bc03680270002021c940801d0c5200c200ec485037a02141dc80710042288400e800b0ad500861188054803b276415c84251082008200dc70700334e040248a67115a0184042928b00d60a343898035000e1ea400d808d060a283c3cd868b0ade15c400080871012129401c8a210572017200bc01300990026076803c800738240019281002600ea001ce090006481400b814100661ea40048a211c12011c00e801900b6000403a922b01020c8c8df8cbe803b38241ab86e10089006603b8707006d005e7048003192d00267048003193e00cc02383570dc200241cc8229093a51341a786570d5e1a8c1618041002e00640c5802b003a0adc01f9302803b089c08c4019893a195c64f8493072e006468040178cae0d5c370825d012e155c14f8043003a005a020ce0900060e64a26804706ae1b840208097119101060208045883a4a0200ec09d003a046200cd44d05860d5c1a782290156023ca4a8019075500de016928a803f0d54022801e8003000401b9280805f00cc00087a8804348ac04880670949002e9da80390042013c031805100920ee4243856f0de617640a584f710624b64000808701d646f40a3800b09f6226c29782ab05620b7c19a802e80c74a0428e808080a34a0428d922a809f004c940404780ca4a0201ec485095100de00387a8805b00b407688ac8057056c9494019887e4a4a00bc5032525004e2899292801b1b7c949400980064812002c4870ae21c9c88e85d10c7a2b9a000ce09250200145108017252607b404080090002363491540018002004c6fe88370ae224fc4068831237a4a0454c941d001a149c0b78afc802f20bc940400580024a04417800480034a0400085f107620edc4484005800a48ac940943f2502146c58f80010b0e08ac3e58648800b4a4c3148013250200042f8800524fa005c07692d9005600f400c88390f6a2a7c010d22300e100666c38fe90071005e347941d002b164c407868d059900162508629250200042c38005009200647f480390c1252c4a1f83e121da078c0314013a50200042f885870372008436e8e09002e022c5d780130052013c03e83e1002a011c93e8005003201ec1c08036804338240dc80170116008493e8047837e0122010c63525022ebc0289293002648ac24380010be20edc51080490bde4d740758163009e020400489d301062482000d2811c12161c4179293004248ac243943f0102000401c8fe90c0210645108569254e0fa42b8852702aa101a000ce09004248ac000882f252650fc04083f70976011a031cb951145011e02485d926b21544334807900e500861548e09105e4a4c000927d008e50fc6c6922b090e0082023c0eb11de48ac0768025a6fe4b62010d22b01020ee434780890b260ae42b7803880033824000808b002f06f40244001a50220bc9498021002e20c40dc8635175e0004181922b090e01240df927d004a180401c856f008e01ac360872105560b8c07584f70045011e940863503722ebc18180250c0200e402481bf24fa005c41888290e0e011c33f863d05ee0c9401740478c6a2ebc18185690a8615041cb40258c6a15a41798543053e0de2010d2810b0e008200bc5871c12005c94080218ad2150c2a08763011606f400d87070041005e0cd922b1c12005c9408023a87e020200bc7ed145e003e01c8fe91441003624388d880074a04006800f0c6a00f41ab803b0046001c028825b000621b44c191f928820ab2001c3570dc21abc35182b50005003e006800f04dd003600681950ad1003614f863506ae014401e8023070e3bc406180170c6a0d5c0289293007a003c00387a90dc210740498025001a49f2012c5d1008e15a200bc35706fa5102006ca2100d200340df8025002e018c29540938c6a0d5c028803d001e001c2ad91f9002901a651092d9245633cc040400d801a01a200dc00d00350026006800880c700340314091801a5052046c00d03c9022e0069386811300340bf4087801a0f5a040c00d257501fe0068cb680fb003438c407b801a120203bc00d081501d6006937880e700342784071801a2e22037c00d17d101b60068a7c80d7003461c4035801a341a017c00d16e900b60068b0e804f00344a64025801a) (ReplayFast.packedGroup 1 0xcd8e090002002c002927d250248ac3838009000e496440787a90f6a003491180032702)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41410 : (runProg 6 (evenMask 217) (s41410,get4 s41410 0) p41410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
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
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h35 h40 h64 h76 h80 h84 h85 h96 h99 h104 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u39 := (R u40 (R u35 (R u7 Z1984 7) 35) 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s41410 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R Z7148 u108 108),(R u1 Z4 1)⟩,⟨Z972,(R (R Z5136 u84 84) u124 124),Z972,Z972⟩,⟨(R u40 (R u35 Z1824 35) 40),(R Z5618 u96 96),(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,⟨Z2698,(R Z6236 u80 80),Z2698,Z2698⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4072 u96 96),Z7353,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z5248,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z5748 u124 124),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6416,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4904 u84 84),(R (R Z7656 u85 85) u108 108),(R u76 Z480 76)⟩,⟨Z1373,(R Z5406 u124 124),Z1373,Z1373⟩,⟨Z2325,Z5847,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6702,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z700 u80 80),(R Z5049 u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5515 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6056 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,(R (R Z6934 u80 80) u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7200 u80 80),(R u65 Z25 65)⟩,⟨Z988,(R Z5162 u84 84),Z988,Z988⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z5640 u96 96),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R Z2767 u85 85),(R Z6280 u108 108),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z297,(R Z4308 u124 124),(R Z7444 u80 80),Z297⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5296 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2136,Z5776,Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R (R Z6480 u85 85) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4939 u96 96),Z7704,(R u76 Z526 76)⟩,⟨Z1395,Z5426,Z1395,Z1395⟩,⟨(R u126 Z2391 126),(R Z5869 u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3327,(R (R Z6789 u80 80) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5073 u84 84),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R u1 Z1666 1),Z5552,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z6104,Z2608,Z2608⟩,⟨Z3545,Z6965,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,Z7255,(R u1 Z41 1)⟩,⟨Z1079,(R Z5184 u84 84),Z1079,Z1079⟩,⟨Z1919,Z5666,Z1919,Z1919⟩,⟨Z2827,(R Z6328 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z332 71),(R Z4451 u96 96),(R Z7511 u85 85),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z5338 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u35 Z2198 35),(R Z5800 u124 124),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u57 Z3029 57),Z6538,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,(R Z4982 u96 96),(R Z7755 u108 108),Z599⟩,⟨Z1464,Z5444,Z1464,Z1464⟩,⟨Z2432,Z5980,Z2432,Z2432⟩,⟨Z3382,(R Z6859 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z882,(R Z5093 u84 84),Z882,Z882⟩,⟨Z1736,Z5581,Z1736,Z1736⟩,⟨Z2652,(R Z6154 u108 108),Z2652,Z2652⟩,⟨Z3593,Z7036,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,Z7292,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u85 85),(R Z5220 u124 124),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1968,(R Z5700 u124 124),Z1968,Z1968⟩,⟨(R Z2873 u127 127),Z6370,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4595,(R Z7593 u108 108),(R u65 Z427 65)⟩,⟨Z1338,(R Z5361 u124 124),Z1338,Z1338⟩,⟨Z2248,(R Z5830 u124 124),Z2248,Z2248⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6608,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z647,Z5014,Z7796,Z647⟩,⟨(R Z1547 u96 96),(R Z5492 u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6024,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩,⟨⟨Z919,(R (R Z5116 u84 84) u96 96),Z919,Z919⟩,⟨Z1759,(R Z5601 u96 96),Z1759,Z1759⟩,⟨Z2675,Z6192,Z2675,Z2675⟩,⟨Z3647,(R Z7072 u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7171,(R u1 Z12 1)⟩,⟨Z976,(R (R Z5147 u84 84) u127 127),Z976,Z976⟩,⟨(R u40 Z1829 40),(R (R Z5624 u96 96) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2716 u84 84) u124 124),Z6244,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4150 u84 84),Z7376,(R Z269 u8 8)⟩,⟨Z1187,(R Z5257 u127 127),Z1187,Z1187⟩,⟨(R u57 Z2093 57),Z5754,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2941 57),(R Z6436 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z486,(R Z4915 u84 84),(R (R Z7683 u85 85) u108 108),Z486⟩,⟨Z1379,(R Z5414 u127 127),Z1379,Z1379⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6713,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z704 u80 80),(R Z5054 u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1605 u127 127),(R (R Z5519 u96 96) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2563,Z6070,Z2563,Z2563⟩,⟨Z3505,(R Z6940 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R Z7229 u85 85),(R u65 Z29 65)⟩,⟨Z994,(R Z5169 u84 84),Z994,Z994⟩,⟨Z1879,(R Z5644 u96 96),Z1879,Z1879⟩,⟨(R u126 Z2800 126),(R Z6294 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4368 u127 127),(R Z7458 u80 80),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5302 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5784 u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),(R Z6490 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z538,(R Z4953 u96 96),(R Z7727 u108 108),Z538⟩,⟨Z1401,(R Z5431 u96 96),Z1401,Z1401⟩,⟨Z2402,Z5954,Z2402,Z2402⟩,⟨Z3351,(R Z6814 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R Z5078 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5559,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6114,Z2613,Z2613⟩,⟨Z3550,(R Z6988 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,Z7264,(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5188 u84 84) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,(R Z5678 u124 124),Z1923,Z1923⟩,⟨Z2838,(R Z6340 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4466 u96 96) u127 127),(R Z7527 u108 108),(R u71 Z366 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5342 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2228,(R Z5809 u124 124),Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z6558,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z618,(R Z4986 u96 96),(R Z7765 u108 108),Z618⟩,⟨Z1485,Z5454,Z1485,Z1485⟩,⟨(R Z2450 u127 127),Z5990,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3388,(R Z6886 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z899,(R Z5097 u84 84),Z899,Z899⟩,⟨Z1743,(R Z5585 u127 127),Z1743,Z1743⟩,⟨(R Z2662 u99 99),Z6164,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3610,Z7044,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3858,(R Z7299 u80 80),(R (R Z164 u3 3) u8 8)⟩,⟨(R u7 Z1135 7),Z5226,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u104 104),(R Z5704 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,(R Z6386 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z436,Z4640,(R Z7601 u108 108),Z436⟩,⟨Z1346,Z5375,Z1346,Z1346⟩,⟨Z2256,(R Z5834 u127 127),Z2256,Z2256⟩,⟨(R u126 Z3204 126),Z6628,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,Z5021,(R Z7814 u108 108),Z652⟩,⟨Z1557,Z5499,Z1557,Z1557⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z6032,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3447,Z6909,Z3447,Z3447⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z5120 u84 84) u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1763,(R (R Z5606 u96 96) u124 124),Z1763,Z1763⟩,⟨Z2679,Z6200,Z2679,Z2679⟩,⟨Z3663,(R (R Z7078 u80 80) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R Z7184 u108 108),(R u1 Z16 1)⟩,⟨Z980,(R Z5152 u84 84),Z980,Z980⟩,⟨(R u40 Z1835 40),(R (R Z5630 u96 96) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2735,Z6254,Z2735,Z2735⟩⟩,⟨⟨Z287,(R Z4179 u84 84),Z7396,Z287⟩,⟨Z1197,Z5277,Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R Z5760 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6448,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z4920 u84 84) u127 127),Z7688,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1387,(R Z5418 u96 96),Z1387,Z1387⟩,⟨Z2347,(R Z5859 u127 127),Z2347,Z2347⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6719 u85 85),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5063 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R Z5530 u124 124),Z1614,Z1614⟩,⟨(R Z2584 u58 58),(R Z6088 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3519,Z6948,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,Z7239,(R u65 Z33 65)⟩,⟨Z1032,(R Z5173 u84 84),Z1032,Z1032⟩,⟨(R Z1895 u39 39),(R (R Z5648 u96 96) u124 124),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u126 Z2809 126),(R (R Z6304 u80 80) u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4408,(R (R Z7475 u80 80) u108 108),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5308 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u108 108),Z5789,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z2964 121),Z6504,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4965 u127 127),Z7732,(R u76 Z580 76)⟩,⟨Z1409,(R Z5435 u96 96),Z1409,Z1409⟩,⟨(R Z2422 u39 39),Z5962,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨Z3357,(R Z6835 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z847 65),(R Z5082 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5564 u124 124),Z1712,Z1712⟩,⟨(R u35 Z2630 35),(R Z6122 u85 85),(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3568,(R Z6997 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7271,(R u65 Z67 65)⟩,⟨Z1115,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1115,Z1115⟩,⟨Z1931,Z5687,Z1931,Z1931⟩,⟨(R Z2849 u39 39),Z6350,(R Z2849 u39 39),(R Z2849 u39 39)⟩⟩,⟨⟨(R u1 Z392 1),Z4500,(R Z7568 u85 85),(R u1 Z392 1)⟩,⟨Z1316,(R Z5346 u96 96),Z1316,Z1316⟩,⟨(R Z2238 u108 108),(R Z5815 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3069 u124 124) u127 127),Z6568,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R Z625 u15 15),Z4995,Z7774,(R Z625 u15 15)⟩,⟨(R Z1498 u85 85),(R Z5471 u124 124),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2454,Z6000,Z2454,Z2454⟩,⟨Z3415,Z6890,Z3415,Z3415⟩⟩,⟨⟨Z910,(R Z5106 u84 84),Z910,Z910⟩,⟨Z1750,(R Z5589 u96 96),Z1750,Z1750⟩,⟨Z2666,(R Z6174 u80 80),Z2666,Z2666⟩,⟨Z3632,(R Z7056 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3863,(R Z7305 u80 80),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5236 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5715 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 (R u40 Z2895 40) 64),Z6396,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4688 u124 124),Z7631,(R Z462 u12 12)⟩,⟨Z1355,Z5385,Z1355,Z1355⟩,⟨(R Z2267 u12 12),Z5838,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3208 126),Z6668,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z663,Z5029,(R Z7839 u108 108),Z663⟩,⟨Z1568,(R Z5505 u127 127),Z1568,Z1568⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3469,Z6916,Z3469,Z3469⟩⟩,⟨⟨Z958,(R (R Z5124 u84 84) u96 96),Z958,Z958⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R Z5610 u96 96),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨Z2683,(R Z6218 u108 108),Z2683,Z2683⟩,⟨Z3674,Z7119,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7191 u80 80),(R u65 Z21 65)⟩,⟨Z984,(R Z5157 u84 84),Z984,Z984⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z5635 u96 96),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6262,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4248 u124 124),(R (R Z7440 u80 80) u108 108),Z293⟩,⟨(R Z1206 u8 8),Z5287,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u121 Z2125 121),Z5771,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),(R Z6460 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4928,Z7697,(R u76 Z520 76)⟩,⟨Z1391,Z5422,Z1391,Z1391⟩,⟨(R u126 Z2384 126),(R Z5864 u124 124),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,(R Z6760 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z774,(R Z5068 u84 84),Z774,Z774⟩,⟨(R u64 Z1624 64),(R Z5541 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2596,Z6096,Z2596,Z2596⟩,⟨Z3525,(R Z6959 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,Z7246,(R u1 Z37 1)⟩,⟨Z1047,(R Z5180 u84 84),Z1047,Z1047⟩,⟨Z1903,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1903,Z1903⟩,⟨(R u126 Z2816 126),(R Z6314 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4432 u96 96),(R (R Z7485 u80 80) u108 108),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R (R Z5312 u124 124) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u108 108),(R Z5795 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3019 57),Z6528,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z4977 u124 124),Z7740,(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1447,(R Z5439 u96 96),Z1447,Z1447⟩,⟨(R (R Z2427 u15 15) u39 39),(R Z5972 u80 80),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3375,(R Z6844 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z864,(R (R Z5086 u84 84) u124 124),Z864,Z864⟩,⟨Z1729,Z5577,Z1729,Z1729⟩,⟨Z2643,Z6134,Z2643,Z2643⟩,⟨Z3574,Z7014,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R Z7287 u108 108),(R u65 Z71 65)⟩,⟨(R Z1123 u85 85),(R Z5206 u124 124),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1956,Z5695,Z1956,Z1956⟩,⟨Z2855,Z6360,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z418 65),Z4568,(R Z7584 u108 108),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5350 u96 96) u124 124),Z1328,Z1328⟩,⟨Z2243,(R Z5822 u127 127),Z2243,Z2243⟩,⟨Z3091,(R Z6588 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z637,Z5008,(R Z7791 u108 108),Z637⟩,⟨(R u126 Z1536 126),(R Z5479 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u40 Z2463 40),(R Z6016 u108 108),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3425,Z6895,Z3425,Z3425⟩⟩,⟨⟨(R Z914 u84 84),(R Z5112 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1755,(R (R Z5596 u96 96) u124 124),Z1755,Z1755⟩,⟨Z2670,Z6182,Z2670,Z2670⟩,⟨Z3641,Z7062,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R Z7340 u85 85),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5242 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R Z5736 u124 124),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨Z2917,(R Z6404 u85 85),Z2917,Z2917⟩⟩,⟨⟨Z476,(R Z4716 u124 124),(R Z7646 u85 85),Z476⟩,⟨Z1364,(R Z5396 u127 127),Z1364,Z1364⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5842 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 Z3220 64),(R Z6694 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z685,(R Z5040 u124 124),Z685,Z685⟩,⟨(R Z1578 u15 15),(R Z5511 u96 96),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2541 121),Z6048,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3473,Z6924,Z3473,Z3473⟩⟩,⟨⟨(R Z967 u84 84),(R Z5131 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u35 Z1819 35) 40),(R Z5614 u96 96),(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨Z2689,Z6226,Z2689,Z2689⟩,⟨Z3689,Z7135,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,Z7161,(R u1 Z5 1)⟩,⟨Z973,(R (R Z5137 u84 84) u127 127),Z973,Z973⟩,⟨(R u40 (R u35 Z1825 35) 40),(R Z5619 u96 96),(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨Z2704,Z6238,Z2704,Z2704⟩⟩,⟨⟨Z247,(R Z4123 u84 84),(R Z7358 u108 108),Z247⟩,⟨(R u71 Z1174 71),Z5249,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5749 u127 127),Z2083,Z2083⟩,⟨(R (R Z2930 u104 104) u128 128),Z6420,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4908 u84 84) u96 96),(R Z7658 u85 85),(R u76 Z481 76)⟩,⟨Z1375,Z5409,Z1375,Z1375⟩,⟨Z2330,(R Z5850 u124 124),Z2330,Z2330⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6704,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z701 u80 80),Z5051,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5516 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2550 121),Z6060,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R Z6936 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R Z7201 u80 80),(R u65 Z26 65)⟩,⟨Z989,(R (R Z5163 u84 84) u124 124),Z989,Z989⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5641 u96 96) u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2769 u85 85),Z6284,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z298,(R Z4319 u96 96),(R (R Z7449 u80 80) u108 108),Z298⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5297 u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2151,(R Z5777 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2957 121),(R Z6484 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4950 u124 124),(R Z7708 u108 108),(R u76 Z529 76)⟩,⟨Z1396,Z5427,Z1396,Z1396⟩,⟨(R u126 Z2393 126),(R Z5870 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,Z6796,Z3328,Z3328⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R Z5075 u84 84) u96 96),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5556,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2610,Z6108,Z2610,Z2610⟩,⟨Z3546,(R Z6967 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,Z7257,(R u1 Z42 1)⟩,⟨Z1082,(R (R Z5185 u84 84) u124 124),Z1082,Z1082⟩,⟨Z1920,(R Z5670 u124 124),Z1920,Z1920⟩,⟨Z2830,(R (R Z6334 u80 80) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),(R Z4459 u96 96),Z7512,(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z5339 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u35 Z2200 35),(R Z5801 u127 127),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u57 Z3030 57),Z6546,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z605,(R Z4983 u96 96),Z7757,Z605⟩,⟨(R (R Z1469 u30 30) u61 61),Z5447,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2434,(R Z5982 u85 85),Z2434,Z2434⟩,⟨Z3384,(R Z6879 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z887,(R Z5094 u84 84),Z887,Z887⟩,⟨Z1739,(R Z5582 u124 124),Z1739,Z1739⟩,⟨Z2657,(R Z6156 u108 108),Z2657,Z2657⟩,⟨Z3595,Z7037,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3839,(R (R Z7295 u80 80) u85 85),Z141⟩,⟨Z1128,(R Z5221 u127 127),Z1128,Z1128⟩,⟨Z1969,(R Z5701 u127 127),Z1969,Z1969⟩,⟨(R Z2875 u127 127),Z6372,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4624,Z7594,(R u65 Z428 65)⟩,⟨Z1339,(R Z5371 u124 124),Z1339,Z1339⟩,⟨Z2250,(R Z5831 u127 127),Z2250,Z2250⟩,⟨(R u126 Z3197 126),(R Z6614 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z649,Z5015,(R Z7804 u108 108),Z649⟩,⟨Z1553,(R Z5493 u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6026,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3443,Z6901,Z3443,Z3443⟩⟩,⟨⟨Z926,(R (R Z5117 u84 84) u96 96),Z926,Z926⟩,⟨Z1760,(R Z5603 u96 96),Z1760,Z1760⟩,⟨Z2676,Z6194,Z2676,Z2676⟩,⟨Z3649,(R Z7073 u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,Z7172,(R u1 Z13 1)⟩,⟨Z977,(R Z5148 u84 84),Z977,Z977⟩,⟨(R u40 Z1830 40),(R Z5625 u96 96),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2717 u84 84) u124 124),(R Z6246 u85 85),(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4152 u84 84),(R Z7392 u108 108),(R Z270 u8 8)⟩,⟨Z1191,(R Z5266 u124 124),Z1191,Z1191⟩,⟨(R u57 Z2095 57),Z5755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z6440,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z491,(R Z4916 u84 84),(R (R Z7684 u85 85) u108 108),Z491⟩,⟨Z1381,(R Z5415 u124 124),Z1381,Z1381⟩,⟨Z2342,(R Z5855 u124 124),Z2342,Z2342⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6715,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5056 u124 124) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1611,(R (R Z5520 u96 96) u127 127),Z1611,Z1611⟩,⟨Z2576,Z6078,Z2576,Z2576⟩,⟨Z3509,(R (R Z6942 u80 80) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7236 u85 85),(R u65 Z30 65)⟩,⟨Z996,(R (R Z5170 u84 84) u124 124),Z996,Z996⟩,⟨Z1888,(R (R Z5645 u96 96) u124 124),Z1888,Z1888⟩,⟨(R u126 Z2803 126),(R Z6296 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4371 u96 96),(R Z7459 u80 80),(R u71 Z320 71)⟩,⟨Z1235,Z5304,Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5786 u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R Z6492 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z545,Z4955,(R Z7728 u108 108),Z545⟩,⟨Z1403,(R Z5432 u96 96),Z1403,Z1403⟩,⟨Z2404,Z5956,Z2404,Z2404⟩,⟨Z3352,(R Z6828 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),(R Z5079 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5561,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u35 Z2619 35),Z6116,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3551,Z6992,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,Z7266,(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5189 u84 84) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,(R Z5679 u127 127),Z1924,Z1924⟩,⟨Z2840,(R Z6342 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4467 u96 96) u127 127),Z7529,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5343 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2234,(R Z5810 u127 127),Z2234,Z2234⟩,⟨(R u121 Z3058 121),Z6560,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4987 u96 96),Z7767,(R Z620 u15 15)⟩,⟨(R Z1495 u85 85),(R Z5462 u124 124),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2451 u127 127),Z5992,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3390,Z6887,Z3390,Z3390⟩⟩,⟨⟨Z907,(R (R Z5100 u84 84) u124 124),Z907,Z907⟩,⟨Z1744,(R (R Z5586 u124 124) u127 127),Z1744,Z1744⟩,⟨(R Z2663 u99 99),Z6168,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3611,(R Z7049 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),Z3859,(R Z7301 u80 80),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R u7 Z1137 7),Z5227,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u104 104),(R Z5705 u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2884 40),Z6390,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z440,(R Z4644 u124 124),(R Z7608 u108 108),Z440⟩,⟨Z1347,(R Z5380 u124 124),Z1347,Z1347⟩,⟨Z2259,(R Z5835 u124 124),Z2259,Z2259⟩,⟨(R u126 Z3205 126),(R Z6658 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z653,Z5022,Z7816,Z653⟩,⟨Z1558,(R Z5501 u124 124),Z1558,Z1558⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),Z6034,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3449,Z6911,Z3449,Z3449⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z5121 u84 84) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1764,(R (R Z5607 u96 96) u127 127),Z1764,Z1764⟩,⟨Z2680,Z6202,Z2680,Z2680⟩,⟨Z3666,(R Z7080 u80 80),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,Z7186,(R u1 Z17 1)⟩,⟨Z981,(R Z5154 u84 84),Z981,Z981⟩,⟨(R u40 Z1836 40),(R (R Z5631 u96 96) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2738,Z6256,Z2738,Z2738⟩⟩,⟨⟨Z288,(R (R Z4182 u84 84) u124 124),(R Z7413 u80 80),Z288⟩,⟨Z1200,Z5278,Z1200,Z1200⟩,⟨(R u121 Z2119 121),(R Z5766 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2949 121),(R Z6452 u85 85),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4924 u96 96),(R Z7693 u108 108),(R (R Z517 u3 3) u12 12)⟩,⟨Z1388,Z5419,Z1388,Z1388⟩,⟨(R u126 Z2377 126),(R Z5860 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6732,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5064 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u64 Z1615 64),(R Z5531 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6090,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3521,Z6949,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,Z7240,(R u65 Z34 65)⟩,⟨Z1038,(R Z5174 u84 84),Z1038,Z1038⟩,⟨(R Z1897 u39 39),(R (R Z5649 u96 96) u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 Z2812 126),(R Z6308 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u124 124),(R Z7477 u80 80),(R u71 Z325 71)⟩,⟨(R u121 Z1265 121),(R Z5309 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u108 108),Z5791,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6512,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4966 u96 96),Z7733,(R u76 Z586 76)⟩,⟨Z1412,(R Z5436 u96 96),Z1412,Z1412⟩,⟨(R (R Z2423 u15 15) u39 39),Z5964,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3359,Z6839,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R Z5083 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5565 u127 127),Z1723,Z1723⟩,⟨(R u35 Z2632 35),(R Z6124 u85 85),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3569,Z6999,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R Z7279 u108 108),(R u65 Z68 65)⟩,⟨Z1116,Z5199,Z1116,Z1116⟩,⟨(R u40 Z1937 40),(R Z5691 u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2850 u39 39),Z6352,(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R Z7577 u85 85),(R u1 Z398 1)⟩,⟨Z1317,(R Z5347 u96 96),Z1317,Z1317⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5816 u124 124) u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u64 Z3088 64),Z6572,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z626,Z4998,Z7775,Z626⟩,⟨(R Z1499 u85 85),(R Z5472 u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u40 Z2459 40),Z6006,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3420,Z6891,Z3420,Z3420⟩⟩,⟨⟨(R Z911 u84 84),(R Z5107 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1752,(R Z5591 u96 96),Z1752,Z1752⟩,⟨Z2667,(R Z6176 u80 80),Z2667,Z2667⟩,⟨Z3633,Z7058,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z7322,Z194⟩,⟨(R u7 Z1145 7),(R Z5237 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5716 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u40 Z2897 40),Z6398,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4702 u124 124),(R Z7634 u85 85),(R u76 Z467 76)⟩,⟨Z1358,(R Z5388 u124 124),Z1358,Z1358⟩,⟨Z2295,Z5839,Z2295,Z2295⟩,⟨(R u126 Z3209 126),Z6672,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5034 u124 124),(R Z7849 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1571,(R Z5506 u124 124),Z1571,Z1571⟩,⟨(R u57 Z2518 57),(R Z6042 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3470,(R Z6920 u85 85),Z3470,Z3470⟩⟩,⟨⟨Z961,(R (R (R Z5125 u84 84) u96 96) u124 124),Z961,Z961⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),(R Z5611 u96 96),(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨Z2684,(R Z6220 u108 108),Z2684,Z2684⟩,⟨Z3675,(R Z7124 u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7194 u80 80),(R u65 Z22 65)⟩,⟨Z985,(R Z5158 u84 84),Z985,Z985⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R Z5636 u96 96) u124 124),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6264,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4252 u127 127),(R Z7441 u80 80),Z294⟩,⟨(R Z1207 u8 8),Z5288,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u121 Z2126 121),(R Z5772 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),(R Z6464 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4929,(R Z7701 u108 108),(R u76 Z522 76)⟩,⟨Z1392,Z5423,Z1392,Z1392⟩,⟨(R u126 Z2386 126),(R Z5866 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3320,(R Z6764 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5069 u84 84),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u64 Z1626 64),(R Z5549 u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2602,Z6098,Z2602,Z2602⟩,⟨Z3530,Z6961,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,Z7247,(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5181 u84 84) u124 124),Z1049,Z1049⟩,⟨Z1909,(R Z5661 u124 124),Z1909,Z1909⟩,⟨(R u126 Z2818 126),(R Z6316 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4440 u96 96),(R Z7488 u80 80),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R Z5314 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z5796,Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z6532,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4978 u127 127),Z7742,(R (R u76 Z596 76) u108 108)⟩,⟨Z1458,(R Z5440 u96 96),Z1458,Z1458⟩,⟨Z2428,Z5974,Z2428,Z2428⟩,⟨Z3376,Z6846,Z3376,Z3376⟩⟩,⟨⟨Z875,(R (R Z5087 u84 84) u127 127),Z875,Z875⟩,⟨Z1730,Z5578,Z1730,Z1730⟩,⟨Z2644,Z6136,Z2644,Z2644⟩,⟨Z3575,Z7025,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3830,(R Z7288 u108 108),Z87⟩,⟨(R Z1124 u85 85),(R Z5207 u127 127),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1957,(R Z5696 u124 124),Z1957,Z1957⟩,⟨Z2857,Z6362,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),(R Z4582 u124 124),Z7588,(R u65 Z421 65)⟩,⟨Z1331,(R (R Z5351 u96 96) u127 127),Z1331,Z1331⟩,⟨Z2244,(R Z5826 u124 124),Z2244,Z2244⟩,⟨(R Z3095 u58 58),Z6592,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z641,(R Z5010 u124 124),(R Z7792 u108 108),Z641⟩,⟨(R u126 Z1544 126),(R Z5480 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u64 (R u40 Z2471 40) 64),Z6018,(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,⟨Z3427,(R Z6897 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z915,(R (R Z5113 u84 84) u124 124),Z915,Z915⟩,⟨Z1756,(R (R Z5597 u96 96) u127 127),Z1756,Z1756⟩,⟨Z2671,Z6184,Z2671,Z2671⟩,⟨Z3642,(R Z7064 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R Z7341 u85 85),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5243 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R Z5737 u127 127),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6408,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4722 u124 124),(R (R Z7648 u85 85) u108 108),(R u76 Z477 76)⟩,⟨Z1365,(R Z5401 u124 124),Z1365,Z1365⟩,⟨(R (R Z2318 u46 46) u61 61),Z5844,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 Z3221 64),(R Z6696 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z686,(R Z5041 u127 127),Z686,Z686⟩,⟨(R Z1579 u15 15),(R Z5512 u96 96),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 Z2542 121),Z6050,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3475,Z6926,Z3475,Z3475⟩⟩,⟨⟨(R Z968 u84 84),(R Z5132 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u35 Z1820 35),(R (R Z5615 u96 96) u124 124),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2691,Z6228,Z2691,Z2691⟩,⟨Z3690,(R Z7141 u108 108),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R Z7168 u108 108),(R u1 Z6 1)⟩,⟨Z974,(R Z5143 u84 84),Z974,Z974⟩,⟨(R u35 Z1827 35),(R Z5622 u96 96),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R Z2713 u124 124),Z6240,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z267,(R Z4128 u84 84),Z7364,Z267⟩,⟨(R u71 Z1175 71),Z5250,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5750 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4909 u84 84),(R (R Z7674 u85 85) u108 108),(R u76 Z482 76)⟩,⟨Z1376,(R Z5410 u124 124),Z1376,Z1376⟩,⟨Z2332,(R Z5851 u127 127),Z2332,Z2332⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6708,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z702 u80 80),(R Z5052 u124 124),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5517 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z6062,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,(R Z6937 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,Z7217,(R u65 Z27 65)⟩,⟨Z990,(R (R Z5164 u84 84) u127 127),Z990,Z990⟩,⟨Z1871,(R (R Z5642 u96 96) u127 127),Z1871,Z1871⟩,⟨(R Z2770 u85 85),Z6288,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u39 39),(R Z4320 u96 96),(R Z7451 u80 80),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u39 39)⟩,⟨(R Z1231 u84 84),Z5299,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5781 u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),(R Z6486 u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z531,(R Z4951 u127 127),Z7709,Z531⟩,⟨Z1398,(R Z5429 u124 124),Z1398,Z1398⟩,⟨(R u126 Z2394 126),(R (R Z5871 u124 124) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,(R Z6802 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z811,(R Z5076 u84 84),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5557 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6110 u80 80),Z2611,Z2611⟩,⟨Z3547,(R Z6976 u85 85),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R Z7261 u108 108),(R u1 Z44 1)⟩,⟨Z1088,(R (R Z5186 u84 84) u127 127),Z1088,Z1088⟩,⟨Z1921,(R Z5671 u127 127),Z1921,Z1921⟩,⟨Z2834,(R (R Z6336 u80 80) u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4462 u96 96) u124 124),(R Z7518 u108 108),(R u71 Z361 71)⟩,⟨Z1282,(R Z5340 u96 96),Z1282,Z1282⟩,⟨(R u35 Z2206 35),Z5802,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R u57 Z3032 57),Z6548,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z606,(R Z4984 u96 96),(R Z7763 u108 108),Z606⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5452 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),(R Z5984 u85 85),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨Z895,(R Z5095 u84 84),Z895,Z895⟩,⟨Z1740,(R Z5583 u127 127),Z1740,Z1740⟩,⟨(R Z2660 u99 99),Z6160,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3606,(R Z7038 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z3840,(R Z7297 u80 80),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1129,(R Z5222 u96 96),Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z5702,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2876 u127 127),Z6378,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4630,Z7595,(R u65 Z430 65)⟩,⟨Z1340,(R Z5372 u127 127),Z1340,Z1340⟩,⟨Z2253,Z5832,Z2253,Z2253⟩,⟨(R u126 Z3198 126),Z6620,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z650,(R Z5019 u124 124),(R Z7812 u108 108),Z650⟩,⟨Z1554,(R Z5497 u124 124),Z1554,Z1554⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6028,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3445,(R Z6902 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z5118 u84 84) u96 96),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1761,(R Z5604 u96 96),Z1761,Z1761⟩,⟨Z2677,Z6196,Z2677,Z2677⟩,⟨Z3651,(R Z7074 u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7173 u80 80),(R u1 Z14 1)⟩,⟨Z978,(R Z5150 u84 84),Z978,Z978⟩,⟨(R u40 Z1831 40),(R Z5628 u96 96),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2718 u84 84) u124 124),(R Z6248 u85 85),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4168 u84 84),(R Z7393 u108 108),(R Z273 u8 8)⟩,⟨Z1193,Z5268,Z1193,Z1193⟩,⟨(R u121 Z2112 121),Z5758,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z6444,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R Z4918 u84 84),(R Z7686 u85 85),Z493⟩,⟨Z1384,(R Z5416 u127 127),Z1384,Z1384⟩,⟨Z2344,(R Z5856 u127 127),Z2344,Z2344⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6716 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5057 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1612,Z5524,Z1612,Z1612⟩,⟨(R (R Z2581 u54 54) u58 58),Z6080,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3515,(R Z6944 u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7237 u85 85),(R u65 Z31 65)⟩,⟨Z1025,(R (R Z5171 u84 84) u127 127),Z1025,Z1025⟩,⟨(R Z1893 u39 39),(R (R Z5646 u96 96) u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u126 Z2806 126),(R Z6300 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4372 u96 96),(R (R Z7464 u80 80) u108 108),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R Z5305 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,(R Z5787 u127 127),Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z6496,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4959,(R Z7729 u108 108),(R u76 Z574 76)⟩,⟨Z1405,(R Z5433 u96 96),Z1405,Z1405⟩,⟨Z2407,Z5958,Z2407,Z2407⟩,⟨Z3353,Z6829,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R Z5080 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5562,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u35 Z2623 35),Z6118,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3563,Z6993,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R Z7268 u108 108),(R u65 Z65 65)⟩,⟨Z1113,(R (R Z5190 u84 84) u124 124),Z1113,Z1113⟩,⟨(R u40 Z1925 40),(R Z5685 u124 124),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2846 u39 39),(R Z6344 u80 80),(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨Z387,(R (R Z4468 u96 96) u127 127),Z7531,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5344 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5811,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u121 Z3059 121),Z6562,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4989 u96 96) u124 124),Z7768,(R Z621 u15 15)⟩,⟨Z1496,(R Z5463 u127 127),Z1496,Z1496⟩,⟨(R Z2452 u127 127),Z5996,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3412,Z6888,Z3412,Z3412⟩⟩,⟨⟨Z908,(R (R Z5101 u84 84) u127 127),Z908,Z908⟩,⟨Z1746,(R Z5587 u96 96),Z1746,Z1746⟩,⟨(R Z2664 u99 99),Z6170,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3613,Z7051,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3861,(R (R Z7303 u80 80) u108 108),(R u76 Z182 76)⟩,⟨(R u7 Z1139 7),(R Z5233 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R Z5706 u127 127),Z1975,Z1975⟩,⟨(R u64 (R u40 Z2886 40) 64),Z6392,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨Z459,Z4652,Z7610,Z459⟩,⟨Z1349,(R Z5381 u127 127),Z1349,Z1349⟩,⟨(R Z2264 u12 12),(R Z5836 u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3206 126),(R Z6660 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z654,(R Z5027 u124 124),(R Z7837 u108 108),Z654⟩,⟨Z1560,(R Z5502 u127 127),Z1560,Z1560⟩,⟨Z2507,Z6036,Z2507,Z2507⟩,⟨Z3456,(R Z6913 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5122 u84 84) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u35 Z1773 35),(R Z5608 u96 96),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2681,Z6204,Z2681,Z2681⟩,⟨Z3671,Z7097,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3729,Z7187,(R (R u1 Z18 1) u3 3)⟩,⟨Z982,(R (R Z5155 u84 84) u124 124),Z982,Z982⟩,⟨(R u40 Z1837 40),(R Z5632 u96 96),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6258,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R (R Z4184 u84 84) u124 124),(R (R (R Z7430 u80 80) u85 85) u108 108),Z289⟩,⟨(R Z1203 u8 8),Z5280,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u121 Z2121 121),(R Z5767 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2950 121),(R Z6454 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4925,Z7695,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1389,Z5420,Z1389,Z1389⟩,⟨(R u126 Z2380 126),(R Z5861 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3317,(R Z6733 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),(R Z5065 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1616 64),Z5534,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6092,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3522,Z6950,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3780,(R Z7244 u108 108),Z35⟩,⟨Z1044,(R (R Z5176 u84 84) u124 124),Z1044,Z1044⟩,⟨Z1898,(R (R Z5650 u96 96) u124 124),Z1898,Z1898⟩,⟨(R u126 Z2813 126),(R Z6310 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4420 u127 127),(R (R Z7483 u80 80) u108 108),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),(R Z5310 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2186 u108 108),Z5792,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6520 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4968,Z7735,(R (R u76 Z593 76) u80 80)⟩,⟨(R u76 Z1423 76),(R Z5437 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2425 u15 15) u39 39),Z5968,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3372,Z6840,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),(R Z5084 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z5571 u127 127),Z1724,Z1724⟩,⟨Z2635,Z6128,Z2635,Z2635⟩,⟨Z3570,Z7003,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7280,(R u65 Z69 65)⟩,⟨Z1119,Z5204,Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5692 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,(R Z6354 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z402 1),(R Z4548 u124 124),Z7578,(R u1 Z402 1)⟩,⟨Z1322,(R Z5348 u96 96),Z1322,Z1322⟩,⟨(R (R Z2240 u99 99) u108 108),Z5819,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u64 Z3089 64),Z6580,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z632,(R Z5000 u124 124),(R Z7783 u108 108),Z632⟩,⟨(R u126 Z1533 126),Z5473,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2461,Z6008,Z2461,Z2461⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨(R Z912 u84 84),(R Z5108 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1753,(R Z5592 u96 96),Z1753,Z1753⟩,⟨Z2668,Z6178,Z2668,Z2668⟩,⟨Z3635,Z7059,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R Z7333 u85 85),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5238 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5730 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,Z6400,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z469 76),(R Z4704 u124 124),(R (R Z7639 u85 85) u108 108),(R u76 Z469 76)⟩,⟨Z1359,(R Z5389 u127 127),Z1359,Z1359⟩,⟨Z2308,Z5840,Z2308,Z2308⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6690 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5036,(R Z7850 u108 108),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1574 u15 15),(R (R Z5508 u124 124) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2535 121),(R Z6044 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,Z6922,Z3471,Z3471⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R Z5612 u96 96),(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨Z2685,Z6222,Z2685,Z2685⟩,⟨Z3677,Z7126,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R (R Z7198 u80 80) u108 108),(R u65 Z23 65)⟩,⟨Z986,(R Z5160 u84 84),Z986,Z986⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5637 u96 96) u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2757,Z6272,Z2757,Z2757⟩⟩,⟨⟨Z295,Z4256,(R Z7442 u80 80),Z295⟩,⟨Z1212,(R Z5290 u124 124),Z1212,Z1212⟩,⟨(R u121 Z2128 121),(R Z5773 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2954 121),(R Z6472 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4935 u124 124),Z7702,(R u76 Z523 76)⟩,⟨Z1393,Z5424,Z1393,Z1393⟩,⟨(R u126 Z2388 126),(R Z5867 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3322,(R Z6783 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5071 u84 84) u124 124),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1659,(R Z5550 u127 127),Z1659,Z1659⟩,⟨Z2605,Z6100,Z2605,Z2605⟩,⟨Z3531,Z6962,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,Z7248,(R u1 Z39 1)⟩,⟨Z1076,(R (R Z5182 u84 84) u127 127),Z1076,Z1076⟩,⟨Z1911,Z5663,Z1911,Z1911⟩,⟨Z2825,(R Z6318 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4444 u96 96),Z7491,(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5325 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u35 Z2194 35),Z5797,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R u57 Z3021 57),Z6534,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z4979 u96 96),(R Z7744 u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1459,(R (R Z5441 u96 96) u124 124),Z1459,Z1459⟩,⟨Z2429,Z5976,Z2429,Z2429⟩,⟨Z3378,Z6848,Z3378,Z3378⟩⟩,⟨⟨Z877,(R Z5088 u84 84),Z877,Z877⟩,⟨Z1734,(R Z5579 u124 124),Z1734,Z1734⟩,⟨Z2646,Z6138,Z2646,Z2646⟩,⟨Z3589,(R Z7032 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R Z7289 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u85 85),Z5208,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1959,Z5698,Z1959,Z1959⟩,⟨Z2858,Z6366,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z422 65),(R Z4584 u124 124),Z7589,(R u65 Z422 65)⟩,⟨Z1336,Z5353,Z1336,Z1336⟩,⟨Z2245,Z5828,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6596,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z644,(R Z5011 u127 127),(R Z7793 u108 108),Z644⟩,⟨(R u126 Z1545 126),(R Z5486 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u40 Z2472 40),Z6020,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3428,Z6898,Z3428,Z3428⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5114 u84 84) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1757,(R Z5598 u96 96),Z1757,Z1757⟩,⟨Z2673,(R Z6186 u85 85),Z2673,Z2673⟩,⟨Z3644,Z7066,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R Z7342 u85 85),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5245 u96 96) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),(R Z5741 u124 124),(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨(R Z2926 u128 128),Z6410,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4730 u124 124) u127 127),(R Z7649 u85 85),(R u76 Z478 76)⟩,⟨Z1369,(R Z5402 u127 127),Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5845 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3231,(R Z6698 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z695,(R Z5045 u124 124),Z695,Z695⟩,⟨Z1591,(R Z5513 u96 96),Z1591,Z1591⟩,⟨(R u121 Z2544 121),Z6052,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3489,(R Z6928 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z969,(R Z5133 u84 84),Z969,Z969⟩,⟨(R u35 Z1822 35),(R (R Z5616 u96 96) u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2693,Z6232,Z2693,Z2693⟩,⟨Z3691,Z7143,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7169 u108 108),(R u1 Z7 1)⟩,⟨Z975,(R (R Z5146 u84 84) u124 124),Z975,Z975⟩,⟨(R u35 Z1828 35),(R (R Z5623 u96 96) u124 124),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2714 u84 84) u124 124),Z6242,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4140 u84 84) u96 96),(R Z7366 u108 108),(R Z268 u8 8)⟩,⟨Z1182,(R Z5256 u124 124),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z5752 u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),(R Z6434 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z485,(R Z4914 u84 84),(R Z7676 u85 85),Z485⟩,⟨Z1378,(R Z5413 u124 124),Z1378,Z1378⟩,⟨Z2334,(R (R Z5852 u124 124) u127 127),Z2334,Z2334⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6712,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z703,(R Z5053 u127 127),Z703,Z703⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5518 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2560,Z6068,Z2560,Z2560⟩,⟨Z3503,(R Z6938 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R Z7227 u85 85),(R u65 Z28 65)⟩,⟨Z992,(R Z5167 u84 84),Z992,Z992⟩,⟨Z1877,(R Z5643 u96 96),Z1877,Z1877⟩,⟨(R Z2771 u85 85),Z6292,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4364 u124 124),(R (R Z7457 u80 80) u108 108),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5300,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5783,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),(R Z6488 u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z535,Z4952,Z7721,Z535⟩,⟨Z1399,(R Z5430 u127 127),Z1399,Z1399⟩,⟨Z2401,(R (R Z5872 u124 124) u127 127),Z2401,Z2401⟩,⟨Z3341,Z6808,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R Z5077 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5558 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2612,(R Z6112 u80 80),Z2612,Z2612⟩,⟨Z3548,Z6984,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7263,(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5187 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1922,Z5673,Z1922,Z1922⟩,⟨Z2836,(R Z6338 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4464 u96 96) u124 124),Z7522,(R u71 Z363 71)⟩,⟨Z1288,(R Z5341 u96 96),Z1288,Z1288⟩,⟨(R u35 Z2207 35),Z5808,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u57 Z3033 57),(R Z6554 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,(R Z4985 u96 96),(R Z7764 u108 108),Z609⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5453 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2449,Z5988,Z2449,Z2449⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩,⟨⟨Z897,(R Z5096 u84 84),Z897,Z897⟩,⟨Z1741,(R Z5584 u124 124),Z1741,Z1741⟩,⟨Z2661,Z6162,Z2661,Z2661⟩,⟨Z3609,Z7042,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z3854,(R Z7298 u80 80),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u7 Z1132 7),Z5223,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u104 104),(R Z5703 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2877 u127 127),Z6380,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4632,Z7596,(R u65 Z431 65)⟩,⟨Z1341,Z5373,Z1341,Z1341⟩,⟨Z2254,(R Z5833 u124 124),Z2254,Z2254⟩,⟨(R u126 Z3199 126),Z6622,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z651,(R Z5020 u127 127),(R Z7813 u108 108),Z651⟩,⟨Z1555,(R Z5498 u127 127),Z1555,Z1555⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6030,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3446,Z6906,Z3446,Z3446⟩⟩,⟨⟨(R Z940 u3 3),(R (R Z5119 u84 84) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1762,(R Z5605 u96 96),Z1762,Z1762⟩,⟨Z2678,Z6198,Z2678,Z2678⟩,⟨Z3661,(R Z7076 u80 80),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,Z7177,(R u1 Z15 1)⟩,⟨Z979,(R Z5151 u84 84),Z979,Z979⟩,⟨Z1833,(R Z5629 u96 96),Z1833,Z1833⟩,⟨Z2719,Z6252,Z2719,Z2719⟩⟩,⟨⟨Z285,(R Z4170 u84 84),(R Z7394 u108 108),Z285⟩,⟨Z1195,(R Z5276 u127 127),Z1195,Z1195⟩,⟨(R u121 Z2115 121),(R Z5759 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z6446,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4919 u84 84) u124 124),(R Z7687 u85 85),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1385,(R (R Z5417 u124 124) u127 127),Z1385,Z1385⟩,⟨Z2346,(R Z5858 u124 124),Z2346,Z2346⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6717,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5060 u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u64 Z1613 64),Z5525,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6086 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3517,Z6946,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7238,(R u65 Z32 65)⟩,⟨Z1027,(R Z5172 u84 84),Z1027,Z1027⟩,⟨(R Z1894 u39 39),(R Z5647 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z2807 126),(R (R Z6302 u80 80) u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4392,(R Z7465 u80 80),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),Z5307,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,(R (R Z5788 u124 124) u127 127),Z2180,Z2180⟩,⟨(R u121 Z2963 121),Z6500,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4964 u124 124),Z7730,(R u76 Z575 76)⟩,⟨Z1407,(R Z5434 u96 96),Z1407,Z1407⟩,⟨Z2413,Z5960,Z2413,Z2413⟩,⟨Z3355,Z6831,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R Z5081 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1706 u99 99),Z5563,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u35 Z2625 35),Z6120,(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3564,Z6995,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,Z7269,(R u65 Z66 65)⟩,⟨Z1114,(R (R Z5191 u84 84) u127 127),Z1114,Z1114⟩,⟨(R u40 Z1928 40),(R Z5686 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2848 u39 39),(R Z6348 u80 80),(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R u1 Z389 1),Z4487,Z7543,(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5345 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5814 u124 124),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u121 Z3060 121),Z6566,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4990 u96 96) u127 127),(R Z7772 u108 108),(R Z623 u15 15)⟩,⟨(R Z1497 u85 85),Z5466,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2453 u127 127),Z5998,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3413,(R Z6889 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z909,(R (R Z5102 u84 84) u96 96),Z909,Z909⟩,⟨Z1749,(R Z5588 u96 96),Z1749,Z1749⟩,⟨(R Z2665 u99 99),Z6172,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3620,Z7052,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3862,(R Z7304 u80 80),(R u76 Z185 76)⟩,⟨(R u7 Z1141 7),(R Z5234 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u104 104),(R (R Z5707 u124 124) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u40 Z2888 40),Z6394,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4672 u127 127),(R Z7619 u108 108),(R Z461 u12 12)⟩,⟨Z1352,Z5383,Z1352,Z1352⟩,⟨(R Z2266 u12 12),(R (R Z5837 u124 124) u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3207 126),Z6664,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,(R Z5028 u127 127),(R Z7838 u108 108),Z657⟩,⟨Z1566,(R Z5504 u124 124),Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z6038,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3458,Z6915,Z3458,Z3458⟩⟩,⟨⟨Z954,(R (R Z5123 u84 84) u96 96),Z954,Z954⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),(R Z5609 u96 96),(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨Z2682,Z6212,Z2682,Z2682⟩,⟨Z3672,(R Z7116 u85 85),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R (R Z7190 u80 80) u85 85),(R u65 Z20 65)⟩,⟨Z983,(R (R Z5156 u84 84) u127 127),Z983,Z983⟩,⟨Z1860,(R Z5634 u96 96),Z1860,Z1860⟩,⟨(R (R Z2741 u54 54) u61 61),Z6260,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4195,(R (R Z7432 u80 80) u85 85),Z292⟩,⟨(R Z1205 u8 8),(R Z5284 u127 127),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u121 Z2123 121),Z5768,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),(R Z6456 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4927,Z7696,(R (R Z519 u3 3) u15 15)⟩,⟨Z1390,Z5421,Z1390,Z1390⟩,⟨(R u126 Z2382 126),(R (R Z5862 u124 124) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3318,(R Z6744 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z754 u80 80),(R Z5066 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1623,(R Z5540 u124 124),Z1623,Z1623⟩,⟨Z2590,Z6094,Z2590,Z2590⟩,⟨Z3524,Z6951,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,Z7245,(R u1 Z36 1)⟩,⟨Z1046,(R Z5178 u84 84),Z1046,Z1046⟩,⟨Z1902,(R (R Z5651 u96 96) u127 127),Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R Z6312 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4428 u96 96),(R (R Z7484 u80 80) u108 108),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R Z5311 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R Z5794 u124 124),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6524,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z4971,(R Z7737 u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5438 u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5970 u80 80),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3373,Z6842,Z3373,Z3373⟩⟩,⟨⟨(R Z859 u85 85),(R Z5085 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1726,(R Z5576 u127 127),Z1726,Z1726⟩,⟨Z2640,Z6130,Z2640,Z2640⟩,⟨Z3572,(R Z7012 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,Z7281,(R u65 Z70 65)⟩,⟨Z1121,Z5205,Z1121,Z1121⟩,⟨Z1955,Z5693,Z1955,Z1955⟩,⟨Z2854,(R Z6356 u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z415 65),Z4566,Z7582,(R u65 Z415 65)⟩,⟨Z1325,(R Z5349 u96 96),Z1325,Z1325⟩,⟨(R Z2241 u99 99),(R Z5821 u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 Z3090 64),(R Z6586 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z635,(R Z5001 u127 127),Z7785,Z635⟩,⟨(R u126 Z1535 126),Z5474,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z6014 u108 108),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨(R Z913 u84 84),(R Z5110 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1754,(R Z5595 u96 96),Z1754,Z1754⟩,⟨Z2669,Z6180,Z2669,Z2669⟩,⟨Z3637,Z7060,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R (R Z7339 u85 85) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5239 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5734,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2911,(R Z6402 u85 85),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z470 76),(R Z4707 u127 127),(R Z7643 u85 85),(R u76 Z470 76)⟩,⟨Z1363,(R Z5395 u124 124),Z1363,Z1363⟩,⟨Z2310,(R Z5841 u124 124),Z2310,Z2310⟩,⟨(R u64 Z3219 64),(R Z6692 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z683,Z5037,(R Z7851 u108 108),Z683⟩,⟨(R Z1577 u15 15),(R Z5509 u96 96),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2538 121),Z6046,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3472,Z6923,Z3472,Z3472⟩⟩,⟨⟨(R Z966 u84 84),(R Z5128 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,(R Z5613 u96 96),Z1818,Z1818⟩,⟨Z2686,Z6224,Z2686,Z2686⟩,⟨Z3679,(R Z7133 u108 108),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7199 u80 80),(R u65 Z24 65)⟩,⟨Z987,(R Z5161 u84 84),Z987,Z987⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5638 u96 96),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2766,(R Z6278 u108 108),Z2766,Z2766⟩⟩,⟨⟨Z296,(R Z4264 u96 96),(R Z7443 u80 80),Z296⟩,⟨Z1224,(R Z5291 u127 127),Z1224,Z1224⟩,⟨Z2131,Z5774,Z2131,Z2131⟩,⟨(R u121 Z2955 121),(R (R Z6478 u85 85) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4936 u127 127),Z7703,(R u76 Z525 76)⟩,⟨Z1394,Z5425,Z1394,Z1394⟩,⟨(R u126 Z2390 126),(R (R Z5868 u124 124) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,(R Z6785 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R Z5072 u84 84) u127 127),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z5551,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2607,Z6102,Z2607,Z2607⟩,⟨Z3534,Z6963,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R Z7253 u108 108),(R u1 Z40 1)⟩,⟨Z1077,(R Z5183 u84 84),Z1077,Z1077⟩,⟨Z1914,Z5665,Z1914,Z1914⟩,⟨Z2826,(R Z6320 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),(R Z4448 u96 96),(R Z7497 u108 108),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5326 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z5799,Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z6536,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z4980 u96 96),Z7746,(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1461,(R (R Z5442 u96 96) u127 127),Z1461,Z1461⟩,⟨Z2431,Z5978,Z2431,Z2431⟩,⟨Z3380,(R Z6852 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z879,(R (R Z5089 u84 84) u96 96),Z879,Z879⟩,⟨Z1735,(R Z5580 u127 127),Z1735,Z1735⟩,⟨Z2648,Z6148,Z2648,Z2648⟩,⟨Z3591,(R Z7033 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,Z7291,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u85 85),(R Z5209 u96 96),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1960,Z5699,Z1960,Z1960⟩,⟨(R Z2872 u127 127),Z6368,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4590,Z7591,(R u65 Z424 65)⟩,⟨Z1337,Z5356,Z1337,Z1337⟩,⟨Z2247,Z5829,Z2247,Z2247⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6600,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z646,Z5012,Z7795,Z646⟩,⟨(R u126 Z1546 126),(R Z5487 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 Z2473 64),Z6022,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3430,Z6899,Z3430,Z3430⟩⟩,⟨⟨Z917,(R (R Z5115 u84 84) u96 96),Z917,Z917⟩,⟨Z1758,(R Z5599 u96 96),Z1758,Z1758⟩,⟨Z2674,(R Z6188 u85 85),Z2674,Z2674⟩,⟨Z3645,(R (R Z7070 u80 80) u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,(R Z7349 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5246 u96 96) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R Z5745 u124 124),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6412,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4732 u124 124) u127 127),(R Z7650 u85 85),(R u76 Z479 76)⟩,⟨Z1372,Z5405,Z1372,Z1372⟩,⟨Z2323,(R Z5846 u127 127),Z2323,Z2323⟩,⟨(R Z3237 u61 61),(R Z6700 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z699 u80 80),Z5047,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1600 u96 96),(R Z5514 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2547 121),(R Z6054 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3495,Z6931,Z3495,Z3495⟩⟩,⟨⟨Z971,(R Z5135 u84 84),Z971,Z971⟩,⟨(R u40 (R u35 Z1823 35) 40),(R Z5617 u96 96),(R u40 (R u35 Z1823 35) 40),(R u40 (R u35 Z1823 35) 40)⟩,⟨Z2695,(R Z6234 u80 80),Z2695,Z2695⟩,⟨Z3692,Z7146,Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41410 ok41410)
