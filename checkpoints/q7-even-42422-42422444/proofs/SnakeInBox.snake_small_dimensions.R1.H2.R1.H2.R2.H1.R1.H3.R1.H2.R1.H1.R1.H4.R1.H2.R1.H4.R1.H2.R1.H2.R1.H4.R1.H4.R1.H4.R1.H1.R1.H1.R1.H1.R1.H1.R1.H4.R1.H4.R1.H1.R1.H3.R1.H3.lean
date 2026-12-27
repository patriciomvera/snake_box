import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s16558 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 8633995070778330677320) (lf 548883) (lf 548883)) (lf 1876169) (lf 958565) (lf 1026906485001322524)) (node (node (lf 119307817394327) (lf 792724797103849480) (lf 119307817394327) (lf 119307817394327)) (lf 14966989007) (lf 3162407) (lf 94563771777068)) (node (node (lf 55528894308389) (lf 14497021988) (lf 55528894308389) (lf 55528894308389)) (lf 6376087639) (lf 3359083) (lf 1035927976698888244)) (node (node (lf 16040583343) (lf 1044953874094161990) (lf 16040583343) (lf 16040583343)) (lf 1925227) (lf 100065759117336) (lf 1026920777310191670))) (node (node (node (lf 9887797112474236461066) (lf 1053952272021405768) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 126457663258823) (lf 1693419988264583272) (lf 116553870114856)) (node (node (lf 18143888236565) (lf 127557845188616) (lf 18143888236565) (lf 18143888236565)) (lf 14027432081) (lf 3391803) (lf 8412553061706957799468)) (node (node (lf 57727649128487) (lf 855785095410728998) (lf 57727649128487) (lf 57727649128487)) (lf 6913040483) (lf 3449251) (lf 954873077803057204)) (node (lf 1387172460461703188) (lf 129207784521898) (lf 774704901304713244) (lf 7822320309438543102010))) (node (node (node (lf 2214731785) (lf 1035940072535146572) (lf 2214731785) (lf 2214731785)) (lf 99740291233317385855918090) (lf 3547567) (lf 15301640232)) (node (node (lf 4228112407) (lf 96760244764692) (lf 4228112407) (lf 4228112407)) (lf 1531287650685304852) (lf 3178833) (lf 8633977040986658373676)) (node (node (lf 102266259734699) (lf 999917875941326890) (lf 102266259734699) (lf 102266259734699)) (lf 1892455) (lf 3441023) (lf 1053958868151468084)) (node (lf 12416630936) (lf 16040943847) (lf 100066027552796) (lf 128656283091016))) (node (node (node (lf 46732801187861) (lf 128650914381910) (lf 46732801187861) (lf 46732801187861)) (lf 1495254455284244492) (lf 3293455) (lf 1035944469373550632)) (node (node (lf 88521357631641) (lf 1044936278686892054) (lf 88521357631641) (lf 88521357631641)) (lf 52232909840411) (lf 3473755) (lf 8412697176895033917484)) (node (node (lf 1433647) (lf 1071965575314260038) (lf 1433647) (lf 1433647)) (lf 1908841) (lf 15301640199) (lf 109963377180726)) (node (lf 4228341791) (lf 958547) (lf 7527172387765978988572) (lf 15301640278)))) (node (node (node (node (lf 319495) (lf 954873080219074632) (lf 319495) (lf 319495)) (lf 1876181) (lf 991351) (lf 819749693805658152)) (node (node (lf 1269787) (lf 101166881308680) (lf 1269787) (lf 1269787)) (lf 16040714443) (lf 3309867) (lf 1053936877918650412)) (node (node (lf 56628003282983) (lf 118760006991908) (lf 56628003282983) (lf 56628003282983)) (lf 778271) (lf 3342701) (lf 918836583665713204)) (node (node (lf 1369121227842879504) (lf 1044953874362597450) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 59930565173323) (lf 126454038577176) (lf 981884782378696758))) (node (node (node (lf 81605370723245044590002182) (lf 8634031101774372962380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 44535120453641) (lf 7986864223) (lf 12214255656)) (node (node (lf 1279038238836817932) (lf 122052099080204) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 5839167571) (lf 3162439) (lf 112161729380396)) (node (node (lf 57727112224777) (lf 118759605190694) (lf 57727112224777) (lf 57727112224777)) (lf 15504023779) (lf 3187075) (lf 1035937872303685684)) (node (lf 30239992635415) (lf 7315693645) (lf 7527046286976412385308) (lf 1026922976333447226))) (node (node (node (lf 5436088337) (lf 116556286312532) (lf 5436088337) (lf 5436088337)) (lf 129207314784459) (lf 3227913) (lf 918844280247222312)) (node (node (lf 12819112095) (lf 792724797103849492) (lf 12819112095) (lf 12819112095)) (lf 52232641470535) (lf 3391829) (lf 8412634126500250615852)) (node (node (lf 1417261) (lf 1044936280431722544) (lf 1417261) (lf 1417261)) (lf 61029808136231) (lf 116553870016519) (lf 126450683002932)) (node (lf 1414164371814629418) (lf 131407411994831) (lf 8633895967397272535068) (lf 119860458373196))) (node (node (node (lf 84022336846697872777953286) (lf 1053962167626055770) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5436465227) (lf 3211543) (lf 8053768232)) (node (node (lf 88521290481808) (lf 118759605141536) (lf 88521290481808) (lf 88521290481808)) (lf 1558297154224209946) (lf 3408225) (lf 8634103141776224976940)) (node (node (lf 7449468971) (lf 127557845844072) (lf 7449468971) (lf 7449468971)) (lf 66527500755017) (lf 983047) (lf 119858981978166)) (node (lf 105015911309471) (lf 811091) (lf 8412634117704157593628) (lf 125358956118106)))) (node (node (node (node (lf 9740205152083120300038) (lf 8412697192288196706376) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 56630687883331) (lf 974951) (lf 981879282806915112)) (node (node (lf 102815008792731) (lf 14497021960) (lf 102815008792731) (lf 102815008792731)) (lf 8781650092566125297862) (lf 3309873) (lf 8043600165833586163756)) (node (node (lf 15436464295) (lf 122060286967844) (lf 15436464295) (lf 15436464295)) (lf 14967062686) (lf 3359091) (lf 14227767348)) (node (node (lf 1466419) (lf 8560289163674697580624) (lf 1466419) (lf 1466419)) (lf 13355938164705535475754) (lf 8486457120597125791768) (lf 112162668904506))) (node (node (node (lf 1433759) (lf 1053954470104973388) (lf 1433759) (lf 1433759)) (lf 14027399367) (lf 210014640521278) (lf 1035927976698888232)) (node (node (lf 1286298) (lf 118758664650764) (lf 1286298) (lf 1286298)) (lf 6107619411) (lf 3457353) (lf 125355869110316)) (node (node (lf 1400875) (lf 8191246172719034187814) (lf 1400875) (lf 1400875)) (lf 57731139264549) (lf 3416479) (lf 1026932871938015284)) (node (lf 101717107957927) (lf 1957999) (lf 774704905868115996) (lf 1035930176930496570))) (node (node (node (lf 1543675923) (lf 1026937271326900308) (lf 1543675923) (lf 1543675923)) (lf 128657491853515) (lf 3195149) (lf 1035937872303685672)) (node (node (lf 14966579355) (lf 118760006991892) (lf 14966579355) (lf 14966579355)) (lf 12618104419007622332438) (lf 3539285) (lf 8043735273822407524396)) (node (node (lf 59926403964965) (lf 891817192172601406) (lf 59926403964965) (lf 59926403964965)) (lf 131407277777063) (lf 125351036878855) (lf 1035947767908483124)) (node (lf 102816351084699) (lf 1958097) (lf 112160655638556) (lf 13691191372))) (node (node (node (lf 100066162573463) (lf 91262015406088) (lf 100066162573463) (lf 100066162573463)) (lf 5302214727) (lf 3195163) (lf 1053968763756265512)) (node (node (lf 3422871587) (lf 1044926379994693668) (lf 3422871587) (lf 3422871587)) (lf 122610245001371) (lf 3391845) (lf 1053936878858616876)) (node (node (lf 11879702695) (lf 972886383914434622) (lf 11879702695) (lf 11879702695)) (lf 66527500738601) (lf 119854821228555) (lf 12214796342)) (node (lf 105015575691422) (lf 2023651) (lf 8412670146501176623132) (lf 128658162139236)))) (node (node (node (node (lf 614411) (lf 8634103157169387765832) (lf 614411) (lf 614411)) (lf 127007486189767) (lf 7986798647) (lf 94566053412904)) (node (node (lf 102265185861787) (lf 118760543928328) (lf 102265185861787) (lf 102265185861787)) (lf 5436416017) (lf 3522869) (lf 7379535393577343860780)) (node (node (lf 26940786663461) (lf 1071984262045827108) (lf 26940786663461) (lf 26940786663461)) (lf 23623090256) (lf 3252619) (lf 15435874356)) (node (lf 3959873587) (lf 129207851638955) (lf 918820090991149084) (lf 125356808634426))) (node (node (node (lf 1187857) (lf 981896877006602316) (lf 1187857) (lf 1187857)) (lf 1663051) (lf 3227907) (lf 13690830888)) (node (node (lf 4228128799) (lf 127557845188620) (lf 4228128799) (lf 4228128799)) (lf 6107586579) (lf 3293515) (lf 7527172396562072010796)) (node (node (lf 102816082665643) (lf 8781650069469870669862) (lf 102816082665643) (lf 102816082665643)) (lf 107598678076773038304280612) (lf 3539325) (lf 116554004594740)) (node (lf 9076626847213796245654) (lf 7449960495) (lf 1026906483658752028) (lf 13422477384))) (node (node (node (lf 46732801122323) (lf 119854821228630) (lf 46732801122323) (lf 46732801122323)) (lf 44535388921869) (lf 3162383) (lf 1026932871938015272)) (node (node (lf 2214846493) (lf 1044957166320730132) (lf 2214846493) (lf 2214846493)) (lf 14564360344) (lf 3490135) (lf 954857687056285740)) (node (node (lf 11812577450) (lf 1071961177267748926) (lf 11812577450) (lf 11812577450)) (lf 8781695141208057757862) (lf 14227767303) (lf 125352379449396)) (node (lf 102816283967642) (lf 15638077617) (lf 125354795368476) (lf 126458065109076))) (node (node (node (lf 13745439023113) (lf 12348325896) (lf 13745439023113) (lf 13745439023113)) (lf 7449731143) (lf 3244321) (lf 11543150636)) (node (node (lf 29140078338083) (lf 101166881308708) (lf 29140078338083) (lf 29140078338083)) (lf 122060489179290) (lf 3457383) (lf 954863182198259764)) (node (node (lf 12819226795) (lf 972888583474593862) (lf 12819226795) (lf 12819226795)) (lf 15638257893) (lf 83570937102360) (lf 8412670160794827784246)) (node (lf 15369609417) (lf 1859763) (lf 1026906483659030556) (lf 7822338331533634011208))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 8043735289215570313288) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15369674957) (lf 958549) (lf 8634112140179386712092)) (node (node (lf 119309428007063) (lf 101166210138120) (lf 119309428007063) (lf 119309428007063)) (lf 16040730831) (lf 3457321) (lf 981879282806980652)) (node (node (lf 55528894341157) (lf 122058139484196) (lf 55528894341157) (lf 55528894341157)) (lf 778331) (lf 3391851) (lf 1053942375476805684)) (node (node (lf 1450033) (lf 8560289158177139441734) (lf 1450033) (lf 1450033)) (lf 61030211084387) (lf 112160387203096) (lf 1053942375477067830))) (node (node (node (lf 9887797121270329483274) (lf 8043735291414593568844) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15436726471) (lf 206716307161204) (lf 119852807651368)) (node (node (lf 18143888236557) (lf 130856380121096) (lf 18143888236557) (lf 18143888236557)) (lf 14027399313) (lf 3350935) (lf 8486340038001930223660)) (node (node (lf 57727112241161) (lf 891813892429758502) (lf 57727112241161) (lf 57727112241161)) (lf 7181475939) (lf 3473785) (lf 109956934729780)) (node (lf 11363716796102272647188) (lf 7315742821) (lf 6715389547731715719196) (lf 8043699252721969889338))) (node (node (node (lf 3288473609) (lf 1053954471044661324) (lf 3288473609) (lf 3288473609)) (lf 99740291233317385788735498) (lf 3383707) (lf 15435874344)) (node (node (lf 6375596055) (lf 12348325908) (lf 6375596055) (lf 6375596055)) (lf 186924762046484) (lf 3244369) (lf 7822338316140471222316)) (node (node (lf 128654538801323) (lf 1071975469979385898) (lf 128654538801323) (lf 128654538801323)) (lf 61029942616135) (lf 3506559) (lf 116556286296116)) (node (lf 12416630936) (lf 16040943823) (lf 819740899860201500) (lf 13422755912))) (node (node (node (lf 10182981046451145187346) (lf 8634103167064992415834) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 14027432139) (lf 3326223) (lf 1053958868151468072)) (node (node (lf 88521223381137) (lf 972881983183503382) (lf 88521223381137) (lf 88521223381137)) (lf 50033349713947) (lf 3490139) (lf 8634058105779951190060)) (node (node (lf 3288719403) (lf 118761215950928) (lf 3288719403) (lf 3288719403)) (lf 66527500755045) (lf 15301640203) (lf 112162400469046)) (node (lf 4228309039) (lf 974947) (lf 8043681221830785957916) (lf 15435874390)))) (node (node (node (node (lf 581639) (lf 981894675970048072) (lf 581639) (lf 581639)) (lf 1630279) (lf 8121147495) (lf 11543085096)) (node (node (lf 50031738724379) (lf 1044931877552914440) (lf 50031738724379) (lf 50031738724379)) (lf 14966972615) (lf 3522861) (lf 94566053478444)) (node (node (lf 56628540153895) (lf 118760543928356) (lf 56628540153895) (lf 56628540153895)) (lf 6376087639) (lf 3285391) (lf 1026922976333217844)) (node (node (lf 11879702701) (lf 8560289160376162697290) (lf 11879702701) (lf 11879702701)) (lf 61030076801067) (lf 128653061865496) (lf 8486529194683838267446))) (node (node (node (lf 1302673) (lf 954875279242330188) (lf 1302673) (lf 1302673)) (lf 57729259986953) (lf 7449862207) (lf 900819985864507432)) (node (node (lf 10738704538) (lf 91262015537164) (lf 10738704538) (lf 10738704538)) (lf 6107603027) (lf 3227975) (lf 116559775957036)) (node (node (lf 57727649128457) (lf 999900283486847014) (lf 57727649128457) (lf 57727649128457)) (lf 15772459235) (lf 3219847) (lf 109959216431156)) (node (lf 11437512784544503578662) (lf 7315693613) (lf 7822194192156302082076) (lf 102262635151418))) (node (node (node (lf 11879587985) (lf 8634058127770183745620) (lf 11879587985) (lf 11879587985)) (lf 129207314800843) (lf 3293449) (lf 954873077803057192)) (node (node (lf 14966595743) (lf 101166210138132) (lf 14966595743) (lf 14966595743)) (lf 52232641372183) (lf 3424597) (lf 8633995055385167888428)) (node (node (lf 26941055131685) (lf 999917876343980080) (lf 26941055131685) (lf 26941055131685)) (lf 108203214782563847118798886) (lf 11543085067) (lf 128649974693940)) (node (lf 1414164371814629402) (lf 1076488969238724782) (lf 102265050841116) (lf 125358016593996))) (node (node (node (lf 84023517438318590189256710) (lf 1035953266674679908) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 5436465223) (lf 3227927) (lf 1053962166686400552)) (node (node (lf 88521156264080) (lf 1044953871544025120) (lf 88521156264080) (lf 88521156264080)) (lf 1558295504352788506) (lf 3440993) (lf 1026915281094344748)) (node (node (lf 7449468967) (lf 130856380727406) (lf 7449468967) (lf 7449468967)) (lf 66527500754985) (lf 983051) (lf 125356540198966)) (node (lf 105015844192430) (lf 811059) (lf 8486421093999130017820) (lf 128657491050586)))) (node (node (node (node (lf 106507) (lf 8634058121173113978952) (lf 106507) (lf 106507)) (lf 98530627489893313900199942) (lf 974935) (lf 1026915279751708712)) (node (node (lf 120407194837147) (lf 122058139484168) (lf 120407194837147) (lf 120407194837147)) (lf 1712209) (lf 3375413) (lf 8412535047308448284716)) (node (node (lf 15436529831) (lf 127557845188644) (lf 15436529831) (lf 15436529831)) (lf 122610177917086) (lf 3391859) (lf 704564)) (node (node (lf 3691421747) (lf 1044957173837004894) (lf 3691421747) (lf 3691421747)) (lf 13355929156955920744490) (lf 1026904285978066968) (lf 116560715481146))) (node (node (node (lf 1695903) (lf 112158239801420) (lf 1695903) (lf 1695903)) (lf 14564270279) (lf 3162371) (lf 12482723880)) (node (node (lf 1310877) (lf 118759067353100) (lf 1310877) (lf 1310877)) (lf 5839151171) (lf 3490121) (lf 126455380754476)) (node (node (lf 58827831877675) (lf 972891879862042662) (lf 58827831877675) (lf 58827831877675)) (lf 59930162520101) (lf 3441021) (lf 1035940071326974004)) (node (lf 105015642841255) (lf 7449960551) (lf 10469408796) (lf 1053944575440011322))) (node (node (node (lf 1812111379) (lf 1035944470581657684) (lf 1812111379) (lf 1812111379)) (lf 128657491869899) (lf 3244301) (lf 1053952271081603112)) (node (node (lf 14966579351) (lf 1044939574134423572) (lf 14966579351) (lf 14966579351)) (lf 12618104422856248573974) (lf 3359063) (lf 8412670155297269645356)) (node (node (lf 26941055082509) (lf 118760007991358) (lf 26941055082509) (lf 26941055082509)) (lf 135805324288199) (lf 12482723851) (lf 1053962166686400564)) (node (lf 104466155454634) (lf 1958065) (lf 116558702215196) (lf 14227783764))) (node (node (node (lf 12215107735) (lf 96760244633608) (lf 12215107735) (lf 12215107735)) (lf 6375989323) (lf 3277083) (lf 126451891093544)) (node (node (lf 24741763391523) (lf 1071947978161569828) (lf 24741763391523) (lf 24741763391523)) (lf 120410684874907) (lf 3424613) (lf 12214255668)) (node (node (lf 12819243183) (lf 972888582937722942) (lf 12819243183) (lf 12819243183)) (lf 57731139051561) (lf 8412417942723020161048) (lf 8486403093894271664182)) (node (lf 5033746499) (lf 2023635) (lf 8486457122796149047324) (lf 15301804132)))) (node (node (node (node (lf 42334217707533) (lf 1026930674257133640) (lf 42334217707533) (lf 42334217707533)) (lf 13826064583) (lf 7986667575) (lf 100059182432296)) (node (node (lf 119857371906203) (lf 999907975236206600) (lf 119857371906203) (lf 119857371906203)) (lf 12396576851988690042896) (lf 3359031) (lf 7527109346167288709164)) (node (node (lf 22542605918217) (lf 828755801064947750) (lf 22542605918217) (lf 22542605918217)) (lf 23623090208) (lf 3375481) (lf 15704342580)) (node (lf 12550856883) (lf 130857656139978) (lf 954848888546983964) (lf 126456320278586))) (node (node (node (lf 1140957193) (lf 8634103159368411021388) (lf 1140957193) (lf 1140957193)) (lf 58829979623499) (lf 3318163) (lf 14227767336)) (node (node (lf 6375612447) (lf 130856380121100) (lf 6375612447) (lf 6375612447)) (lf 14698586323) (lf 3342667) (lf 7822320301741961707564)) (node (node (lf 129204361732267) (lf 8781695105466144456742) (lf 129204361732267) (lf 129204361732267)) (lf 13134604255219359170596) (lf 3359103) (lf 981901273039798324)) (node (lf 9076653869361651826838) (lf 7449927759) (lf 1035913683047710748) (lf 119860189937736))) (node (node (node (lf 29139004497941) (lf 1035953265466703958) (lf 29139004497941) (lf 29139004497941)) (lf 1495254455284244554) (lf 3211535) (lf 1035940071326973992)) (node (node (lf 2214830105) (lf 1071984262045827092) (lf 2214830105) (lf 2214830105)) (lf 14564262040) (lf 3359067) (lf 1026915279752052780)) (node (node (lf 11812577450) (lf 936857586492899398) (lf 11812577450) (lf 11812577450)) (lf 9076843046387410583718) (lf 14227767307) (lf 128650914381876)) (node (lf 1564735) (lf 1712305) (lf 126454307012636) (lf 128657088397396))) (node (node (node (lf 18143619768329) (lf 14495809544) (lf 18143619768329) (lf 18143619768329)) (lf 7449862223) (lf 3178789) (lf 900814488306352172)) (node (node (lf 55528894275619) (lf 118759067353124) (lf 55528894275619) (lf 55528894275619)) (lf 120410617757850) (lf 3178857) (lf 100061329932340)) (node (node (lf 16040452267) (lf 972891882009526342) (lf 16040452267) (lf 16040452267)) (lf 15638257865) (lf 10200973336) (lf 8486457137089800208438)) (node (lf 1679561) (lf 1728691) (lf 1035913683047989276) (lf 918844280918343752))))) (node (node (node (node (node (lf 73735) (lf 8486457146985404858440) (lf 73735) (lf 73735)) (lf 1745101) (lf 958517) (lf 1035913684256079900)) (node (node (lf 119309428072601) (lf 1044926379994693640) (lf 119309428072601) (lf 119309428072601)) (lf 13893198023) (lf 3244331) (lf 1026915279751774252)) (node (node (lf 10773348923201055662114) (lf 127555697704996) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 778327) (lf 3441003) (lf 12482723892)) (node (node (lf 11215841098488869093392) (lf 8781650087062056714310) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 61030211084363) (lf 10201251864) (lf 100063611895862))) (node (node (node (lf 253969) (lf 8412670172889455689804) (lf 253969) (lf 253969)) (lf 1646665) (lf 206716307144808) (lf 126450682724392)) (node (node (lf 15944730714125) (lf 1044957166320730120) (lf 15944730714125) (lf 15944730714125)) (lf 941365585509941392) (lf 3547567) (lf 837764096744439852)) (node (node (lf 26940786647049) (lf 909828290939273254) (lf 26940786647049) (lf 26940786647049)) (lf 7181492323) (lf 3506553) (lf 981894675969933364)) (node (lf 1387172460461588500) (lf 7315742797) (lf 94568469331996) (lf 8412634134196832010298))) (node (node (node (lf 5435957257) (lf 1026937269984608340) (lf 5435957257) (lf 5435957257)) (lf 120410416455883) (lf 3178761) (lf 15704342568)) (node (node (lf 10805829787) (lf 122052099211284) (lf 10805829787) (lf 10805829787)) (lf 14564368595) (lf 3342673) (lf 918828887755554860)) (node (node (lf 128655344107691) (lf 8560289142783976652842) (lf 128655344107691) (lf 128655344107691)) (lf 61029942616103) (lf 10469212171) (lf 119852807929908)) (node (lf 1515672) (lf 16040943791) (lf 8412535038512355262492) (lf 116561923440716))) (node (node (node (lf 1237015) (lf 1026940569861783642) (lf 1237015) (lf 1237015)) (lf 13960323274) (lf 3195157) (lf 119852807929896)) (node (node (lf 88521290514584) (lf 828753601236353050) (lf 88521290514584) (lf 88521290514584)) (lf 1558297154224275530) (lf 3318163) (lf 981879284820557868)) (node (node (lf 7449485359) (lf 1044949475108126800) (lf 7449485359) (lf 7449485359)) (lf 57731273498697) (lf 15704342535) (lf 116560447045686)) (node (lf 4228309023) (lf 974931) (lf 8486403079600620503068) (lf 15704342614)))) (node (node (node (node (lf 9740061028098951421958) (lf 1053952271081717832) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 47833655337027) (lf 8121147479) (lf 900814488306286632)) (node (node (lf 85231410240267290920763402) (lf 108863999754248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16040714439) (lf 3178801) (lf 100067101294636)) (node (node (lf 88859811084653856798556166) (lf 1044943972181000228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14967062734) (lf 3309935) (lf 13422362676)) (node (node (lf 11879686289) (lf 1044953874765250640) (lf 11879686289) (lf 11879686289)) (lf 61030076604459) (lf 918817894920978456) (lf 1053942376416755766))) (node (node (node (lf 1433745) (lf 981896874993303628) (lf 1433745) (lf 1433745)) (lf 57729796874249) (lf 210014640652382) (lf 954863182198259752)) (node (node (lf 10738704538) (lf 14495809548) (lf 10738704538) (lf 10738704538)) (lf 5704933443) (lf 3260743) (lf 11543429164)) (node (node (lf 10920940892388331929636) (lf 1044936279760633894) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15772475619) (lf 3375485) (lf 954875276826345524)) (node (lf 11437512784544503578646) (lf 7315497005) (lf 8412490002516081475612) (lf 8412697184591615311930))) (node (node (node (lf 14027071633) (lf 981901275053113428) (lf 14027071633) (lf 14027071633)) (lf 119860593524939) (lf 3326217) (lf 981894675969933352)) (node (node (lf 10671579287) (lf 1071947978161569812) (lf 10671579287) (lf 10671579287)) (lf 12618104422856248672326) (lf 3473749) (lf 918828890037256236)) (node (node (lf 26941055131661) (lf 1044953872617766960) (lf 26941055131661) (lf 26941055131661)) (lf 108203214755541699262988326) (lf 954857684640038919) (lf 8053768244)) (node (lf 1414162721943142426) (lf 1958121) (lf 7379535384781250838556) (lf 126457528238156))) (node (node (node (lf 100066162573463) (lf 1053967665184194660) (lf 100066162573463) (lf 100066162573463)) (lf 6376005711) (lf 3277079) (lf 1035953265466703912)) (node (node (lf 2617548835) (lf 792724797103849508) (lf 2617548835) (lf 2617548835)) (lf 12765570287405265141786) (lf 3490145) (lf 8634112148975479734316)) (node (node (lf 7449600047) (lf 1044957171689521246) (lf 7449600047) (lf 7449600047)) (lf 57731273269289) (lf 1053952271081603079) (lf 126456051843126)) (node (lf 105015844192414) (lf 679987) (lf 8633995046589074866204) (lf 14630715482)))) (node (node (node (node (lf 221195) (lf 981894677983346760) (lf 221195) (lf 221195)) (lf 98531217785703672605851654) (lf 974903) (lf 1035922479140667432)) (node (node (lf 120409073885339) (lf 127555697704968) (lf 120409073885339) (lf 120409073885339)) (lf 5436448841) (lf 3391797) (lf 8633895976193365557292)) (node (node (lf 126456052433063) (lf 130856380121124) (lf 126456052433063) (lf 126456052433063)) (lf 14966964382) (lf 3424627) (lf 14630469684)) (node (node (lf 3959857203) (lf 1071984269159415912) (lf 3959857203) (lf 3959857203)) (lf 13355938164155175485482) (lf 10469310492) (lf 12482953274))) (node (node (node (lf 1695919) (lf 8412697194487219961932) (lf 1695919) (lf 1695919)) (lf 14564335817) (lf 3187075) (lf 918836583665713192)) (node (node (lf 2214846491) (lf 14497021964) (lf 2214846491) (lf 2214846491)) (lf 5839151123) (lf 3162443) (lf 128654404042796)) (node (node (lf 90067113590792198824411146) (lf 1044953871946678310) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 59930430971941) (lf 3473789) (lf 1053954470104891444)) (node (lf 7010591510958326464662) (lf 61030076833839) (lf 918820090991247388) (lf 112163608428616))) (node (node (node (lf 5570207763) (lf 1053958869091172436) (lf 5570207763) (lf 5570207763)) (lf 1679437) (lf 3293453) (lf 109959216431144)) (node (node (lf 14966841503) (lf 1071965570347876372) (lf 14966841503) (lf 14966841503)) (lf 119311307448473) (lf 3408215) (lf 8486457131592242069548)) (node (node (lf 59926672416805) (lf 999903583229689918) (lf 59926672416805) (lf 59926672416805)) (lf 9076870068535266394310) (lf 13690830855) (lf 119854821228596)) (node (lf 104466155454618) (lf 1908945) (lf 10469687324) (lf 119860995244116))) (node (node (node (lf 1253401) (lf 91262015537160) (lf 1253401) (lf 1253401)) (lf 7449731147) (lf 3522845) (lf 128650914381864)) (node (node (lf 29139809902627) (lf 101166478606372) (lf 29139809902627) (lf 29139809902627)) (lf 122060489244874) (lf 3457381) (lf 900819985864507444)) (node (node (lf 16040468655) (lf 972891881472655422) (lf 16040468655) (lf 16040468655)) (lf 66527500509225) (lf 8486204919017992585240) (lf 918834387595395126)) (node (lf 11880144581317376917571) (lf 2023603) (lf 8634031075386093895708) (lf 15436021862)))) (node (node (node (node (lf 42334217805837) (lf 8634112164368642523208) (lf 42334217805837) (lf 42334217805837)) (lf 126457663258823) (lf 16577781943) (lf 426024)) (node (node (lf 119859250970779) (lf 118761215098888) (lf 119859250970779) (lf 119859250970779)) (lf 14027448525) (lf 3522871) (lf 7822257251347178405932)) (node (node (lf 57727112241189) (lf 828759099599880230) (lf 57727112241189) (lf 57727112241189)) (lf 23622975520) (lf 3408249) (lf 983092)) (node (lf 12483739827) (lf 130857656139946) (lf 85767678656540) (lf 128655343566906))) (node (node (node (lf 2214731789) (lf 1026932873280389196) (lf 2214731789) (lf 2214731789)) (lf 99739700883462732043010058) (lf 3326211) (lf 704552)) (node (node (lf 4228112411) (lf 999887084514967572) (lf 4228112411) (lf 4228112411)) (lf 1744981) (lf 3457357) (lf 8043681230626878980140)) (node (node (lf 129205167038635) (lf 972874287944171562) (lf 129205167038635) (lf 129205167038635)) (lf 13134604257418382426148) (lf 3383707) (lf 1026937269984591924)) (node (lf 9076653868811560468630) (lf 7449927727) (lf 1053928081825628188) (lf 125357748158536))) (node (node (node (lf 46731190542357) (lf 1053967664244621398) (lf 46731190542357) (lf 46731190542357)) (lf 12249124497688531386380) (lf 3244303) (lf 1053954470104891432)) (node (node (lf 2214830097) (lf 828753600967917590) (lf 2214830097) (lf 2214830097)) (lf 119311240331416) (lf 3391835) (lf 1053936877918928940)) (node (node (lf 1417386) (lf 118760544862278) (lf 1417386) (lf 1417386)) (lf 9076870068535266164902) (lf 704523) (lf 102266795671606)) (node (lf 4228341815) (lf 130857454665904) (lf 128653330300956) (lf 14228062292))) (node (node (node (lf 18143619751945) (lf 127550328438792) (lf 18143619751945) (lf 18143619751945)) (lf 14027448523) (lf 3195173) (lf 918828887084269612)) (node (node (lf 29140078370853) (lf 1044931877552914468) (lf 29140078370853) (lf 29140078370853)) (lf 999919527894007962) (lf 3211625) (lf 981884780365135924)) (node (node (lf 12819226791) (lf 8191291226307494019142) (lf 12819226791) (lf 12819226791)) (lf 15638241481) (lf 1026904284635496472) (lf 8634031089679745056822)) (node (lf 15369674953) (lf 135255098540210) (lf 1053928081825906716) (lf 8412634141893413404744))))) (node (node (node (node (node (lf 188423) (lf 8634031099575349706824) (lf 188423) (lf 188423)) (lf 1876173) (lf 2023543) (lf 1053928082765594652)) (node (node (lf 101165808427158) (lf 1071947978161569800) (lf 101165808427158) (lf 101165808427158)) (lf 14966972619) (lf 3260715) (lf 1035922479140732972)) (node (node (lf 1368103) (lf 130854232637476) (lf 1368103) (lf 1368103)) (lf 778319) (lf 3457387) (lf 900822184887795764)) (node (node (lf 11215841098488869093392) (lf 8191291228506517274698) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 61030211084331) (lf 125354526933016) (lf 8412697182392592056374))) (node (node (node (lf 385041) (lf 8486457149184428113996) (lf 385041) (lf 385041)) (lf 57729796874311) (lf 25502318700) (lf 8053489704)) (node (node (lf 18143888187405) (lf 1071984262045827080) (lf 18143888187405) (lf 18143888187405)) (lf 1728595) (lf 3457347) (lf 109962706092076)) (node (node (lf 57727649128485) (lf 936849888703545382) (lf 57727649128485) (lf 57727649128485)) (lf 6913024067) (lf 3539321) (lf 1026930672914726964)) (node (lf 1499191) (lf 7315742765) (lf 7379472334386467536924) (lf 918836586618650682))) (node (node (node (lf 3288604689) (lf 1053958868151484500) (lf 3288604689) (lf 3288604689)) (lf 129206509478091) (lf 3211529) (lf 983080)) (node (node (lf 10805829783) (lf 130849265975316) (lf 10805829783) (lf 10805829783)) (lf 14497259730) (lf 3375445) (lf 8043699245025388494892)) (node (node (lf 128655344124075) (lf 999900284157935664) (lf 128655344124075) (lf 128655344124075)) (lf 57731273252903) (lf 327691) (lf 125351037157428)) (node (lf 1531963) (lf 16040911055) (lf 8486322014807327686684) (lf 13690912844))) (node (node (node (lf 47832447000599) (lf 1035947769116541018) (lf 47832447000599) (lf 47832447000599)) (lf 1695823) (lf 3162391) (lf 126450683002920)) (node (node (lf 88521290514576) (lf 828753601639006240) (lf 88521290514576) (lf 88521290514576)) (lf 1558297154224275482) (lf 3375457) (lf 8486529189186280128556)) (node (node (lf 4228243499) (lf 122060287705182) (lf 4228243499) (lf 4228243499)) (lf 57731273498665) (lf 15704342539) (lf 12214517814)) (node (lf 105015911309487) (lf 974899) (lf 8633977032190565351452) (lf 983126)))) (node (node (node (node (lf 9740205143287027277830) (lf 109959216545864) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 56630687899719) (lf 8121147447) (lf 918828887084204072)) (node (node (lf 85232590831888008332066826) (lf 114361557975048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16040845519) (lf 3244337) (lf 7822239236948668891180)) (node (node (lf 12215238823) (lf 118761215098916) (lf 12215238823) (lf 12215238823)) (lf 122610177917086) (lf 3482023) (lf 13690830900)) (node (node (lf 97318457409680) (lf 1071975472529522768) (lf 97318457409680) (lf 97318457409680)) (lf 13355938164705535475786) (lf 8412670144302153367576) (lf 109963645616186))) (node (node (node (lf 1695889) (lf 1026932871938097228) (lf 1695889) (lf 1695889)) (lf 1477237857751474246) (lf 210014640652350) (lf 1026920777309929512)) (node (node (lf 10738704538) (lf 101166210138124) (lf 10738704538) (lf 10738704538)) (lf 5704933395) (lf 3342663) (lf 119858310889516)) (node (node (lf 10920940892388331929608) (lf 1071957877524906022) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1876069) (lf 3391869) (lf 981896874993221684)) (node (lf 11437512780695877238806) (lf 13429720636300764741676) (lf 8633850931400998748188) (lf 8486529196882861523002))) (node (node (node (lf 14027202705) (lf 8634103163766457532500) (lf 14027202705) (lf 14027202705)) (lf 128656686547147) (lf 3178765) (lf 1026930672914726952)) (node (node (lf 12819095707) (lf 14497021972) (lf 12819095707) (lf 12819095707)) (lf 12618104422856248672278) (lf 3490133) (lf 954857684774584364)) (node (node (lf 24741897609229) (lf 1071975470382039088) (lf 24741897609229) (lf 24741897609229)) (lf 128108608643271) (lf 425995) (lf 1026940568519524404)) (node (lf 105015911211163) (lf 16040927441) (lf 109961632350236) (lf 128656551526476))) (node (node (node (lf 10604445847) (lf 2416082952) (lf 10604445847) (lf 10604445847)) (lf 7449747535) (lf 3162395) (lf 125352379449384)) (node (node (lf 2885984291) (lf 101166210138148) (lf 2885984291) (lf 2885984291)) (lf 122610245066955) (lf 3514795) (lf 1035922480349102124)) (node (node (lf 11879702699) (lf 1071984267011932264) (lf 11879702699) (lf 11879702699)) (lf 66527500738633) (lf 119854821228551) (lf 128655075131446)) (node (lf 105015844126878) (lf 13651122103079349665842) (lf 918820093944234012) (lf 126459138850916)))) (node (node (node (node (lf 352267) (lf 8486529204579442917448) (lf 352267) (lf 352267)) (lf 98531217821735768159698950) (lf 7986798679) (lf 1053936877918584872)) (node (node (lf 120409073901723) (lf 118760006991880) (lf 120409073901723) (lf 120409073901723)) (lf 5436448785) (lf 3424565) (lf 102266124582956)) (node (node (lf 126456052433063) (lf 1044957166320730148) (lf 126456052433063) (lf 126456052433063)) (lf 6376005665) (lf 3506547) (lf 15301640244)) (node (node (lf 3557187603) (lf 8781695136252470034526) (lf 3557187603) (lf 3557187603)) (lf 131407411765419) (lf 900805692213231644) (lf 119859250413626))) (node (node (node (lf 113261375897744) (lf 8634058123372137234508) (lf 113261375897744) (lf 113261375897744)) (lf 15638143177) (lf 3195139) (lf 13422362664)) (node (node (lf 2214846487) (lf 122060286967820) (lf 2214846487) (lf 2214846487)) (lf 6107586627) (lf 3195211) (lf 11543707692)) (node (node (lf 90068884478223274941366282) (lf 8560289140584953397286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13134604257418583777378) (lf 3506557) (lf 112158239719476)) (node (lf 9076653869361651925158) (lf 7449960527) (lf 954848888547082268) (lf 116561655005256))) (node (node (node (lf 29139004465171) (lf 1026940568519524438) (lf 29139004465171) (lf 29139004465171)) (lf 59928820162635) (lf 3326221) (lf 954875276826345512)) (node (node (lf 1318945) (lf 1071971067906097172) (lf 1318945) (lf 1318945)) (lf 14564360392) (lf 3424599) (lf 8634031084182186917932)) (node (node (lf 11068532859376786243596) (lf 1044939579503476798) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 9076870068535266394278) (lf 13690830859) (lf 1035953265466703924)) (node (lf 104466155389082) (lf 1908913) (lf 119857237147676) (lf 125358553464916))) (node (node (node (lf 18143619768341) (lf 96760244764680) (lf 18143619768341) (lf 18143619768341)) (lf 6375989319) (lf 3178785) (lf 819749693805723692)) (node (node (lf 55528088969251) (lf 118758664650788) (lf 55528088969251) (lf 55528088969251)) (lf 122060489244826) (lf 3359079) (lf 918834384642424884)) (node (node (lf 11745452199) (lf 1044953873557291070) (lf 11745452199) (lf 11745452199)) (lf 13282128667113555558440) (lf 10200875032) (lf 954863182332723254)) (node (lf 14295867593) (lf 1859795) (lf 954848890963263516) (lf 15704457322)))) (node (node (node (node (lf 9887652997286160605194) (lf 1035937873511891016) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 15436677319) (lf 1693419988264583272) (lf 109955995041832)) (node (node (lf 1286173) (lf 999913472794427400) (lf 1286173) (lf 1286173)) (lf 14027432137) (lf 3359035) (lf 837764094462738476)) (node (node (lf 26940786663433) (lf 8560081975002093977638) (lf 26940786663433) (lf 26940786663433)) (lf 1859683) (lf 3424633) (lf 918844280247222324)) (node (lf 1387172460461703204) (lf 130857655943338) (lf 1035913683047612444) (lf 12483231802))) (node (node (node (lf 5435957261) (lf 8634112166567665778764) (lf 5435957261) (lf 5435957261)) (lf 99740291179273090748661770) (lf 3514795) (lf 14630469672)) (node (node (lf 6375596059) (lf 91262015537172) (lf 6375596059) (lf 6375596059)) (lf 186924762046546) (lf 3490125) (lf 8486403088396713525292)) (node (node (lf 129205167055019) (lf 999900283755282474) (lf 129205167055019) (lf 129205167055019)) (lf 15571132642) (lf 3408255) (lf 1035944469373550644)) (node (lf 1515702) (lf 13503516619794991923246) (lf 85769960456220) (lf 126457259802696))) (node (node (node (lf 46732801155093) (lf 125352379449430) (lf 46732801155093) (lf 46732801155093)) (lf 1495254455082893324) (lf 3260687) (lf 112158239719464)) (node (node (lf 10625473221738958618640) (lf 118759605059606) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1794139) (lf 3440987) (lf 94566053756972)) (node (node (lf 1441965) (lf 1044943977549987910) (lf 1441965) (lf 1441965)) (lf 9076870067985174806694) (lf 14630469643) (lf 8412553067204515938358)) (node (lf 4228341807) (lf 958563) (lf 10469965852) (lf 14630469718))) (node (node (node (lf 101715631349911) (lf 130849265975304) (lf 101715631349911) (lf 101715631349911)) (lf 14027448519) (lf 3309861) (lf 954857684640104492)) (node (node (lf 55528357437477) (lf 111063023042596) (lf 55528357437477) (lf 55528357437477)) (lf 1826911) (lf 3228009) (lf 1026920777309929524)) (node (node (lf 16040452263) (lf 999917877820375110) (lf 16040452263) (lf 16040452263)) (lf 128108541542600) (lf 1035911484024455192) (lf 954863184614424630)) (node (lf 1745097) (lf 991349) (lf 8634103132980131954716) (lf 8486421118188385828936))))))
set_option maxRecDepth 524288 in
private def p16558 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14944d04a7d832a26f253dc30305cd29e652982be94ef149c20f4a7582ee0442539c3e307d20b32219c00901da10ca538c01904e612d2537c04b019200da29dc53b0a3529b64d5841e94d70c8c19e4a6993fe2682001c4bb00052836506829a940f281c00f4269808a09a409a449182f200da09ac007092103be077814f0269299e20e83fc94cb058c077814b026d01ce066807294c70a1410e4a61839e272252fc1db0262074a52ec1dd1342269c2184a5b85520b0223ac2a908e9296618d84ed0a8511d64fb82c109961502054c4750151295e279850494ab064c24c819e94a7133c28b4a5186060c6a527c2bb058d284e1d18a12949b1324278833714970fa415f4a49812a02c2523c3050635291628485010725290e1fb833e9483025451fc24905f528f609e81d8947728b41604a3986560e6a51bc1db03a928d612482f4946713a418c4a31812a0bda517c30305d128b62678a2b8a4a108a514c5370556137c513c4cb058128962048422944705e40f74a218a3a108a50fc2930631287615d82f4941f062c5074a1b8a3e2682176c2b105d9286609e839c942f04f40e94a15832a0732509c019002e14e2508c51f0a09282e4ff8422941328144e7c4df0a7b147c211453986460e4a29bc2ab05d514d6119821a8a670cb41cd453182e6063a297c0b9141114ae14083148a53141c26f82e48a4305cc4e74519940e00820bac175031d0c3e06a8181061d11de23b80de8a2b09fc152445588aa007a288c28d0441143e0c081f08a1b145c27683188377013415241b5836a0fd40dd40238026008a008c00500210036002800c801f0014007433b88020cea19ec401067904de00b8136811f005404742158016085200fc013003d08fe00c823e8427002c10942178016085a086c009021901ae003806a80d3001c034423d803208f2120c019048100860098020834710140d141a1880a06820d2c40503490b0e20182c28583100c160419f880a067a121c01904850afe20182be866f100419b433988020ce2283c5210a29135e29084d689e7148427944ff8a62144221cc519087113be28c84fe896b14a450544338a5210ca252c529096912662528498891712942454475894a11d2276c4ef09d9138e27784e289b313bc26c44cf89de133a25fc4ef097d12ce27784b283eb143c0fa45018a1e141a27cc50f09f112f628784bc8963143c25844f58a1e13d221ec53d087913de29e8500894714f427b43af89460eba272c4e50a1911fe272847e886f14ac21b447d8a5611f2213c539084d145e29b84268a2314bc21345098a6a109a253c533084d0fbe28b83ee887b14441f743af8a120eba0fac4a703e9000e21e8002887310e40014437886e000a219c4330005282602080051411023605a808c93eb10144fa4a0994120032046c01500a60284046448781960c52239c48708e512ee25184ba88df14a4237445f82f60f2a171c2e3135d00a622f802888b312a42224435805210d422c44b78a5612da507c18d006d1246014849100d5118e2318028941b11242614a0b88b200a2289c5310a260fba247c449091d279e001802913ce10da244c4e5091112be25184ae88b7116c0144a0988f2037a503c44908a52816158830105cd27ee0b981ee826b005c09a450b898a04b42418522898b0ffc4fd44a18a621282243c50b090d115e26284a308ad280e13f821a88ab12242728454940305c40874421884227fe213851d0a6214ba241c50f090510fe21f84ce93fb270c18d49fb8812108226ec53109b9147e290851e88c3118401444c98a6213224fcc405032a06824fbc413060a10c24fac195033d27ce1b189ac93e306640ee81ca8a7714f429d89d893df10140ca89ee88f311e4224c519089127be0cf84930395127e29e849e88a314ac22849af87de109c4d7851093db110c21849eb87fe110c4ec445d88ba00a2255c519095510ee21d802888d71464235449188d6146422e443b88be11b40344189805211840c4843b0921119e294846693bf003401489df088927a62858472890314a424044718a5611c2254c5290951279e295845a93cb037c01489df08ed278e015818e88cb14ac23249e18a7e140e298850293bf14a422c452d881210bc24ec9a7083d110e29d844303db14b421341eb83da00c40f5444188821272249c493093d10fe21f852493bb036c18d49db88160da420f49d9881210c2260c51d092b14c424a4435886a130414d49d7882e083c16649d5882a10c224dc53d0935274e18c84c90a6213a2249c53d092526f60d08497884e26f424b442387fe108a28ac51507dd132e29084ca93a3131c26dc53d09b5273e025818e89a714f426949cd8286075a4e5c521092d27260bc8140938f05dc0a149c58632270e28f852109d5270620182a9057d227614282528caf195c41583711049226644e8227113111b6285846c937f109c27989bd8a4214ca4ddc285043526e61438252861f0a3c01b40eb81960c3a072c0eb00560392188c28504990c361888033061926de131827d049926d611d83a513670b944d8c42709b626be29e852c935b0ffc210833913571474278c53109e126a621789a78a36269629e853a93470ffc2068422884b0ffc1ba842493430ffc2078422933f05dc08b499d8602266e15882e493330a544cc441f87fe107a4ccc20f045d) (q (ReplayFast.packedGroup 6 0x13742768a2f0636022457bc0d7015d2bbe202823915de2b9c4284539874614e257ac207080a04c411c8ae70fd1212e1c1849d040e08e44258aef10aa213c57a8a2f011202c257ac4df0a3e13141b8866295df0aac11c8303153a1374431c4e90636035c059484b840e29f4425886310d210245778af188461474568849507da067a577c1010cd50386070803694fb081c53e4ad987c6107a568cac90a3929f609882390e7a100c3938a7c9577138c2a1842c94fb1d4c573874e8afb0c942058ad08983101453e43e1898213121efcabb07be0f841c9857d05d52aee0f68a4509b62b6252cc03504a528ee2048a29939e13ba513c0cd0135286e21189d18a3a12542648aea85830fb416049b1933a274452d48db9272131246cca45094e0fa451348d3880a2b9c27f8a450c0214741f18422917b26c4277489d91b6234c21588d88efb0c94522449d8706127450d435d86ba1472277c2ab1539127614e8033005e057c073849c8987130c277472785562a744e882be893b22740988239040e07ec3938405117a1274202877c8e4f04c4582871b07ae1c9c57d82d709851c9e5738726918b076c55e48bd918a1f6a454c30315791df657385d90fd21df40308303117a028c4544a1b8706094a462c5dd0fe21fac322830300c20404462449d893a1f6a268c2a909a11df6202806115ce28a43f444e789b6139a1c1c383149214ee0a3816f02bd124e50a849313e90e0e57782f707ee0e0c09882390e221f6c57f8405093b2b9c3eb44758a76108a1c1caef08ea0bdc1fb82a7093a0e0c3be4395864a0ecc1ca438395fe100c098823915ce0e0a263c4d705990e0e20187f30fc217643cc840d00c20c140ca8a5b098e133c4d2843d0a2e0e0c216477d826208e457f840315ed172652c89f6893b2bbc23a8af505ee0fec1f982a70e361e742ee87e5093a0c14030841303b60774160876f098e06f42698065059d134603084d088eb0bdc1fd82a703aa11d458344d1881a28ea23ac139026211d224ec5dd093a1f9223ac24515e210140ed8239006e081c0f485c915ce11d4422885114361de223ac77d08ea17e450d85c488eb018423a82c109a21e023bec601093a217a2e4c5c910aa211c50d877c8f072aec4d045c996121e0c2fe8a1b0b911e0e030847505821e0c268c4d109322a32584c607093a2182560c19300c22b044d0474b93ee1d2a583c2f707f6075409c81310e362c1457881db048a08e4573803703d2081c3ac87470dfe286e4fb8a1b0a812c161ff84030e852c0e062803696030d1c23e482388120ecc19288230729284628e84c4884b28442124af3881226b2577caef15e52bfe0af8afd87ae0cfa57dc2d709dd2be6201871b15ef2b9c38b4aef848a2bc45774af582ee051a579c14700620262578c18d02bd2bbe09c8097006d1cf639e874115db1004573c3a315cd2bae1608ae987da0682573c323148902a6201806101512b962048a0a95c727fc2624ae18e360e8c38b4adf8e3a2b7c1b8861c95bf1c7438d8717098a0c8c508839289730c1452e427584ea12e252ec41514b90b4620682d094df0e8c552417382e629ba1bbc0d106ed29ae1d18a6a804700ec0114add82ee050256dc143006a093a56cc3e905d52b5e04a82f895ab025455fc2f707f6076255cc015002e28520bdc28f02f600da503c28b0a69265e04a84809133273c4ce417182e20452411ca1108451b461fc835a89fb0cac19f44fb90460eb436842d185520b42261c4c3113113be45084c3957e2ae224ec06108e9120615d82f688fb102424e842c801b00ec503800c86ef0a1c4cb426b809603a2086c13d02b1009e1358347066a03b41bb84fd09f613bc23e8481098604340138105075a0a6a19bc3a9066d2b4e0c989ae95a3107c289851c959f0a9c15f4acd85560afa565c2ab1591269e21689a708452b2626482be9457030c165806a88ef11bc23b44d9881a00f616684d914550086053803d00412b1e1d38a0a89671314259822e958b12640d24ac3883e2b0626081a0957f08a4115898c957b14ec2624abb8a3a12545464ab992f608b44c04ab78a3a1324161488b86460e8c19c488591162212259c4b30a490d7624a81a486b30d741f88358956b27142624ab3898a10fe21f89c0956310242164a9384920e6a4cbc2f1062526160f9823c9273147449bc495033d229654984c4891f08a411388a4830f123c0c34931930a24dc4988343127126164cb8983068a26124cbc3470692265a445c119111502b604a80ac91f3047c08d88f887330e5c1cc8354955f066c0ea4aad87920cb41aa4aab805e00b41e544b9847e0efc27284b89553001c0618460954f08e417c458f8a1214041c7457d8a0213822b9c57d0b1e15cc02f85f08b1f016c030858e8afb15f42dc805d0e792a8e1d48aa2954b0c8c19b4a8587ca0f9c5424aa386de0cda248c0c909212a861c789e10859098628484bd04c12a7e1238264953b0c0c1724a9b880a125a54cc3ff14152a5e26982ce87df0fbc26782be952b08ec4ce4a938a3a12544fc4a91834212642938422951f064c02d81a0951b064c0d040a98152109a24bc49713e92a2e1918338951308ec1724a8785560b02542c2c103422a0e24c84d09503142427a8336936b0aac18189b4835b103c0d64a77893229da0d6c1ad08461106220852694ff) (ReplayFast.packedGroup 6 0x27c201801d0472094404d845503da136c27b825f0e7a0e3c277875084bf1d3c155825f05c911561d3867884bf0c2c3a340ef8806163c2848ae7077213d425e8a6b04be096c077803f08a916fe182842c8947128c28d45bd8642102c4f944198326106421e45b187460e9c342402788161c0200ec01d004e16b63ee87db0d560e9c2d5c409153116861d185e885ef140c1c740a9899e270200ec0a9040e00720dcc19b083a06e2161c3050b91097638683750c39055e2018a78815302a40ab8403004e09744368607012a0bdc43086f107f6104c18283ab058509760548157004e08e42d085ab0b7e16c408183a3080609722d0c4030c02025417b885f0dd60fec2098305074e0b0e0ea81db13d902a60ab80270152168416185ac8b5f24e44d045ad8b5e0eac2cc45a18bfe102404a842305ee217428d83fb060a26940ea81db13b102a60ab80270b4202a22d5cad502622bb22d0c3a30b3102a605482c3812a2b5417b83fb02f102a620180a90b59097628484f514d505e60ea81790285055e013815704ba1094030840310da1bc408183ab10a50976013815704ba0b0c20183a30917129c27986b70673040c53542c380c2100c37583a7094e132c52d885e84bb10940ab418386de29ba0abc40315c22b9438e40a988122b1a00ec82315aa009c054801d0b6e10142fa85ab074e08e42848501071e17cc0ab873d0be1055e2fa83a7080a129c279832302060ce439985f6803b009c054801d0dae20a43a083ad108d007605480270472007439e8157080a060c1d385090a020e3c3ec41838d86210436a4157913a1cfc58288cc803b02a4013823905861d0c2028239104e1b6428b84bf084e122c42881030b1e2c441d883611056007412e81570526060a161c8270bd20b0a0c1c18307b90b0e1ff88270cfe1fe439640a990462b5401380a90b420b0c2f685af075a16f42ff873d0c06181c20585fd0c0d16f61d681030806145c25384cf09e6292c19e42c3804e208c56a80a90b42100c11c82c30e7a16f42f7860510830e9446645bd8b7a1cd61d385e88b7b1df42d442c3804e208c56a80a9058616c411c85ef0e6a1802161cad5058516e608185b58326067a2d0c403047216d42d085bd074a16e439e88cd0b7516e62de82390b6a16e439ac3a50806145c2538ae7097e13cc12f814f14d502a6411802710821cd421288430de20eb40544853958a109a39ac2390e692106411802710a6231c39e84030472109442083a50a121404054838f0ddd21063668841074e23362848501071d02a600e80a901122afa463c8531046009c21286b7104e2afc04480a9003a1f42413c3a3104d214e013889d080619e428b84bf0472214c387438f864a0ecc1c7489d874e0e9433e4853803a097a423c8d3108d20ee20685fc8dd3295421346cb8dd20eac1d486ca8dd31ba41d6883a904f0e9c1d286c89047009c56d473588061a2439a83ad0ff3007428b84bf04bd1cce1b8859a804f009c39987da8efb0e942f44733961e009c38887dd080a1f141d28ae48e63040432345eb874a17861d187ca87170e941d18730804f292401385dd0e3610943fb4027804e29242f085df0b661024211851b134a17ac2e081bf032617544d2840908060aa4182843d15620e2c49f45eb8336074c0ed89f70ba917a620485fc8bc3100c58785e10fa21c741d280610a2e133c52d87e68bc310942f0870e8a0b0ecc38c44d1874a0e8c41e42c38586166219bc33713561312161c3a5074617a2013cb0f0586009c098873d0fb608e42f584050a0a20ac26888528a0b101411c8505074a29141f18a988a0b08e44138395040214143fc851f13b517ae582872d09a21cfa013c0270fee009c38d8a490bba10960308409156e108a013c2c3161e1ccc2018131149208e439e8027074a10942f084d10c0917861d2859988062b92212c40300c22362013c73d02622c5452482390efa057c1eb83db07a629d419f83f7063e0bdc0e78201004e17ac2cc84250bc1009e2018a450f9a01841d9889d11ae233446388d506d60da4013477d8bde210403083950a0a132c52d88328e670b0c587813104721ccc1d284030a2e133c5258a448e6708e439b88230e661cf61948379067d0b0e39e8131161e08e4161877d15da20a442383a911a7104c2fe88548efb2094427884508260e9442885fd880a282a268c3a50ef90b0e39e8131161e292411c84d115da10142fe806111a6210c1d48a530585234e5428a1a8bfb101430385fd0bda103457c44d18e7a2c3c524823911a621b442e84d10bfd234e202813111a601843f087cb14b60e945294ac985522b22469c5e9074a234a58bc40915f30ea4505473d847204c457c873c962b0a141274afb87f607521c1c38302b929661d184fe81372c3c57d8383161e026c0eb81d9033629640f8409b961e026a589c93909892c4619183a3137e0ce249cc19312712c3e1c18245157e025c587458f86460e8c2c74b0f941e056a586c51d09ba2672336c37506d219b24b5c95312ce10ac4b54b0b806607c2584c31b1386107a583c30510ad026e04d8afb8066094a29ec4090a792bd61ff84010eb12bbe2068a0a946713745194ad18112285253ecad109891096212839490970f5c0af449d80be06821c1c383093a29f4098820710962bd4577840904720c0c211851d0a4a))) (q (q (ReplayFast.packedGroup 6 0x13d426d80b10112201419c87548deb1b5c273c3fb09cd1b5e04a81788d970eac1d186f08a6f21541918675080214dc426845505c6212229bc743012a1b6408186750a6e1dfc0cd81788d670ffc1d38a690dfe20ec3c040ef881e03ba33ac3ab07461b5a301c41f13562a2a2b8c401141512760c9849c8adf040430145078326106c28342e383da136c27f853f082627dc50282e303b602240c881d487cb0f9417342c1894e233426582c089f70c0c42f44f787661aca00ec01d05f1139e04a88231461133e14a8938899b209c36544bf881a282225ec4db05cd098614a89d31599006e103826100350f9e27f853f0859098604a826102f20fec1c8c2fb071f0a1c1274261812a1cd417c425b82fe043a07cc6f1033607540ed843107ce067c07e867480370804103801b10ca082407c87370e561d0c3aa81a30eb503e600d820704120e3c4328b0504b603e453486fc81f32194582826101f229a437a40f9855603e4566823b099e29fc381426190ca29a437b425b8036081c104838f10ca2c144ff89a10df1006e1c782070035068e155823b01f30a5415f825b097a133200dc20909ce101427d88990a2e109c0f684bf09da126427b81a3102a1e24434856f0ae21b9441c82950326055c130831904b60fa415682af003609cc184819f01f2053c21c83910772117227dc5e9106e10245168acc89cf101427384fb15ca213227dc4e709f51cb64e2842289f710142f488bc89cf139c1d683a50dad139e41483a70d850e3e10484fb040e0e3c5828865033613fc28e872d09ce1d52396c8650345139e39289db02ae26fc3a8438f84121cb4390873b0e8208ec1818295071e26b427344fb840e13ec10489c7113210140cd81790a2e138c2678089100a270442c49ad81120de44d649c79132101442688bd90aa22f441549bf854e271a27dc20709f610144e68361137e26b64d6833e939b2b8c26288371596147227dc2090336081c2028ae509f60c0c20484230a36149428f89a509da16842168319070a095c41449c78652299a4dfc089137d270e2138499033e0f9c50549bf881217a441b89cf100920de41b83a5074e1b1a402c2ab14f5192e402836906d6192a4dec3030d5d201640283750cc126d6207840b0ef526c60c9840f035526b61fc817893531f6c1d987d8931b10244d4842291d726344758317132524fe03781b4927328141808a3289cf0c6427382e8913b0a1c18a44c7898e13aa3a2c30506061d12432c89d10c923661ff8ae291af1b9450286de84d30b2c028801904d1235621188d3881e10343b348cd880a26f2463c2bb132e0254411c2fb050e208c18a48bd8476115244cc899074a0e9c36648998de20eb44214867852a261a41bc6e3075a20da432c6b5075a1f3a42fc3050fbd214e07e819e908f271c0eb484186b60d5c41ec28d0435208e01880d5139911560f684db0a1214041818a2f153a02241f483e5072627b409884548ff30c1423e477d81fa16d23a9c40f0bf91cd656a820715b5137e18289dc89af0b3426b84de8e6713144d6851d07d624da1aec35d09891cc618189ec8bd70eac35a438b8bd60e2c38d45eb871600742f582090fee10143f88b170f9d1c061818b068dd3040c08086188cd70c6c4e18a2482f305e40ec4611806a2c2a305c2950631181e1b786368c0b0e8c54c460382061842300c1d702622912210c3ff084117de1fc81d28beb13cc19e438b871617d42fb871d0e7a101411c87d1074a23343fa45f78716080c00e42f793b60bdc28e45f587160074101838b0b560e9439e840908461f3428d89a504be0c143e3448b93760d621c5c38b0bea1c742fb83a3080a122a2ffc3050fcd17de3f985f5871616ac2f6c3a30be90e2e1c585eb840a00722e4c19b03ce074a1c5c38b080a172426887f3094e13cc3988a6a8b930e2c2f585e88b630b54163438b871608e438b815d02622b7a2d0c30309be1504517858f93b2022451b4537880a1ba21c7c73b0cfe1cfc1d3838e89df101427f438f86060e3a22ac1db03ad026e1d18a6d1549007600e809b04721f543ee840911321f4a1c7c38f13c2097a214c1030202182a1c1cb0d083d09464df8aa48137026c00e825104721c9c37187530cd603f42144251803a0e0c128442990d210245784337874e145a12fc3b3082210b204dc09b003a081c12841a38556055a077c1930a26288204dc09b003a08e4077825f0556100c51d85ff07460c8c2c78aed03da04c426d82e50a6e10a404481a284bf1fb42d087350dc103be12f85b101dd097e2d8840315ca1d520d1c455135d03be20188bc8137026c00e81a30706071c11c825f09a2052420185c9117a03bc41c425f881228a42d0877d1069068e00e83830472097c3ac87550556068a12fc40904be0c8c514872f066e0dc4311425f881228a43a741a3857e133428085390262057204dc01d013608e438d8061084a21a44d888608137027c2f6809b0806007411c85f703461cf435b83a703da136c27b838f09de219a0d1c5f7013e17b404d825f003a08e403084030bfe0e8c57384a703da04c44e584db0c02040c0d1819103b2022429b87ec8c0313bc37245ff88061bac43283a7117917de212825e8beb0e9c35845ed803a09422e4c403107a26d443244558322076212fc403003a08e412f83a303da136c277871484bf) (ReplayFast.packedGroup 6 0x24f4459814f11f5052e134814b02a622c2134c8ad029a23da12ec911116e054c4a5415188562442006c2070019038e35580a90d5900361bc825d079a068c00d87e307aa0d840ba80b10112024c10f82d700360544262851b134a14742508145016600340ed898d0dfa27dc0e58794801b0bfc148809f12d6071403f807501c600dc0b0826908561e144a78915114622ec0a58125001909a613480c311c509760d1801b0fc60d841bc838f01620224179801b02a20c1417b41a3834613f20e6ca39079e09920d1c2070dea068c126832b079a0e741bc8361098a02cc05880d701120254098852509da148c258851d09421c6450a8791063a1e3a0d1c23906c2092c26780b082eb1cf441181750346063c00d81cd0a62289428e8495072a09941ec86950f121dfc12e89f501fa1b8234ac3150d290e56512851d0a06125441181750036063c0e68531047202cc02580e902660f5c3a041338f121dfc12e89f501fa1914321813307291d0618a874b010a25b44b7842b12ad1a5616b874a8cd70f6c13241a390461cf40c7824f0036289429284ed07ae290c05980d703460bd417f831a8347289428e849503461a543c489f50e8219aa0c7c035031d0bde17a823905ed208e1958afc901305bc0a047e386c20de40d147b1819a01ba298c03113c507360e6853082eb2aac0ba418f805e063a3d5c0cd013901b6066806c882b216420a88608f3b28e419586a280d7014403541b7880a2c12041c1b7010606f2395c17d022106060c083ca82a30544395425f851608720a8c25f02a21fdc099879e82a31ccc37e81508f1b06f40df47898f360da43c74785928610ac4a0477f8c2a1a9a0d1c2610d2a068c20487410e5603f421083ad0c711d063a080fd13791d6e181876883471a5413084c50a3a12544fa87930f1e1e5c3ce81a30f21183630a860c8d7f0dac35f465f8caa0a5432f4741860618fa39ac3050f551c6638687130e1e266438c46db8e8218a2282c6db10f223e447741ef81fa27d20e6c02d005607ba0a8c3ff098a11f428e8505039a12540cf815115c5185639a83750c291d464c1848f1321089e113822d111918561b486148e6b1bbc1b686188d470e841e281408d370c1439946998d6e131428e8523094212c434c8a150cf11a6634c86a30d3e266434d44f789ee1cca395c72b09ef13dc35a472b88fa1bc436686ef0e6a226419284110e562a822bec3ff0af91bd61e68a388db71bd436d474b932a25dc21589928e870a04152474183ba18ca39ac42d08221fd2399c409134d1cae2a184ed134a0c6414a82571012100c0f642f78f8e1f8c3dc87e50fce0e9417b47038f3e07743b8431d852a0c7212fc25f0dfa11f438e81950f3d1bf628281950df9097e0e687f70e3a1fd43e8840504be0e9422141cd898a11f428e84a1039a1bf63ce83b30f351416282871a8def1ecc1d987b084d325cc4b8897511c62344134889683470e940d144cf811213ec37b84c50f861fb43e884cf0fcd1bde28e852509ba13b451783190f760a543e446f5824a046444146e5912a252408f892c8dc70ac418589d68dc3190c1b486368c3f0da430f46dd9122003445a42618d96098236dc91d11f2222236bc79303ba1d92365c3030fd90076204801c81c3038c07040c9819207ba342c685123a048c44446b386d61312130c7d10fda1f7413087c28d2b1c3438a870f0e220c0c13043e187c227d2344c1c5127d1a16090812b1105163e195813d073a0f4c0ad4571827a0e841ce82890499150615580f88a13040c39944e7812a0bea25ec8f5120e0e3447f4415847620ca1c4c06711bd03e625e81ec803b104c20a87848037006c00e87f101f2007400d854109ce066c1c48571040a209a1c4c3ff0b5614241d386d30d261b6c37082a914760e24077454181f2007400d8541118e1a141d386db0dc226f4204858e8d0b16ac07c454181f2007400d86d70b560e9c36986db0dc20aa420489bd0a81180e19e87e08ae3066c284833d0ea61e02284c6b30d090cf61ff8aee81f3007400d87f2803b0074284833d01f2066c0c885eb0802109c24c819f020615c219ec50908021d6c19e86888bfb02540ea4539861614e22dcc3ed05cd007600e80f90a120c0c20485b90beb100419e45b98dba163e15885408ae31d4c34a433787560cda2a0c539084514f615585398a3a146c26e89a50b1e0b9a29bc049086911d620484748a130e8c07c840115c90b0e4fb853d0a81007607c82c308120074463853705860eac2f480f8803b03e420482c3003a142429bc6e3074617f2284c3ab0ae1007607c809503aa076c00e85e907461ad200ec3ab012a102420089ed05fe007227aca970a350b0e07c840105861a0c19ec3ab15c90b0e07c809503aa076c19e868115ee0b0a19ec09503b204c40ea81db0756100427f850913d614fc28082ff0e962a9c29c43378802040c171c4a709e6272c0cf83eb067903e607c82df0d96100417184a703da136c18180b10112235c173810307d217d2171c6cb08021d6c345874d06460cdc18082b109c60b8c17240f981f2231c3f644558746180a19cc37b05b503e600d87f30d96100437a80f90de21b94191845505c61b7a07cc6cb080214dc0f684db084e126427f853f0dea0ce43ad88690b720c0c402878d011203e219cc5370d961bd420081ed0a12)) (q (ReplayFast.packedGroup 6 0xac426b874a81db12cc16a821b13760a2c50e8035043e20f4416880b102a10343a088130e7a2044076836108aa1934080872481db1d0440988150c9a0dc423e83f907ea0d5c4c5838d128a051c0a1819b01d920b616a89bb04360a2c259882d040a2874512852509da182c3e4482d943a1fb2259c2d5043626ec1458a1d0416081423086cb09660dd4182866489671b2c23084b308c20c1414a882c882f0ea4526425d8822105a05ac0b504b916fe20985be85df0dc4177483784e22612225c0c708951e6e01d800e8db3028436c4133850e04ca336c4051385141e20285068a2b0dbc3364461860a202a118c9bb140609920a6c3ff080a1d52060c2310a29007e0a6801e800f001c06084608d2b0bc44dc44f387fe129c21084f307c62a8a275c60b09d213ac278851f15b22a8a331c66306e2213a2f5c1fd001907460e8815a8b730c143cd45b193fa268a2c8c2bb0b6113d627a841e8aff045c4cf81d28a730e8c2f54417864a0ecc1a5417d817602e455e411782fa045a1a8c6f507ee28fa12ec07d04b904561a881148397105c539834c80bf14fc25084dd0b72072a02ec05f0a720174030857e8a73164402d873e8a5f0df427e445f824a14ba0c0c45f0302074a095c13d02b904a6094893b1232046c45341298256221c09488f287331d040a28311073111ce1e08694813b066c04e4199856214e209bc19913e204dc239808e8eb307e400644e79462139c071889c874304f41d046f584920e822a0c4030a8111fe14084868897020403740ed8b5e0572008c11b01da0044082847f08951a5e11a82a48b7702ec53840eb850e03aa2cac28f062915de0ea814684df09bc0b6845c82cf005c0b3845c802301140084253850e094a2bac76b03ba1e6222bc68d03ba1a5a1cac7dd0bbe018438e429b80a20e520e2c0750389084e146822282e3115c14d412387821bd2000c0010425047608e8905125a046c44a411d82e2048c08e887882e323bc0948882829f05c42d78144819f076406781d280bf15d42f9805f0b7504ae08e812310fd036e06d8576824f0eac0a740db81b61652090c759024e04ac0908759024e04ac43b48278c3a10a432041278eb2049c094811d1101048609088749047227c115897c8fc70fd41fc83548257048c095812911d91e7615882e68da30fd4368479b83ba27b23c6c37102020d723c4c3a509fd026617d809905e9060e1b78182832f065c02b81a08f0b26ac19d477f926e0fac19d40eb85e203aa078c0ed01e2067a22cc4590db91db6025815e84a30e8c12842ef82020f82129c2ef04a506ce1fe835f02fa06cc087444184922b5a0d5c1dd081e0dac0d584410989038e06880e28357042c0d547598eb2221443e47598eb2047c08d88fc8eb323c4092891e8a1310241d5850883930c0c558418394da060a0ccc1dd033207223a5c2b11511051619681448e830f0429946e592a20d1c49046858f3607743b6446381720124231442d8d0a1b921f2c303134a136c1f2842c8c4f100c27f46198cde189c08186188e6703f407f87588cef19dc37f80fd0d2519de08080ff0ced037e143824c816f02dc03d80de8e3308c450146fd83e609c410a46cd8332072a04cc0d1013116be0bb810e84f70a14111418784f609bc18c417f800e00240d7411582fe0452021c043030e0042198c5af066a1d4a077c2a9080a03bc19885ae8d931b14366860f06e20dd436486b903fa10fc36146f5865a0d5a21fc43f14491bc61a4834512bd1bbe43686e18752210a36fc13f0272006a12ec05301420104047825d001d1b7613881f304251b6602980b5011d1afe195839c8d3327e45418a5a8d2b0cb450c461587522a6226ac2a9059a2b2426a460d93f2028450a45ff80a20ad4167453b84720e6a1cbc397049d14c60458a048a07018454644f787520cf20d5c199035511e61a48b0081bf010406f8479001d133e49182cb1255125e0ca843c88e3066c50b4313943204f42fb407780ee0c4a21dc40515e90fbe2028ad2872b001c21d4313816e01aa17bc06113f10bce02d8a9084d70c0c4ea4269873a2b741af425d88e2111a039c0ab00e6021a0a8c90902a2245203fc3a506790036104873d001a01fc12e40c5818a027203fc07f001a057c05880b3012209aa130c29d153d01fe006807f04bb212c19f832b037501fe00682d700ea052404f815d02be29d41eb833f07f20fc405880b304ba073c03f878c84bb224448086dd023624a20e6c9131142046c49a41bb8a7605720d1c3050a1905d61b587be829f2b34357414587820e72006c2090e7a00340a2801b02ea053c0db87f70e3a1e7c1d3849682eb06dc35286d90d161bbc378819508220c941f782a90dbd053e38e80fd0c8d052e27f8862828b13f40a281cd028a003412483d701620ddc16b86b70d9609720a2c14510460de4195800d0f3a0d8405883cd01120ddc1ce813105ae1a642ff825c828b0034058809504c104ce189837701c703540ea400d8e7a00340ba80e305fe1ccc1d883dd0502081c0dd80b281c7038c3258145144a14742648133159e0bd2099c1a301c6006c512851d0a06125411c813281c72894292800d02ea0b5c13480e2828b068c0ba814f0296006c16b8144829f05d40d1800d029e0b5c134c94d1172054c489414f937a13da0a5c6150d7e18320a2c1450296) (ReplayFast.packedGroup 6 0x1cf403882dd119e23a402e80db02160972038c1c3081e107c28e849505b6145410180710b0613342bd42d9805a019c1be81c312d207f416c42fd80ce00b42f581c3001a0df417e4011801a1cf40a48113065e08941be8969120a24b411a8895002225921c4c2dd12d1019e016840f083e147424a8067067216142c34339805a10520d7c429104e03fc33c406d8e2627043884067805a103c20f851b0936070c1c486410b0e1c5c0c987e1081e019c0d7806d02160ce43f74389805a103c04d433980ce0e2419c88e08b0b1c5c54785d88afb0eb42cc41a98552103c0d442d18746189a0d4c3250afa083c1a681a905a101c61c48071018e214228ac5850e262a3c2ea44eb951e1c6a266c4050f11125e202849686b714541ad41438826050a217c36f09d5007e01d801e88330ffc32643dd8802129a1e5c00513bd0da6202841886af00b446c43558aea0eac22b42fd85b225a2151c06114b508663bc86ff084a1712087c10f06ad00b61aa836106d20864151818d005e00b41ee83cb0e7a0d541b0836904320a8c0c6883884330da4100836106d20bf40ba864f006a043c10c42f9812e10bc17c83fb01c510be04b82fa85fb0da4100864f06aa179417e8a0f006e056609c815885fb17940ba801d0846146c4d28617099a0ec421781db05f913361b084cd0e320f7217ecab105fe0bf432546178bca0f4c3158175037e1fec30b80d112d50bf61c5809715f60bf2315c5e502ea0da41b082330999185e1b08a0106ae07522f2c62b0cc513363f183590b5e033a259c33d0ecd009e2078026871b17941c64355899a102432485ab09660dac1aa865d075a185a259c4b306aa20fa266c6490e7a13342d5464b860a1992324c36903f217b62d585390bda1fc2315c1750db60dc42ba44d78cea1b4c1d3884e898f103c54c44b3875a0e9437643698ffe131c1b484d70ffe12cc10186490c960e94315464b8ffe194c1b5881c8c571d4c315459f875a1d4a1b4c4d70ffe1454101836906ea05d433886310cb6103c328435587fe108c1aa851c89af192c2cf87ff09ad167e2cf864b801a12ca2cfc7ff098e1ffc32587ff02ea0dd41b48631081e108c28e84950a06167a26bc4c70c96109426b462b82ea18ac1b587728d73200435c83a50d8120061d383ad1001089e113888f0456256a3ffc73d096506f624a877c813b02740de46c981c202ca333c3291081110e22185be8c9319241b587fe86ab13fc3c483a70d9105d61aa8201109a21240ba840906ea0da442a883b0ccd0e3e1c7838a82eb05d431b485586ea0da414a865a90a32244467807d11d12136103835485430a8414e803690931cf41aa4817875213fa328c3a515310d561aa864f8c861fbc1b586408c870d8c1b886428a2b14543288515102e193a421c141073d188e2b786228ccb0724332481985760ff23fdc1db0cc711d4182881886ab12cc0ff83548caf1fec2ec4355881210741b088430cc60cb41e08a9306aa082c40c8a991092195c1d487d690930aa418284d8907320e41ee4843896610741b0866303f60e62331c4090846147426488191382198c30287d690730ec441c46658cca215a41dc3050e5919961b8866490731a6c40c41e783ce07a401b48198c7a0dc43f04811861a0c5406882fa8ffb1ff440888188ffb20441d287fc878f1024181872c84330f1c10c83588f631ec40de483183b60b0a417c2c30fc11af618189970d79017e0ee826b0606022c02f47318d9a1f0a19ac3030326103c1ff826b0e622af429f8335126d1b361e486cc88c30c0c23046cd85861ee224fc1dd134a127c4ea82ff0d9a0224240453383ba022c299833513dd14ce0458532891716bc245482d80c22b0a299c1ed093e27c21e4c76103ba1e3a142c3c9155a0a142994813902614ca40dca27037916f607f85bc902f0dac40b40c5818a02c2036c06d016120560308698902726ec1af481187520e8c400480f87560e8c3604269865a09a2328c37106c61942406c417142119ce51f8a350492073c1cf830f054209922fbc13d0bee0e82062c0c5016506ee0af818b031a02cc0588b03053a09941238287071606ea2e5c3a9094d046e464887302362302287c1930b950096012800e82af0aa40ab436d874a23621b3ca9307ee28d21b2c13d147a075c1fc819b01aa143c50c435b86b60d944358373103d0d961b6836710350d6e32a866f06ca19ca12dc3f907ea0d6c12d87e29017096401147fb884a1f5a391c04904dd1936200840310a1189616d8a4e872f00bc015831485130a241cb435787ea0fe41ab461f87560ea43644607849214ca2f4c411060610c22f2c7150b66022c3824251880209422e5c40f1585165e3b583a90ec5131e263872906ea1892279c36f075213ca26bc5e506d6165a263c36b0c3d12ce259837106ea1ef2259c6070c8111562e581dd0b810e3638289f10de50b363e2870f084a17420a3c4250ec903b60ee89f6807b0b544dd821f0e8203b416a82050079050e1588301059900f64dd821b0516287410f8a030416050c0a3803d071a1fec39e882f06de10561d188d8871b0c0c1d2823b130e0a542f48722828f087c105803d101a20c41818295156a0dbc39e885c807b103415883010079050e0a382b10602050c42188210c16104c2634147882a203c41986cb10cd050e18084130fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b612482648007102420f851d09920f8c46c8003024e1aaa001c05b00220924132801100b609243a0840905be0f8c14e83d505ae08844c080031311015617f836680070064005841f0a3a132428d805b04aa100446c806d05b2143c5898193066603ec21e805500050f8e1d588d8874307242458a9c85e709241d085f707ee19ca151c5a30d1e1a4454382a310090b662d184f70d1d0a8e0508a5080b708bc288805b0f9508be288805b0c0608bc1d683a50546144402d817503361f843f886b1142e0c1446242a38a22016c11781750bb21f8438b8799081a0654179841f0b0e147429284c909ba13b415185310fae1fa4182860b0b221ef2117c0110a22016c1d687e10b2e1ac409584b90f31016e1f1856507461f3c02d812b05b1016e02d833d0b02159402d85d10e1e05d4262851d09ba08bc3c887c90a621f1a117c175098a147424a81970a36269425084090f2206544fa8ab90aaa0bcc19980fb0b06293c24b82d50f8e1ed416185bf060a0acc11781e10b62162e21c87228b0315942c085d08b0b018457545818f8a1c3c030878d0c710cf60ba88d880b7159419e8763081e0dc43878a7700b515961d483e3867a0dc446c433d8c720ea419e863c80bb0ffc02e83e315010bf619782fc8a77104c2dc431581c60c52297c26b0392076c28ac3b1062506a64dd81a8893b1a4c0d586a08903127424045118e7a0b36100800d059912c60cd87b103a9122e1d8853a859b0824204848b059a144421042cd8a2a1024245841f0a4612c429782cd0fa61f644cc87b68a2b1024245841f0a3a132424589c10e2613dc2ea4511859a0e9438d85dd09ee1f6a036c06d0cfd02763d5809c84530c344b3895d12c6224411484608217042c45544f780c22a144e8841e89eb127c31a44eb83d6254c4ae83c985920f24107868489a3206c0ea44a384c60f3c51c449d87520eac307448f8f4a0eb4350448b86c213f401644818c260eb432c447b878205143a085af06220d62219c40d09e910a61968812882f1f443fb823b0fd9000e0f98003106d10563208639101a18ea1efc4d10ddd0f7618089b2872308ec1ef4369881a102c42d434785ca266c1a1c2ab10890c961d4842685fb134437042d987520eac35441f185fe0ec41b340cf83a6033c0f842d194c614441cd42c98ece07743ca4269904608b4247889a843b08741d483ab0d85087636983ad104900d610e851114c600d4421425d8d460e6a08cc86f023221c2113c3c10e82122c0a241a9878209a208ac5af022a1afa082c1051105060e0c18345068e25820c1c923068624ba082c9230452249a072c87b121e08a448540db844e22544b2822912bd019e4b0892f068e25ba02bc4a3083d004602b80110edd015e06d806700ae004401684c50a3a132407286f913821bea072c75901ca1ddc21285c281cb131428e84c913821d9206dc0570406019e008802d00cd015e016801111b20e943b1401180ae004438d840f005a107c28e84950d6a1df4322405d883e147c1ee401180ae017438d801101b6080c0c9840f005a03942ee40db80ae1c6c06d87f081cb20b43ed40db881e00b420f851d092a016c322405d8022015c38d840f005a107c29284ed0bba10943ed80db0f9e1f940fe805d0f81036e02b87cf0fe213dc3f2401180ae1f9402b801103761f3a008c057005a159c2b2809f002201d4207841f0a4a13b428d89a5060a27dc2df8ab5063607940f18187052e279203fc201001901b64e0868080af036c03f802d01ca060c207841f0a3a1324036832f081e107c28d84d30a4613e428e849507fe2a342da84ff074e1cf40d4850300ae1edc3e9855b0fb20c94107810506d106a62e785d50ba606a42ed418381ca00b4207841f0a3a0ffc0c1878904061c3a0c1c32f005a103c20f852309f2147424a851b0b6a080c39e8421151a0e9c1d287b50aae1f1c3e685d1064a083c1b48057020b0d34159810b086603c423d810481cb00b4207841f0a3a0974072870d03061c5a12ec02d081e081412e422f8a4a13b429184b106320b24117425d883e14741ff84ff0f12178206dc07f005a036c0fe81f9081e107c28e83ff04ba1e24387425d892a097456485030ba9097626687c481b701fc207802d01b607dc20f851d01ca1c5c168871081cb195c1ff8a5881b701fc2078011005a036c20f851d099201b420782d90cad036e16a8a4f081e107c28e84dd0136036a03fc07f001a039203fc0e503f200b4207825d00fe10841d2843f0f8d01fe3e9807f0f890b6620f851d07460cf43e384170fa509762f580e4828f0aec1c8848081cb00b4207841f0a4a13b4072882f0aea02cc52480d714a21fa2072c40f0c09036e3e587e1152a1fa202ec3050c150046008876f0022162c02e802d081e107c28e8495002213ac2ee405d802200b4207841f0a3a125402e87f10bd61c6c24e87da80bb0044322802d081e107c28e84950e36016e08085b4802301742c080db0022017401685c10c521a34379805b01fa0d7206dc01100ba18a4379868d005a131428e849503de006c3ae40678c521bcc033876a8023004402e802d0de617040a3862900ce1dac46c83a504061d8a008c05d038600b406d80110ed5036e31486f300cf0c8c1d1810115e5017617e8067005a0b6402e407193720e2a02ec0e5081e107c29184f90386) (ReplayFast.packedGroup 6 0x111422588dd000200f2029c053125100f6075892a803f24a449388cb0072220c01e879b02a6111412a825908de24940478923017a24ac1bb80df11ca0b7c36c801f11cd02f601c83170002239c04088dc811f08cc4dd403d924e220c1128105045a24b410f8353069e0b5c16d82c5007a0ff2029c263039d007e46580a500a61114223846f08a2023c46580a5002602fc05e892b12420a1c2488173003d020606380811251031e063801301d1030600980c10e86133a11ec0a7115d073e13e80130d2d008601088ae82e30f6448e401f9236007c48e4163925e059448e41538f3600ec28c407d910600e4224800e80f30f64282406f88b21e6a027c3d51259012e1e7892e808f08ac021c719124500e6494803911ce010c44180791195010e22588dc8073220c03e88ca80470c5c4934013872e004c491802f0a6a24a2009c047124e24ac18b88e7115e220c025891d009e054c4928023002624bc0b280390a0a010a01cc06f1239008e0238927062e239c457804b123a01bc0238927115e220c136804f007205c40114153808e249c18b88e700962474457888304da013c0f9825900de202c229844f0956129436e8301047901be0a988ee8027012c48e88830026011c493826d009e00e4017802b04aa073c48d8163049e0e0413c848509121124554879b11ba01d4037427994ca23ba0e7c2550511013e494804f005e14d2027c105008f011c1e8892e809b073c48d40478e32248c13c804f123a0594457804d11ce00e416080131106001425a848d123a141402388ee8583013447380bb072e24aa126c37d0019089e058813115a1067604a813d0339070e0ba8abc833b0d9456a418f8eda02ca0c6c40305810616158850682df200c39280610bc5054616f830c829718640a587330dd21a2a0a5c66f0e661baa07fc2b1061614a2077c81f07662082076c00b003209c422e4047808e054c0c2407381da209c38b80fd0d61017602e8361005a05d41b7807301de033c1cc40ef83fe2924398407380ba00b41b0817506de0ffc03980ef08e6081430f81ff08c2052a077c6cd03ee11ea039c3f3058e0f043a08145049614d42d7835880bb017410284c50a3a13c453788d907521f3a02ec14500e60cb402e841d03360ff4153813d10320c343a0823907820b14058808914c2131428e84dd05d603fc0a8407380ba07fc3a0814500e604ec062815f016602c4125818d160501ce20e80ee80bb01740a283c1044e16bc067835908f616440e1823312d101761bd81450b5e0cbc06781bf0e8201cc12680c5027a063c282848100b901ce3a083c1065a05142d782c9033a101c20f852509da146c0df8a4904961cc4312807301ae038418e816f0ec6141427a419d86be0ff41888a4903390b261f9842885530de411342778a3a146c26e89a50741000623384a9059609dc0008a2a854704ec0ae429f84060b3214ec1750a590a4e51189fb02b506a63e187dd0fea06a43f3426994ea1cac0e9424785420992114c2690ea10886101851083e30ec41958a9283a3100440b41af84ca08e439340ff8c4615bc07f868283531044107830509a9065e154830513ad043651a8a930dea28fc1cb80d102f5006e04c801a81df06a43a040ed865e06ba067c01101da03bc086818b07a6033c1fc8a1881df03b4077817f87b6057a077c01101da057c1eb8265048e06fc0fd86cd0436036a076c011065e03b414f80ef06c2089c1ad40ef80060044076819701320a4c0bf83db07a203bc0e188951292070c4828125078e188a077c099053a26dc077419781da0a7c366836f02fe07ac0df8957120a115c07f86da82ff03b414f832f00220f3c1bf832d0e822a4c4db40ef873e1b7c36440ed802203b41b0864303f6089a076c0ed0006004419781bf01de07ec0cb837f013205fc3a0419783f603bc0df8205071103be07680750006004404c8409037e027c18680ef12da240c58483d71126251c22f8abc82ff0b6c4dd822881db004403681bf03d60c3407780ed12a903be3a28509137903b6197835511b1026652083f704922a4c22082f90b29022e295826480bf14b40f88abc80070044076805f08e6000c04583310b560eac33c408b8d1a0eac259405f80be022c001801100b6026407683c1065a2a4c1b88633080214cc0ee82c30fbd03b632180028117022c001409980be000c045836f0d9a004402d845501320cd42eb409986c609243a081f70be603bc2fd408b80b61704008809904921d743b4808b097e1d9a04cc37106c600443a0863080bf016c00186f30b6600441b786cd01321c1402f871481330d8c124874103ee1cfc21f87488007000c04c80ed0022049c0ed84fb1579049e09e8313142e075c1e981d081db000c04c8127098a1494276851b0936269428e84950812100446c8221032e0a8c589819302fe03ec199851301da0724135805f056e29441e381e50aa6162a076c79701da1f7a151c4c50a3a13743ad87690eba2af429882c8844311542eb826b0b81049e204841f0a36269409380110e2a14bc37941278812107c28e84a107190266001805b00220bcc124812705760262093c05b03f6016c008800304921d0417982d7043e06fc27540cf827a033a001c05b040a000c204841f0a4a13b428e84dd0992125402d83e3024e0a8c2d286790a061aaa093c29f0022)) (q (ReplayFast.packedGroup 6 0x5413740c7802a118a062c01513cd030600a8434817f005421b4029802a00a205ec01508b502de00a8438816b00540c440b3820218fa053c5ef106620ac40a87a6814b093427e4097959606bc2748a1e80331b2c49887f4802f131428d89a50a3a13742648085002e0062042c307077611f2004c0d906120c6a002c009000a04ba00cc01508ba006439d83a1056e0ae421c4019802a0afc15782ad13cd005e262851b134a14742648109077a00640e483e9057e1cea00ac015010a158c04b854e802b15ac00a8567005a005c2b180858ad602142a2808f8eb2144200bc88b14ae284a00ac0850a8a15ac00a8017011e158c03185f50a96153c24985530336067450b855f03b60c0c0e1408f8a9e15ac0428545002a005c24985530b1e152c33683ad0eb2155a042c0850a9e005c00a808f0926154c009855f0ad612fc2ae408f8a9e023c2b180978202151a047c0850a9e15ac21282030ab502162b5809f00b50206200832480c700440438063010204ac27987308103018c2fa8081010e021421786a6810b0bfc00184f30d7a1b32031c5f5019e1aa4043801102561cc40018011019e02040478087018a0b1c151815f0166063c16d80e1010a092c50e806304be1d0c1eb80da80c7018c040408f87ee0aec2b880c481171c2433e819d0e5d021e0ff80818102235428e80cf010e10fc3e24087875210fc27787108103234c06786150f8d014e262852509da0c14305851b09a61fe455e816d0286014c371807d841a09d203cc97b131e0d2449940778dfe01842e2407182360464092811f117d01be181853c80d709244088a3480cf13c4080877e80c701740014057881a107c29284ed148e1fe4182817d077a0eec29b8318808f011c1c74053881a0e0a028c4250f41013e0ba84c4809b062c0ac40418eaa1d34020873680870b5402181fd0b2601341d481f70b19013616a804303fa164c2bd804d020215e2026c40505c5012e12a822e8087010c0fe82d50096161c1b1805d0b11012e02181fd02ea0b5400185868087010c16a81fd0b0d011e0098070808707dc26282d5008501160e8851c808714740e8858280831d2c38d403d83ce004201dc19b09a100e63bd86610e7e1df436a4013840a004c020820b008a081c0fd803b007a0e2c34a81790336096c008835b007100f601d801305f2099433583d10542010c2e4803c80871064105817702420d641ad804305ea0a9c023804a8077092401d82f904ca04fc150404b8fea19a41078654808b0f540228264808f102420f851d099213fc15f84d6808b0f34020820b0026092410381fb06fe0e2c34a825302f20fd41fc835f0366211a020c01300820d841e683d5040e07ec1bf82650c0e0e2c34a81790336004401c404385f2022a020c013040e07ec11882d7121625744c0814b02ea06fa01fc6770c361824081862e807b00440df814b097a1fda01dc24906a20e7c04b83c5048d00e63fb82510fe5004e01c824500760bc4124815f07a6062c50783d701aa038c55781d7021e06fc2d7801104f6000400987f480770bcc1c5803985f209943358159054100960fc851080470aac13b40218112076c557401f844e057200cc40b00ae0d2a005c7f50e06002a009c6f100cd002e3728956800324a4000823300150006494800b043620f410f800111ce112c005828b1256220c38c8927008a24bc133803d124a006401c88dd0186004c48e81650a0a0f2a009c92f00160a2c495800111ce004c2158920802700cc290829303721842005c00111ce020446e8923007a249446580391106002c00f80130db9007e4418923003e0412005c88300162374491800111ce0b2c49580cb004214ac0824021807a24944918271007200844938045141a003a010c00108fe239a009c4ad095e11b4226802500d5002e46e800b124e095449188af110624a401d88cb00a200f44928271003200e400982350e860304495806f018608ac0108134801700f44928259115d000600580010045008649683d9079e058a000c00b01ae232c01c80210002089401f88dd00a2010403b846908ca24a40438063057a0b72020c2cb008500fe000803d124a002c13980bb003200e44418041007e23940668047125a012c16f87ab009a01e41e5404d8026058401b8283125e05b40b4804d1241012e005871912460c140008883008e24b401f88e5009e00f449281f30002220c023892d00820014005827301760064076845b095612dc10b82430766012a027c0cd0026058401b8283125e05940b8403f910601044658021007a249400580bb00720b8423b86d8800300fc4728001019a220c01e8925001609cc01c8013000a01040078445095212942dd8161006e0a0c13f892f124607cc36e86fd06020ed41214001801600e446e88830082003c2228001008500fe005803d124a232c17080b51105008611e88ca801724a44958a0700160414495800b140e248c441801f8456013a005c92b0016232c01c801311060104007844708a2007c14082a504aa008200fc8af1196029c00f400b844a00f44928a07124607cc138800b119600e40098235046e249c441892d0092003c03e8445095208540c1830f124202e40b3891b02f6034406988e511ba028405b403d9252232c01c88af011e248c0298927003e00fc05380a511ce23944418105001e) (ReplayFast.packedGroup 6 0x14742648097159a125401c83ff0a3e129c26e851b134a030c004800501820ec451c8239022a28bc13b8a5107da236c2db80990146042a004c68f0cfe15340144005812e055407e80f3000a16dc528800901ba005a061c097159a1524310862d005300a43c140ad80ee02ec056806d894601b2060c1c9012d02ee27e8076815b144403b409f80ee027c1548010813f0a7c03b40998df22acc37d407780c601663f0876b081e0004211851b09a6147426e807900b2004404c8097149201da04cc301056226744eb82390e821fba046c7811346146c4d2801113ee1a6c0ed85150ae90166000805900f2086202cc011013e003c3b58717032628943c1851d0a36016424a84a10992126c056808d0aea1e644d88475131a06b40b580f105fe030c060408d944a1494276851d00220234358857d0f9602645288096815b289429284ed0a36269428e84dd0ed61e0c2b0809f07fe035c05d80ad012e00a427f40bb944a146c24d851d0992128424a876b0f06016400885750f3226c423a898d02d603c417f80bb01830ec45668381012e04dc1b3857d0f950236008819d1596025a014c30314ba0c0c13581c9078e294430581e503c6061c14c80c7005212ec4f4808d145e0b9c1c282b7047d02de00987a8816b131429284ed0a3a1374050ca3b14a228bc05085f0814f0d8427e4097816a029c3f68097002202943f440b58fda018c04bc0b7012e0e9c0604097816e1fb405380d3019602d43d68759012d02d635780b7070202d406580b70fda029c3a787590e5e0e942d540d38d5e029c05b83810fda071c06083a3012e011c026819b0cd6091c0ad809103d215da065c0b707020ce43f640b7816e1abc3f680a70fd602942fa87e881830cf43f640b7816e029c3f6804f0a3a0ffc0dd84ff0fd20ea43e440b78fda023c05340b58fda029c01684c50a3a128400f40b38b1e006201bc19b03ce074c0ea813f012200da053c14d0e2a1fb405a80b70fd2029c2fa804f0d5e147424a87df01821e5c05989f48183029c4188470816f1c542eb84250442003a05ac7150bae109400780110fd6013c28e84ff099a0e8c3e482030fd1029e03c80030f0d025e1c0802d11b20e9436387a3003220d203cc05b034e000c2ec8717158208140074077893e1e62034c0770ef1014615d84e680470c0c04b40018f86008c00080690f7a0ffc028804f0a3a003427f86b900f20e9c2d3867b084a080c35d40798f7a1c6c2f384250406201a028c7c300460042000c7c300d21ef40118001003214443ac82030e1a1f0c027851d092a01442e782f70f6d01a601187c307fe0044027851b0a4a147c4d284ed00d20954253880f074615b40dd85e70f720b0c18285bf148e002418c818702da037406040698f86008c008804f0a3a0cbc1ff87fd09fd008e01187bd0f86018c01187c307fe013c28f8069094e1ef41d486a7014e1f0c38680790f1d029e3e1804f0a3626940ba847308e2076c3da87bf0bd2017c3dd407b959a003a03cc2ef0c6d01a62fa87bc80471f0c011804f0a3a1254034870d0c6e03f40d287c3009e147424a863703de214c1f6800d06561f0c288822100a2004c13b816e80a301442e640698d4e00f61958afe80471f0c11080230f86003427e884b0cf6169c21286ba804713f43e182210ec2103c195836106f218dc20f84c70a3a0eb424a877d0e421c7c394802303561c940098706807702540a3403382560002017c17514f9009e207840b136a009c27b85c68017144410480190e7a06dc3fa84110e3a029c00587b30dee1cd41d283e6801701ec1ca84c0800300640df801110961cf408980010fea07ac381800b12ae084c1a289588033006401783f915fd00be39e8268803308044258019005e00cc3688359051e0c52019c019061a004c1cb8743109600bc019828f0a2208243fa82d700f2130c32f80ef025100ce521824f102100be425828b062a0fd41008667043d0066425833f040201fc1fc801903a604e419483f1022200bc0088069007500be10481a8803300643088033005e0fdc1c5884b05ea00f4141828d0402003407380b50d9608a43e140b582ea02d411082d6816b212c475403d87160064194803d0402087a01ec17f052100661fc832907ee0e2c425822305ea0064507815e8033060401581e9007a15fc00c407b8fa20e943fb406584060b5a007c63b00f61f543ee800f01b6019419586ab01aa1f64359851d04ee12541f688530e2101ee3ee800f0d5603543ec807b0f2618ec359851d092a07bc388407b8fba003c06d806980261442032c5ad001f037c3ee80d50fb218ec1b58abd03b611f44d483b106261e4c0f081dd0dae1acc29284ed0a46120c1d983bd010a052420885590fa616c43968049018e032c05a84bb089211ac07082250182095403284790422142c097800f0a2201ec3eb843301ee0ad405b40658fba18ec359851b09a6148c27c836b09b2034c0e582b500ca01a408381c5036903863ee87d301aa1f643db82d70c16014c10787c50faa0904124821f12f1037e18287d281b71f5c06cc6ab075603543ec85bd0c75035606c87db0fba036c23986ab0bea035206dc7930e221f7406a82ef0c7503661c087dd06ae0e8c06ac73d0fad034e20682d281a3081c28840578d4a10fc34f4015802a015a066c0150535001e00a80068197))) (q (q (ReplayFast.packedGroup 6 0x6c00180070eae15440048747003e089400a401f8006001400d8747009e146c269852309f2001c3ab840b00b60024008800106fe083c371801f012e0c7c1fc83f1043e017c1a6898103b6041c04182da803f000402d86e3012e0924009825c800b0024008801b000e00cc19584c50a3a148c29284c9090613b42888221004a236400f80310e721cfc00281f10d3500c656682bf012e0a9c086402580220094288832b000213f4251800705a20194072401f8036009400082210012001c262851b09a61a1c33f81970d01002600d80070066000c0ba836b001200943ab401b800e00cc0018053006a00c407e801f003605d41b580790f15007e0018573034a230c24c81c10a4e013a00dc075006600c407e803500a6016c0018011098a2c4c1f0835d0a3a148c2928069092a120c276885300360fb401c80b900b21a6c1828433003e061c55a8049019901662fc8061108900e6001805300b6026c52380b70e0100c6018803580a6000c358805300b607dc01c851d092a001c1bf835b0006004401980fd03de00d40098701061a245a01ac1f7000200d43d7890d041e1ea2029c059006603f4008805b00a6013c28e8495033e0fb4195827700c7025c03684fc80b3016c10180318d5610942d240078e7a000c0188059000e026202cc73d0006001c02c801103ee289428e84dd0e8208e412480970e020d1a02ac0970e020b9c3ce834280630044239873d0006001c2ba802d8586005a003c73d009e147424a8007005a00441e08607012e00c43a082390322149427684dd000601540d0871680ab000c0dd8205014100c601680110782181c04b80070e8208e40a2819b083a1cf44e48add10120504018809d02ea00cc00180b1040a02d4038402d800e066c027851d092a1cf4019800307fe00b427f8057091d00b6008800700aa00b40cd8145027603241e0841d02ea212c142896f12ae121c215896c805b00443a083c1000e107419681b10059015620e815f00220f5c02d8285073202bc0498a0e805b048c1af837b1375001e008873d005a001c008832d083a0ff4153804f0a3a132439e8003060a0afc422400780221cf4027832d083a0ff4153834107021494276831b0632012428d84d3134a000c2048ab113b205b40c383bf0fc2139400382ce805b0cb420e83fd054e013c28e84dd0006206404b874104721c04172401181a2000c3f88055002200b4262852509da1474250849511b2005c001869b148e0e1c3cc860d0e2d004601684c50a36269428f84090022066c0318097039216841c2842080c700b4001801306da1f2a02ac0550006176202ec0030f31015e00186b103de1c5a02ac5ed03760044027851d00060ffc3f887890f9500ce00186410442023c51285250066166c054859c806700cc30e405383f20022014c0a50021000e031804f0a3a0744014805b0006015c014805d00c6005c02a87cd03361a6c02883b300a5015e001802900ae017420480550aaa1e443e387cd098a0c8428e851b0a4a13c426984ed05860c1404281e103be0cec523872d002a01244eb80bd0e1e0acc15a80fb017d014e2aa809700a6005202bc02900b501560ba80628007000c031402f833a025a001c17511b200a41d48055000600a402d802f07460ea416f814900ce015c045871a80cf19740ce863480af013c28e817500cd00be014804f0a3e0ffc04b833d0b9600bc1ff804f0a3e172c28e81750052015c38480670c69015e01480558e1e05d4014832f05de1052017c3a30006013c0cd812b060614f44144029805e0ce40678175009e14740148067005e1912022c21f13761d02014c029005f033c027851d04c20814007802f15960a9c03580968053033c38d83a30679006e027851b134a05d414e89d911520ec402a4003803617d4001802900ae081434e40298bea19e41978029092a01cc4fa401b80c617d402780450d51000e03780d90036027c02d838103ee012c00985f50002000c027851b09a6269428e84dd02ea025c4de89d908fa05b435682b10286275c03e899a813f006c001804f0a3a0ffc29c84fe8037027c037832f00c617d40ba804f0336236410e801b012e0664367409f94920814031804f0a3e025c0cd85f507fe129c1d481990d8901be037800302ea17d440680a30006013c28e84c90026027a051c5a9084a19f2037c063009e1494276806f012e025405580d7148e005a037c063033601bc027409f959a025a04dc9fd009d026638b876b0f96167c358405580aa025a043c40503d9009e402800e803f05940b5812c802f1f9c00f805b010e1f843f380270012013c28e84950e2602641f58017033d026638980870fc2005c3f38027001205d43c2804e810f080c389801f0baa00cc3f3401f804e02643f38409010e1474250802700021c4c1b78509003e1ab204cc00d0fc1021e01387e70073013c00440298a3a013c031402780721f9c01487e1004e1c4c2048509098a1ab428e84a1003f026c3f2801f02561e5201cc7e700521f8438985d50006013c28e8495099200e40fb8585001d00e602d87e6805300a42ea87130fce07f4019c425001d00a604787e6804f05d40434017820218f2004c01100ee0cac004884b00660aa40df81eb014e0b444ab83c912bd002603b809f0002003419580bb06c20de4013841f0a46120c29284ed015a) (ReplayFast.packedGroup 5 0x4c09e8019007e076c21d84ff0a7e27dc00b4013827a004c04b801500320074001843b0746129c265807a803b012c00a800303ee00041288373000d00460dd80150096000c1d1843b0042007400880310a76005a00ec021003a00540258003064610ec00d8011002e064c01d8097007203fa010c04b08760054001801700420c8c1d18033003e006c0188413060a110c0ca8a9b13da0ee41db89af01f6078428682b505660a5c06240218096005400183a30646005c0cd8051012e13ec0108097002a010401484e109c6104c11d85010a8610c452f83928043021c4d284db13ee0084502404b840617ac005400380061fca020c0030081012600187f4807f000c1ef40398006105a01bc00305f900d600183948067000c2b4403180061e7a016c003105500ae00187748053000c39b4025800620ca00fc0030fa1006e001871c802b000c3fb401180061dc2006c0030d6d002600185de800f000c32340058576025a001c0d1000a00340dd800300120172001c4090006001c01987ef0ac21f2c38b864f0d660f8445280850a46146c21080f509a600b40ef81e10022005c2ff872d04ae0a5c06282b3064e08440fa4011860a005a006c011000e000c3f7800d002a0044004803300061acc0d5851d037a1c2a006c011001a0024003803300061bfc3af803f0f160dac1f040158022003400480070066000c24e86e6802300340148004801b001400880a50012013c28e84950066015c02e4009802200240528004801300240038033001a06fc00a8a750a0900560068009002206fc0038033002a0fe4089839d079a10b200ac1d3022e1412006c0110012053c01981bf07ae0472004c0051492000c004804f0a3a13740cd87010386076c0ea808903fe0152004c0110256002403b819b000e0dfc019800106ea006c1f88269001a12c404181cc801b002403b819b000e0014134837f006600540068011000a002403b804f0a3a13740cd8003073e076411c8089012a025c38082e880370014008800900ee066c003826900360ec41e283c3053a00dc0ed802b0d921a2200dc00900ee066c003800504d20044027851d09ba0dfc019800307360e7411c8a63002a17f40ea809702661c04044893105da216a00aca6101561484090400d800a002403b819b006600041ba800307620a740ed85fd0e0211f2004c00d000b016c00281f9006600041ba8011000a080c262851d09920cac018800e800b0024027852509da05d4001800706d200140a4801107021fbc2b087e100962a6404283050d360b0c1d78a47156a05b40634009800601e404680058006006c002800900f21bfa004c0050096)) (q (ReplayFast.packedGroup 4 0x140088003002a0e8c00d800f006a0632002c0130166000c0958015074610040088005003a145c00f8009002e13b426f82c70086006600c81a28027008401c8012804302cc001812b002a0e8c0108089080207b426d80268027004c012819b03a604c401080890166000c0958015003e0e8c1c84025804202240598003025600541d184010022006c0128035084e0c0c24c8ae901f1009600d80b3000604ac00a83230746100400e8025002d00860958015002602cc0018aaf03ae006c098802b003a0082015c0110166000c09580150746004c00d81d5032210042138499006a0682012c2b1004a08ec1ee40258056106c1f7402186460e8c20084a715da08ec01581850049004601d80b3000600b400a8323002200842008037002607541fd803304721802016c02f00230044016813d0026075a016c03b002202cc0018015006e004c016823b003d00b619184010c01004604480b3000600ec0208303008e00dc00885410059011e181801308e617dc189804904720ec42088abb145d010605980030752004c02080150626006c1d883e5010d010605980030752010426d80870035010611d8a2e8077004c0938047009a091c04880b08073004c093801c8003083c000403385f6025a014c249012d008604a809680330a54000401382ba) (ReplayFast.packedGroup 3 0x140018001109613f40254005800a002c00f4005803610140068017075a006400081fd0007002c00f8009000a00c4001801b010212644fa8101000d002e10280008013000c00d833700190006007800102ae005a000c00900020eb400640018002007a004c001001200fc03f800a8013000400f83a9007a000a000c0090002000c1d18015001e008c014866b02bd0026000800307560032000c7590002006c00b800f00220022000c001002a0e9c002800c800307e416b804500c6004c39e80490002005a009c30302a225fa008c0610d3200c2002c0b30256)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16558 : (runProg 6 (evenMask 217) (s16558,get4 s16558 0) p16558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h46 h48 h63 h64 h66 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s16558 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5659,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u98 (R u66 Z1754 66) 98),(R u62 (R u57 Z2970 57) 62),(R Z5045 u124 124)⟩,⟨⟨Z579,(R Z6807 u68 68),Z579,Z579⟩,(R u71 Z2012 71),Z3498,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨Z879,(R (R (R Z7527 u28 28) u44 44) u82 82),Z879,Z879⟩,(R u48 Z2402 48),Z3801,(R Z5322 u90 90)⟩,⟨⟨(R u71 Z1175 71),(R Z7828 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2719,(R (R Z4800 u32 32) u96 96),(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z5703 u124 124),(R Z269 u2 2),(R Z269 u2 2)⟩,(R (R Z1816 u67 67) u107 107),(R (R Z3093 u28 28) u64 64),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z653,(R (R Z6879 u44 44) u68 68),Z653,Z653⟩,(R u120 Z2072 120),Z3591,Z5229⟩,⟨⟨Z977,(R Z7588 u28 28),Z977,Z977⟩,(R u57 Z2509 57),Z3861,(R Z5353 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z2770 u118 118) u125 125),(R Z4921 u90 90),Z5522⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5745 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1895,Z3339,(R (R (R Z5121 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z722 7),(R (R Z7084 u74 74) u82 82),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z2159 u44 44) u46 46),Z3689,Z5254⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z7682 u44 44),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2613,Z3883,(R Z5378 u90 90)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R u120 Z2852 120),(R (R Z4953 u32 32) u96 96),(R (R Z5594 u32 32) u96 96)⟩⟩,⟨⟨⟨Z459,(R (R Z5812 u107 107) u124 124),Z459,Z459⟩,(R (R Z1950 u34 34) u46 46),Z3388,(R Z5152 u84 84)⟩,⟨⟨Z785,(R Z7255 u28 28),Z785,Z785⟩,Z2310,Z3738,Z5286⟩,⟨⟨Z1129,(R Z7753 u28 28),Z1129,Z1129⟩,Z2666,(R (R Z4445 u32 32) u96 96),(R (R Z5431 u32 32) u96 96)⟩,⟨(R u63 Z1569 63),(R u57 Z2936 57),Z4991,(R (R (R Z5619 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5670 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u98 (R u66 Z1758 66) 98),(R u63 (R u57 Z3019 57) 63),(R Z5058 u84 84)⟩,⟨⟨Z599,(R (R Z6829 u28 28) u68 68),Z599,Z599⟩,(R u71 Z2019 71),Z3524,(R Z5204 u90 90)⟩,⟨⟨Z924,(R (R Z7535 u44 44) u82 82),Z924,Z924⟩,(R u63 (R u48 Z2411 48) 63),Z3817,(R Z5329 u90 90)⟩,⟨⟨(R (R Z1206 u32 32) u56 56),(R Z7838 u44 44),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2725,(R (R Z4833 u32 32) u96 96),(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5713,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1825,(R u63 Z3228 63),(R (R (R Z5089 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z6898 u70 70) u74 74),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u57 Z2086 57),Z3642,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z986,(R (R Z7593 u28 28) u44 44),Z986,Z986⟩,(R u121 Z2535 121),Z3866,(R Z5358 u90 90)⟩,⟨Z1355,(R u62 Z2789 62),Z4926,(R Z5553 u107 107)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5759 u107 107) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1905,Z3353,(R Z5127 u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z7096 u74 74),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2200,Z3708,Z5262⟩,⟨⟨Z1076,(R Z7695 u28 28),Z1076,Z1076⟩,Z2632,(R Z4149 u84 84),(R (R Z5385 u90 90) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),Z2863,Z4962,(R (R Z5600 u32 32) u96 96)⟩⟩,⟨⟨⟨Z514,(R Z5833 u124 124),Z514,Z514⟩,(R u7 Z1981 7),Z3424,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z7449 u28 28) u44 44),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R (R Z2319 u46 46) u61 61),Z3759,Z5299⟩,⟨⟨(R u7 Z1145 7),(R (R Z7764 u28 28) u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2674,(R (R (R Z4461 u32 32) u96 96) u124 124),(R (R Z5435 u32 32) u96 96)⟩,⟨Z1591,(R u57 Z2945 57),Z5006,(R (R Z5626 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z5681,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1779,(R u63 (R u57 Z3029 57) 63),(R Z5065 u84 84)⟩,⟨⟨Z628,(R (R (R Z6844 u28 28) u44 44) u68 68),Z628,Z628⟩,Z2024,Z3550,Z5214⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z7561 u44 44) u82 82),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3833,(R (R (R Z5342 u32 32) u90 90) u96 96)⟩,⟨⟨Z1235,Z7846,Z1235,Z1235⟩,(R Z2741 u61 61),Z4863,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5721 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u98 Z1845 98),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5097 u84 84)⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R Z6978 u44 44) u70 70),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,(R u57 Z2095 57),Z3656,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z1023,Z7615,Z1023,Z1023⟩,Z2564,Z3875,(R Z5367 u90 90)⟩,⟨Z1369,Z2825,(R Z4935 u124 124),(R Z5579 u124 124)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5777 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1922 u69 69) u97 97),Z3373,(R Z5133 u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z7141 u44 44) u74 74),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2213 u44 44),Z3715,Z5269⟩,⟨⟨Z1083,(R Z7734 u28 28),Z1083,Z1083⟩,Z2646,(R Z4289 u90 90),(R Z5392 u90 90)⟩,⟨Z1490,(R u128 (R u120 Z2912 120) 128),(R (R Z4980 u32 32) u96 96),(R (R (R Z5606 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z544 u67 67) u107 107),(R (R Z6735 u68 68) u74 74),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,(R u7 Z1990 7),Z3443,(R Z5183 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z7499 u82 82),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2336,Z3776,(R Z5308 u124 124)⟩,⟨⟨(R u71 Z1161 71),(R Z7778 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2681,(R Z4643 u124 124),(R (R (R Z5441 u32 32) u96 96) u124 124)⟩,⟨(R (R Z1604 u96 96) u127 127),(R u121 Z2955 121),Z5015,(R (R Z5639 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5694,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1797,(R u57 Z3033 57),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z6865 u44 44) u68 68),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u48 Z2048 48),Z3570,Z5223⟩,⟨⟨Z971,(R Z7566 u82 82),Z971,Z971⟩,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z3854,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩,⟨(R u57 Z1248 57),Z2764,(R Z4910 u84 84),(R (R Z5515 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,(R Z5730 u124 124),Z334,Z334⟩,Z1871,Z3321,(R (R (R Z5116 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R Z7032 u44 44) u70 70),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u57 Z2102 57),Z3668,Z5247⟩,⟨⟨Z1051,Z7631,Z1051,Z1051⟩,Z2582,Z3879,(R (R Z5373 u90 90) u107 107)⟩,⟨Z1391,(R u63 Z2840 63),(R Z4946 u90 90),(R (R (R Z5589 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨Z450,(R (R Z5794 u107 107) u124 124),Z450,Z450⟩,Z1928,Z3382,(R Z5142 u84 84)⟩,⟨⟨(R u48 Z762 48),(R Z7170 u74 74),(R u48 Z762 48),(R u48 Z762 48)⟩,(R (R (R Z2291 u107 107) u112 112) u124 124),Z3722,(R Z5275 u124 124)⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z7740 u28 28),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2662,(R (R Z4429 u32 32) u96 96),(R (R Z5406 u90 90) u124 124)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u120 Z2923 120),(R (R Z4985 u32 32) u96 96),(R (R Z5612 u32 32) u96 96)⟩⟩,⟨⟨⟨Z548,(R (R (R Z6796 u28 28) u68 68) u82 82),Z548,Z548⟩,(R u7 Z1996 7),Z3471,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩,⟨⟨Z869,(R (R Z7512 u28 28) u82 82),Z869,Z869⟩,(R (R Z2345 u110 110) u125 125),Z3789,(R Z5317 u90 90)⟩,⟨⟨(R u71 Z1169 71),(R Z7819 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u120 Z2693 120),(R (R Z4766 u84 84) u124 124),Z5467⟩,⟨(R u98 Z1750 98),(R u121 Z2962 121),(R Z5023 u107 107),Z5653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z5664,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u98 Z1755 98),(R u62 (R u57 Z2971 57) 62),Z5047⟩,⟨⟨Z582,(R (R Z6808 u28 28) u68 68),Z582,Z582⟩,(R u71 Z2013 71),Z3512,(R Z5200 u90 90)⟩,⟨⟨Z882,(R (R Z7528 u28 28) u82 82),Z882,Z882⟩,(R u63 (R u48 Z2404 48) 63),Z3803,(R Z5323 u90 90)⟩,⟨⟨Z1182,Z7830,Z1182,Z1182⟩,Z2720,(R (R Z4827 u32 32) u96 96),(R Z5477 u107 107)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5709,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z654,(R (R Z6880 u44 44) u68 68),Z654,Z654⟩,(R u120 Z2075 120),Z3613,Z5230⟩,⟨⟨Z980,(R Z7590 u28 28),Z980,Z980⟩,(R u57 Z2512 57),Z3862,(R (R Z5354 u90 90) u107 107)⟩,⟨(R Z1312 u28 28),(R u62 Z2777 62),Z4922,Z5534⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5748 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1897,Z3341,(R (R (R Z5122 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z7085 u28 28) u74 74) u82 82),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z2162 u34 34) u44 44) u46 46),Z3691,Z5258⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z7684 u44 44),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2619,Z3885,(R (R Z5380 u90 90) u124 124)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R u120 Z2854 120),(R Z4957 u107 107),(R (R (R Z5596 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z462 u2 2),Z5824,(R Z462 u2 2),(R Z462 u2 2)⟩,(R u98 Z1951 98),Z3390,(R Z5153 u84 84)⟩,⟨⟨Z795,(R Z7261 u44 44),Z795,Z795⟩,Z2313,Z3739,Z5288⟩,⟨⟨(R u7 Z1132 7),(R (R Z7759 u28 28) u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2668,(R (R Z4447 u32 32) u96 96),(R (R Z5432 u32 32) u96 96)⟩,⟨(R u63 Z1571 63),(R u57 Z2939 57),Z4994,(R (R (R Z5620 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5672 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1765,(R u57 Z3020 57),(R (R (R Z5060 u32 32) u84 84) u96 96)⟩,⟨⟨Z609,(R Z6837 u68 68),Z609,Z609⟩,(R u71 Z2021 71),Z3534,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨Z926,(R (R Z7548 u44 44) u82 82),Z926,Z926⟩,(R u63 Z2413 63),Z3823,(R Z5334 u90 90)⟩,⟨⟨(R u120 Z1212 120),Z7840,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2732,(R (R Z4834 u32 32) u96 96),Z5494⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5715 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1828,(R u63 Z3231 63),(R Z5090 u84 84)⟩,⟨⟨(R (R (R Z700 u70 70) u74 74) u110 110),(R (R Z6946 u70 70) u82 82),(R (R (R Z700 u70 70) u74 74) u110 110),(R (R (R Z700 u70 70) u74 74) u110 110)⟩,(R u57 Z2089 57),Z3645,(R (R Z5237 u32 32) u96 96)⟩,⟨⟨Z989,(R Z7594 u28 28),Z989,Z989⟩,(R u121 Z2538 121),Z3868,(R (R Z5361 u90 90) u124 124)⟩,⟨(R Z1363 u28 28),(R u62 Z2790 62),Z4927,(R (R Z5557 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5764,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1911,Z3357,(R Z5128 u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z7097 u28 28) u74 74),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2207,Z3710,Z5264⟩,⟨⟨Z1077,(R Z7727 u44 44),Z1077,Z1077⟩,Z2635,(R (R Z4203 u32 32) u96 96),(R (R Z5386 u90 90) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z2877 u127 127),(R (R Z4966 u32 32) u96 96),(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨Z515,(R Z5855 u124 124),Z515,Z515⟩,(R u7 Z1984 7),Z3425,(R Z5168 u84 84)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z7484 u44 44),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R (R Z2320 u46 46) u61 61),Z3760,(R Z5301 u124 124)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7765 u28 28) u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2675,(R (R (R Z4463 u32 32) u96 96) u124 124),(R (R Z5437 u32 32) u96 96)⟩,⟨(R (R Z1601 u96 96) u127 127),(R u57 Z2946 57),Z5007,(R (R Z5628 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5683,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1787,(R u63 (R u57 Z3030 57) 63),(R Z5067 u84 84)⟩,⟨⟨Z629,(R (R Z6845 u28 28) u68 68),Z629,Z629⟩,Z2030,Z3563,Z5216⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z7562 u44 44) u82 82),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R (R Z2451 u112 112) u127 127),Z3835,(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107)⟩,⟨⟨(R u57 Z1239 57),(R Z7849 u44 44),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2744 u61 61),(R Z4892 u124 124),(R (R Z5511 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5723 u107 107) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u98 Z1846 98),Z3317,(R (R (R Z5102 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R Z6988 u44 44) u70 70),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,(R u57 Z2097 57),Z3658,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z1032,(R Z7623 u44 44),Z1032,Z1032⟩,Z2567,Z3876,(R Z5368 u90 90)⟩,⟨Z1378,(R u63 Z2836 63),(R (R (R Z4939 u32 32) u90 90) u96 96),(R Z5582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5781 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1923 u69 69) u97 97),Z3375,(R Z5134 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z7143 u74 74),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2214 u44 44),Z3716,Z5271⟩,⟨⟨Z1088,(R (R Z7737 u28 28) u44 44),Z1088,Z1088⟩,Z2647,(R (R Z4371 u32 32) u96 96),(R Z5393 u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u128 (R u120 Z2913 120) 128),(R (R Z4981 u32 32) u96 96),(R (R (R Z5608 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R (R Z6737 u68 68) u74 74),(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,(R u7 Z1992 7),Z3446,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z865,(R Z7500 u82 82),Z865,Z865⟩,Z2339,Z3778,(R (R (R Z5314 u32 32) u90 90) u96 96)⟩,⟨⟨(R u71 Z1163 71),(R Z7783 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2682,Z4745,Z5449⟩,⟨(R u1 Z1672 1),(R u121 Z2956 121),Z5016,(R (R (R Z5641 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z5696 u124 124),Z263,Z263⟩,(R (R (R Z1813 u67 67) u97 97) u107 107),(R u57 Z3034 57),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z6866 u68 68),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z2053 u56 56),Z3572,Z5224⟩,⟨⟨Z973,(R Z7568 u28 28),Z973,Z973⟩,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z3858,(R (R (R Z5348 u32 32) u90 90) u96 96)⟩,⟨(R u121 Z1274 121),(R (R Z2766 u118 118) u125 125),(R Z4911 u84 84),(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5739,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1879,Z3326,(R (R (R Z5117 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z7033 u44 44) u70 70),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2115 121),Z3670,Z5248⟩,⟨⟨Z1053,Z7632,Z1053,Z1053⟩,(R Z2584 u34 34),Z3880,(R Z5374 u90 90)⟩,⟨Z1392,(R u63 Z2842 63),(R Z4947 u90 90),(R (R Z5590 u32 32) u96 96)⟩⟩,⟨⟨⟨Z452,(R Z5802 u107 107),Z452,Z452⟩,(R (R Z1945 u34 34) u46 46),Z3384,(R Z5143 u84 84)⟩,⟨⟨(R u48 Z771 48),(R Z7172 u74 74),(R u48 Z771 48),(R u48 Z771 48)⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3733,(R Z5279 u107 107)⟩,⟨⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R Z7749 u28 28),(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,Z2663,(R (R Z4431 u32 32) u96 96),(R (R Z5413 u90 90) u124 124)⟩,⟨Z1553,(R u128 (R u120 Z2924 120) 128),(R (R Z4986 u32 32) u96 96),(R (R Z5613 u32 32) u96 96)⟩⟩,⟨⟨⟨Z551,(R (R (R Z6802 u44 44) u68 68) u82 82),Z551,Z551⟩,(R u7 Z1997 7),Z3488,(R Z5196 u90 90)⟩,⟨⟨Z873,(R (R Z7518 u44 44) u82 82),Z873,Z873⟩,(R (R Z2346 u110 110) u125 125),Z3793,(R (R Z5318 u90 90) u107 107)⟩,⟨⟨(R u71 Z1171 71),(R Z7823 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u120 Z2698 120),(R (R (R Z4786 u32 32) u90 90) u96 96),Z5468⟩,⟨(R u98 (R u66 Z1751 66) 98),(R u121 Z2963 121),(R Z5024 u107 107),(R Z5654 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5667,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u98 (R u66 Z1756 66) 98),(R u62 (R u57 Z2972 57) 62),(R Z5049 u124 124)⟩,⟨⟨Z591,(R Z6816 u68 68),Z591,Z591⟩,(R u71 Z2016 71),Z3521,(R Z5202 u90 90)⟩,⟨⟨(R Z887 u2 2),(R (R Z7529 u28 28) u82 82),(R Z887 u2 2),(R Z887 u2 2)⟩,(R u63 (R u48 Z2407 48) 63),Z3805,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨⟨(R Z1203 u32 32),Z7831,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2722,(R (R (R Z4829 u32 32) u96 96) u107 107),(R (R Z5479 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5711,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1818,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z657,(R Z6881 u68 68),Z657,Z657⟩,(R Z2078 u112 112),Z3620,(R Z5233 u124 124)⟩,⟨⟨Z982,(R Z7591 u28 28),Z982,Z982⟩,(R u57 Z2518 57),Z3863,(R Z5355 u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),(R u62 Z2780 62),(R (R Z4924 u32 32) u96 96),Z5536⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5755 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1899,Z3351,(R (R (R Z5123 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z733 71),(R (R Z7092 u74 74) u82 82),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u98 Z2164 98),Z3696,(R Z5259 u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),Z7685,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2620,(R (R Z4071 u32 32) u96 96),(R (R Z5382 u90 90) u107 107)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R u120 Z2855 120),Z4960,(R (R Z5598 u32 32) u96 96)⟩⟩,⟨⟨⟨Z493,(R Z5826 u124 124),Z493,Z493⟩,(R (R (R Z1974 u70 70) u110 110) u118 118),Z3413,(R (R Z5157 u84 84) u107 107)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z7322 u28 28),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,(R (R Z2316 u46 46) u61 61),Z3756,(R Z5290 u124 124)⟩,⟨⟨(R u7 Z1139 7),(R Z7761 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2669,(R (R Z4453 u32 32) u96 96),(R (R Z5433 u32 32) u96 96)⟩,⟨(R u63 Z1572 63),(R u57 Z2940 57),Z4997,(R (R (R Z5621 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R Z5676 u107 107),(R Z162 u2 2),(R Z162 u2 2)⟩,Z1767,(R u57 Z3021 57),(R Z5061 u84 84)⟩,⟨⟨Z620,(R (R Z6841 u28 28) u68 68),Z620,Z620⟩,(R u71 Z2022 71),Z3545,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨Z940,(R Z7550 u82 82),Z940,Z940⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3824,(R (R (R Z5340 u32 32) u90 90) u96 96)⟩,⟨⟨(R u120 Z1224 120),(R Z7844 u44 44),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2735,(R Z4857 u124 124),(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5717 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1837,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5092 u84 84)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z6955 u44 44) u70 70) u82 82),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R u57 Z2091 57),Z3647,(R (R (R Z5238 u32 32) u96 96) u107 107)⟩,⟨⟨(R Z992 u28 28),(R Z7595 u28 28),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u121 Z2544 121),Z3873,(R Z5363 u90 90)⟩,⟨(R Z1364 u28 28),(R u62 Z2792 62),Z4931,Z5560⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5766 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1919 u69 69) u97 97),Z3359,(R Z5130 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z7106 u74 74),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2210 u44 44),Z3712,(R Z5266 u124 124)⟩,⟨⟨Z1079,(R Z7728 u44 44),Z1079,Z1079⟩,Z2637,Z4213,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u128 (R u120 Z2909 120) 128),Z4967,(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u73 73),(R Z5858 u124 124),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R u7 Z1986 7),Z3427,(R Z5178 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z7490 u82 82),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2321 u61 61),Z3762,Z5303⟩,⟨⟨(R u7 Z1149 7),(R Z7766 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2676,Z4497,(R (R Z5438 u32 32) u96 96)⟩,⟨(R (R Z1602 u96 96) u127 127),(R u57 Z2947 57),Z5008,(R (R (R Z5630 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5685 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1788,(R u63 (R u57 Z3031 57) 63),(R Z5068 u84 84)⟩,⟨⟨Z635,(R (R Z6846 u28 28) u68 68),Z635,Z635⟩,(R u48 Z2041 48),Z3564,Z5218⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z7563 u44 44) u82 82),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3837,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩,⟨⟨(R u57 Z1242 57),(R Z7851 u44 44),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2745 u61 61),(R (R (R Z4908 u32 32) u84 84) u96 96),(R (R (R Z5512 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5726,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u98 Z1855 98),Z3318,(R Z5104 u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z6997 u28 28) u44 44) u70 70),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2099 57),Z3661,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z1044,(R Z7628 u44 44),Z1044,Z1044⟩,Z2573,Z3877,(R Z5369 u90 90)⟩,⟨Z1388,Z2838,(R Z4941 u90 90),(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5784 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1924,Z3378,(R (R Z5136 u84 84) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z7157 u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2283,Z3718,Z5272⟩,⟨⟨Z1089,(R Z7738 u28 28),Z1089,Z1089⟩,Z2660,(R (R Z4425 u32 32) u96 96),(R (R Z5395 u90 90) u124 124)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u128 (R u120 Z2921 120) 128),(R (R (R Z4982 u32 32) u96 96) u107 107),(R (R Z5609 u32 32) u96 96)⟩⟩,⟨⟨⟨Z546,(R (R Z6793 u68 68) u82 82),Z546,Z546⟩,(R u7 Z1993 7),Z3458,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z866,(R (R Z7502 u28 28) u82 82),Z866,Z866⟩,(R (R Z2342 u110 110) u125 125),Z3780,(R Z5315 u90 90)⟩,⟨⟨(R u71 Z1165 71),(R Z7787 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2686,Z4746,(R Z5462 u124 124)⟩,⟨(R Z1680 u34 34),(R u121 Z2957 121),Z5017,(R (R (R Z5645 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z267,Z5698,Z267,Z267⟩,(R (R Z1814 u67 67) u97 97),(R u121 Z3059 121),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z6874 u44 44) u68 68),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u120 Z2059 120),Z3579,Z5225⟩,⟨⟨Z974,(R Z7578 u28 28),Z974,Z974⟩,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z3859,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R Z2767 u118 118) u125 125),(R (R Z4912 u84 84) u107 107),(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5741 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1893,Z3327,(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z7079 u74 74),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2136,Z3675,Z5250⟩,⟨⟨Z1058,(R Z7639 u44 44),Z1058,Z1058⟩,(R Z2585 u34 34),Z3881,(R Z5376 u90 90)⟩,⟨Z1393,(R u63 Z2843 63),(R Z4948 u90 90),(R (R Z5592 u32 32) u96 96)⟩⟩,⟨⟨⟨Z453,(R Z5803 u107 107),Z453,Z453⟩,(R Z1948 u46 46),Z3385,(R Z5144 u84 84)⟩,⟨⟨(R u48 Z773 48),(R Z7217 u28 28),(R u48 Z773 48),(R u48 Z773 48)⟩,(R (R Z2294 u112 112) u124 124),Z3735,(R Z5281 u107 107)⟩,⟨⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R Z7750 u28 28) u44 44),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,Z2664,(R (R (R Z4435 u32 32) u96 96) u107 107),(R (R Z5418 u32 32) u96 96)⟩,⟨(R u63 Z1566 63),(R u120 (R Z2927 u118 118) 120),(R (R Z4987 u32 32) u96 96),(R (R (R Z5615 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z557,(R (R Z6804 u68 68) u82 82),Z557,Z557⟩,(R u71 Z2007 71),Z3489,(R Z5197 u90 90)⟩,⟨⟨Z875,(R Z7520 u82 82),Z875,Z875⟩,(R Z2347 u125 125),Z3794,(R Z5319 u90 90)⟩,⟨⟨(R u71 Z1172 71),Z7824,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u120 Z2704 120),(R Z4793 u90 90),Z5469⟩,⟨(R u98 Z1752 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5025 u107 107),Z5657⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5668,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u98 (R u66 Z1757 66) 98),Z3018,(R Z5052 u124 124)⟩,⟨⟨(R (R Z593 u68 68) u74 74),(R Z6817 u68 68),(R (R Z593 u68 68) u74 74),(R (R Z593 u68 68) u74 74)⟩,(R u71 Z2018 71),Z3522,(R Z5203 u90 90)⟩,⟨⟨Z917,(R (R Z7530 u28 28) u82 82),Z917,Z917⟩,(R u63 (R u48 Z2409 48) 63),Z3806,(R Z5328 u90 90)⟩,⟨⟨(R Z1205 u56 56),Z7834,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2723,(R (R Z4832 u32 32) u96 96),Z5482⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5712,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1824,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨Z663,(R Z6883 u68 68),Z663,Z663⟩,Z2083,Z3627,(R (R Z5235 u32 32) u96 96)⟩,⟨⟨Z983,(R Z7592 u28 28),Z983,Z983⟩,(R u57 Z2521 57),Z3864,(R Z5357 u90 90)⟩,⟨Z1341,(R u62 Z2781 62),Z4925,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5757 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1900,Z3352,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z7094 u74 74) u82 82),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3707,Z5260⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z7694 u28 28),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2623,(R (R (R Z4139 u32 32) u84 84) u96 96),(R (R Z5384 u90 90) u107 107)⟩,⟨Z1447,(R u120 Z2857 120),Z4961,(R (R (R Z5599 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨Z503,(R Z5830 u124 124),Z503,Z503⟩,Z1977,Z3422,(R (R Z5160 u84 84) u107 107)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z7413 u28 28),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R (R Z2318 u46 46) u61 61),Z3758,Z5298⟩,⟨⟨(R u7 Z1143 7),(R (R Z7763 u28 28) u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2670,(R (R Z4455 u32 32) u96 96),(R (R (R Z5434 u32 32) u96 96) u107 107)⟩,⟨Z1590,(R u57 Z2941 57),Z4998,(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R (R Z5678 u107 107) u124 124),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1773,(R u57 Z3022 57),(R Z5062 u84 84)⟩,⟨⟨Z621,(R (R Z6843 u28 28) u68 68),Z621,Z621⟩,(R u71 Z2023 71),Z3547,Z5212⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z7557 u44 44) u82 82),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,(R (R Z2449 u107 107) u112 112),Z3830,(R (R (R Z5341 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R Z7845 u44 44),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2740 u61 61),Z4862,(R (R Z5509 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5719 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1839 u34 34) u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5096 u84 84)⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R (R Z6961 u28 28) u70 70),(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,(R u57 Z2093 57),Z3651,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R Z995 u28 28),(R Z7596 u28 28),(R Z995 u28 28),(R Z995 u28 28)⟩,Z2560,Z3874,(R Z5365 u90 90)⟩,⟨(R Z1365 u28 28),(R Z2795 u56 56),Z4933,Z5572⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5775,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1920 u69 69) u97 97),Z3372,(R Z5132 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z7133 u28 28) u44 44) u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2212 u44 44),Z3713,(R Z5268 u107 107)⟩,⟨⟨Z1082,(R Z7729 u44 44),Z1082,Z1082⟩,Z2642,(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z5391 u90 90)⟩,⟨Z1487,(R u120 Z2910 120),(R (R Z4979 u32 32) u96 96),(R (R Z5604 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z6734 u68 68) u74 74) u82 82),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,(R u7 Z1987 7),Z3441,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R u1 Z817 1),(R (R Z7491 u28 28) u82 82),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2332,Z3763,(R Z5305 u124 124)⟩,⟨⟨(R u71 Z1158 71),(R Z7768 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2680,(R Z4641 u124 124),(R (R Z5439 u32 32) u96 96)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R u57 Z2948 57) u61 61),(R Z5010 u124 124),(R (R Z5638 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5693,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1791,(R u57 Z3032 57),(R Z5069 u84 84)⟩,⟨⟨Z641,(R (R Z6852 u44 44) u68 68),Z641,Z641⟩,(R u48 Z2045 48),Z3566,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z7564 u82 82),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u48 Z2463 48),Z3840,(R (R (R Z5346 u32 32) u90 90) u96 96)⟩,⟨⟨(R u57 Z1245 57),Z7852,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2761,(R Z4909 u84 84),(R (R Z5513 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5728,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u98 Z1858 98),Z3319,(R (R (R Z5115 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z710 7),(R (R Z7031 u44 44) u70 70),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z2100 57),Z3663,(R (R (R Z5245 u32 32) u96 96) u124 124)⟩,⟨⟨Z1046,Z7630,Z1046,Z1046⟩,(R Z2581 u34 34),Z3878,(R (R Z5371 u90 90) u124 124)⟩,⟨Z1389,(R u63 Z2839 63),(R Z4942 u90 90),(R (R Z5588 u32 32) u96 96)⟩⟩,⟨⟨⟨Z446,(R Z5790 u107 107),Z446,Z446⟩,Z1927,Z3380,(R Z5138 u84 84)⟩,⟨⟨Z758,(R Z7166 u74 74),Z758,Z758⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3719,Z5273⟩,⟨⟨(R Z1102 u30 30),(R Z7739 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2661,(R (R Z4427 u32 32) u96 96),(R Z5403 u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u128 (R u120 Z2922 120) 128),(R (R Z4983 u32 32) u96 96),(R (R Z5611 u32 32) u96 96)⟩⟩,⟨⟨⟨Z547,(R (R Z6795 u68 68) u82 82),Z547,Z547⟩,(R u7 Z1995 7),Z3469,(R Z5193 u90 90)⟩,⟨⟨Z868,(R (R Z7508 u44 44) u82 82),Z868,Z868⟩,(R (R Z2344 u110 110) u125 125),Z3784,(R Z5316 u90 90)⟩,⟨⟨(R u71 Z1167 71),(R Z7792 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2689 u56 56),(R (R (R Z4755 u32 32) u84 84) u96 96),(R Z5464 u107 107)⟩,⟨(R u98 Z1749 98),(R u121 Z2961 121),(R Z5019 u124 124),(R (R (R Z5648 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R Z5700 u124 124),(R Z268 u2 2),(R Z268 u2 2)⟩,(R (R (R Z1815 u67 67) u97 97) u107 107),(R (R Z3092 u44 44) u64 64),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z652,(R Z6875 u68 68),Z652,Z652⟩,(R u120 Z2068 120),Z3589,(R Z5226 u107 107)⟩,⟨⟨Z976,Z7586,Z976,Z976⟩,Z2507,Z3860,(R Z5352 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z2769 u118 118) u125 125),(R Z4916 u84 84),(R (R (R Z5519 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5743,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1894,Z3337,(R (R (R Z5119 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z720 7),(R (R Z7082 u74 74) u82 82),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z2157 u34 34) u44 44) u46 46),Z3677,Z5253⟩,⟨⟨Z1064,(R Z7649 u28 28),Z1064,Z1064⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3882,(R Z5377 u90 90)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z2848 u56 56),(R (R Z4950 u90 90) u124 124),(R (R Z5593 u32 32) u96 96)⟩⟩,⟨⟨⟨Z456,(R (R Z5805 u107 107) u124 124),Z456,Z456⟩,(R (R Z1949 u34 34) u46 46),Z3386,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R Z779 u32 32),(R (R Z7253 u28 28) u44 44),(R Z779 u32 32),(R Z779 u32 32)⟩,Z2295,Z3737,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R Z7752 u28 28),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,Z2665,(R (R Z4439 u32 32) u96 96),Z5425⟩,⟨(R u63 Z1568 63),(R u57 Z2935 57),(R (R (R Z4989 u32 32) u96 96) u124 124),(R (R (R Z5617 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨Z578,(R (R Z6805 u68 68) u82 82),Z578,Z578⟩,(R u71 Z2010 71),Z3495,(R Z5198 u90 90)⟩,⟨⟨Z877,(R (R Z7525 u28 28) u82 82),Z877,Z877⟩,Z2401,Z3795,(R Z5321 u90 90)⟩,⟨⟨(R u71 Z1174 71),(R Z7827 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2716 u84 84) u124 124),(R Z4794 u90 90),(R Z5471 u124 124)⟩,⟨(R u98 (R u66 Z1753 66) 98),(R u62 (R u57 Z2966 57) 62),Z5043,Z5658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16558 ok16558)
