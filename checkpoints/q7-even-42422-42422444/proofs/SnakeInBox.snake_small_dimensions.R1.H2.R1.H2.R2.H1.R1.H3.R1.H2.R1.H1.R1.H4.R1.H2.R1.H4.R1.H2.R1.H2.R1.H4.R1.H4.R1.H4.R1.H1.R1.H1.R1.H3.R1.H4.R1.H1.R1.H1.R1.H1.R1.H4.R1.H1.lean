import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s21552 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128655075131446) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 104463671476246) (lf 11611185315) (lf 11611185315)) (lf 14027415749) (lf 16712130775)) (node (node (lf 1695903) (lf 1867876) (lf 1695903) (lf 1695903)) (lf 846773498580123788) (lf 14967054551) (lf 3277083)) (node (node (lf 87421443301523) (lf 1130507970007253012) (lf 87421443301523) (lf 87421443301523)) (lf 12685058197) (lf 1843297) (lf 3457383)) (node (node (lf 846764701413179532) (lf 1130522265135022122) (lf 846764701413179532) (lf 846764701413179532)) (lf 5033730115) (lf 1126030764498763978) (lf 105563585773596))) (node (node (node (lf 1409359877) (lf 123158187999296) (lf 1409359877) (lf 1409359877)) (node (lf 1324087980348203042) (lf 104464611000356) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14027448523) (lf 17249018097)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 12819243183) (lf 53332287234073) (lf 3195179)) (node (node (lf 18143619751945) (lf 16845553686) (lf 18143619751945) (lf 18143619751945)) (lf 1581237) (lf 141302345375905) (lf 3424633)) (node (node (lf 12819095707) (lf 1130525565012131902) (lf 12819095707) (lf 12819095707)) (lf 15369543875) (lf 132507192090799) (lf 8043600165833586163756))) (node (node (node (lf 13221798021) (lf 8634112159970596012096) (lf 13221798021) (lf 13221798021)) (node (lf 1450121) (lf 7969930293024530235454) (lf 1450121) (lf 1450121)) (lf 12396716465226540187664) (lf 3318163)) (node (node (lf 10134659219) (lf 1130491476527284232) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795126800) (lf 6376087627) (lf 3522871)) (node (node (lf 7969714099905612644488) (lf 1130494776672829472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058221) (lf 15504007331) (lf 100065759117336)) (node (node (lf 88521357631641) (lf 16846143582) (lf 88521357631641) (lf 88521357631641)) (lf 126458200178888) (lf 140753663541424) (lf 8634103141776224976940))) (node (node (node (lf 1206980094371930116) (lf 126458199326806) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 128654538793122) (lf 8855446076609906933904) (lf 3293453)) (node (node (lf 99516339626131) (lf 1130494775330652172) (lf 99516339626131) (lf 99516339626131)) (lf 434227) (lf 53332690034775) (lf 3162443)) (node (node (lf 1946378261) (lf 1130525563267301412) (lf 1946378261) (lf 1946378261)) (lf 864796144030826654) (lf 13208400242012121219110) (lf 8412679151501408124952)) (node (node (lf 2886000675) (lf 7010483400919983849484) (lf 2886000675) (lf 2886000675)) (lf 972891882211803272) (lf 2056403) (lf 131953475846196)))) (node (node (node (node (lf 548883) (lf 8486466144289054965814) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 7010483408616565243930) (lf 12148121765) (lf 12148121765)) (lf 13960298692) (lf 2039929)) (node (node (lf 1140957193) (lf 1917034) (lf 1140957193) (lf 1140957193)) (lf 3288719403) (lf 14430134423) (lf 3244321)) (node (node (lf 118209782210711) (lf 1130534358286712852) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 6510288977) (lf 3457387)) (node (node (lf 4228128799) (lf 1130507971886301232) (lf 4228128799) (lf 4228128799)) (lf 14161584323) (lf 1957999) (lf 117658213859356))) (node (node (node (lf 2483134469) (lf 131954281152576) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 118758396592166) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1695947) (lf 17248952513)) (node (node (lf 14026940553) (lf 131956697071716) (lf 14026940553) (lf 14026940553)) (lf 16040452267) (lf 136904298930391) (lf 3178801)) (node (node (lf 10268893333) (lf 1130494776270176282) (lf 10268893333) (lf 10268893333)) (lf 2040001) (lf 1153045214162190496) (lf 3187075)) (node (node (lf 14966841503) (lf 1130534361507938372) (lf 14966841503) (lf 14966841503)) (lf 15369543813) (lf 1080995317913796814) (lf 8486367059599694495788))) (node (node (node (lf 40133852274697) (lf 131954281152576) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827026571307) (lf 8781623061066245931070) (lf 58827026571307) (lf 58827026571307)) (lf 14027448521) (lf 3547567)) (node (node (lf 10403111059) (lf 1130500272620437512) (lf 10403111059) (lf 10403111059)) (lf 16174686383) (lf 122610245066955) (lf 3473723)) (node (node (lf 87421711769747) (lf 1130514567882424352) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 1876069) (lf 9150449835259330035736)) (node (node (lf 123705863938201) (lf 81372987424776) (lf 123705863938201) (lf 123705863938201)) (lf 44535120437257) (lf 974947) (lf 131952938975276))) (node (node (node (lf 10537279629) (lf 1753174) (lf 10537279629) (lf 10537279629)) (lf 24741897609229) (lf 12470404365078690807826) (lf 3260687)) (node (node (lf 6641530511650192507012) (lf 1130514566540247052) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170915) (lf 12913148743045081579550) (lf 3178833)) (node (node (lf 88521223397517) (lf 1130500274633703462) (lf 88521223397517) (lf 88521223397517)) (lf 175926223028272) (lf 15504007335) (lf 123155503644696)) (node (node (lf 12013854883) (lf 118756651761676) (lf 12013854883) (lf 12013854883)) (lf 1486237360290619458) (lf 1728691) (lf 136351522422836)))) (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 91270202834976) (lf 15369412773) (lf 15369412773)) (lf 13960249484) (lf 25233924184)) (node (node (lf 2214731785) (lf 123159932829786) (lf 2214731785) (lf 2214731785)) (lf 3154468903) (lf 1777753) (lf 3227941)) (node (node (lf 963870386419859607) (lf 1130494776001740822) (lf 963870386419859607) (lf 963870386419859607)) (lf 11437512784544503578646) (lf 12986944728738332016672) (lf 3457393)) (node (node (lf 4228112407) (lf 1130522265537675312) (lf 4228112407) (lf 4228112407)) (lf 1859779) (lf 62129856897103) (lf 8043744272225569259548))) (node (node (node (lf 9463472261) (lf 8412679173491640680512) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 118758665027626) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1958095) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715651750) (lf 123709622395033) (lf 3309873)) (node (node (lf 14563877015) (lf 1130511268944838682) (lf 14563877015) (lf 14563877015)) (lf 4228210715) (lf 6778806339) (lf 85772107743256)) (node (node (lf 53328528777241) (lf 16845979722) (lf 53328528777241) (lf 53328528777241)) (lf 14430101705) (lf 1076488969238724782) (lf 119858310889516))) (node (node (node (lf 1188989885655154697) (lf 125357748158536) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 96218878664867) (lf 118760409858116) (lf 96218878664867) (lf 96218878664867)) (lf 16174948553) (lf 3227913)) (node (node (lf 14161240211) (lf 1130522262853320712) (lf 14161240211) (lf 14161240211)) (lf 16174686381) (lf 1126021967331868826) (lf 3375425)) (node (node (lf 119857371906203) (lf 16845635616) (lf 119857371906203) (lf 119857371906203)) (lf 35738356211759) (lf 125909316706469) (lf 119856968712216)) (node (node (lf 123705863905425) (lf 7969849198544423469064) (lf 123705863905425) (lf 123705863905425)) (lf 14564270277) (lf 2056437) (lf 105565196386356))) (node (node (node (lf 11610988677) (lf 1785946) (lf 11610988677) (lf 11610988677)) (lf 1351104630041640972) (lf 14698569923) (lf 3277077)) (node (node (lf 47830433718291) (lf 1130534357749841932) (lf 47830433718291) (lf 47830433718291)) (lf 819754100241744018) (lf 123710025162911) (lf 3359063)) (node (node (lf 88521223348365) (lf 1130522264866586662) (lf 88521223348365) (lf 88521223348365)) (lf 12953575585) (lf 16577781927) (lf 9150666008041444212760)) (node (node (lf 8338730055520019054755) (lf 87970862596116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698537163) (lf 2007221) (lf 105565330604086)))) (node (node (node (node (lf 1597603) (lf 136351656640566) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 104464342564896) (lf 125906229436549) (lf 125906229436549)) (lf 7449747535) (lf 2105595)) (node (node (lf 5436088337) (lf 128657491050586) (lf 5436088337) (lf 5436088337)) (lf 7449468967) (lf 66526426882121) (lf 3227943)) (node (node (lf 13745439023113) (lf 1130514567211335702) (lf 13745439023113) (lf 13745439023113)) (lf 1499317) (lf 123710025113761) (lf 3391859)) (node (node (lf 10805829783) (lf 1130511271360757822) (lf 10805829783) (lf 10805829783)) (lf 55530236715075) (lf 13503521126143398363182) (lf 128653330300956))) (node (node (node (lf 11074117765) (lf 119859653066816) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 107764890763326) (lf 1368201) (lf 1368201)) (lf 62127843434569) (lf 3252619)) (node (node (lf 5570207763) (lf 1130480481410842632) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 1117015867454570648) (lf 3522869)) (node (node (lf 14563877013) (lf 1130525562596212762) (lf 14563877013) (lf 14563877013)) (lf 172626681348122) (lf 15369789635) (lf 9150359763266782461976)) (node (node (lf 87045020344130017658339344) (lf 1130534362313244752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 15503909059) (lf 202317723713584) (lf 136350985551916))) (node (node (node (lf 13490135177) (lf 119860189937736) (lf 13490135177) (lf 13490135177)) (lf 95669055742114) (lf 16174948497) (lf 3178765)) (node (node (lf 29139004497941) (lf 1130485979237498892) (lf 29139004497941) (lf 29139004497941)) (lf 16174686353) (lf 745501) (lf 3522881)) (node (node (lf 18143888236565) (lf 1130500274499485732) (lf 18143888236565) (lf 18143888236565)) (lf 11732417495893667069982) (lf 134155788124324) (lf 128653061865496)) (node (node (lf 8265006124671490523280) (lf 114358336749576) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14564270217) (lf 2023651) (lf 119858847760436))) (node (node (node (lf 1302673) (lf 131956428636256) (lf 1302673) (lf 1302673)) (lf 103915728511141) (lf 52232775720983) (lf 3293463)) (node (node (lf 10256777031044749778962) (lf 1130493676355878932) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 169328347742228) (lf 1008928926708973726) (lf 3539297)) (node (node (lf 720662262378037388) (lf 1130500274902138922) (lf 720662262378037388) (lf 720662262378037388)) (lf 17248559265) (lf 1630363545429098570) (lf 98966515908636)) (node (node (lf 55528894341157) (lf 104463537258516) (lf 55528894341157) (lf 55528894341157)) (lf 15772377291) (lf 8121147447) (lf 119858981978166))))) (node (node (node (node (node (lf 286725) (lf 131953610063926) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 107762206408726) (lf 12148056227) (lf 12148056227)) (lf 14027415693) (lf 16577781975)) (node (node (lf 1695919) (lf 1884262) (lf 1695919) (lf 1695919)) (lf 846771849111306380) (lf 122610110881943) (lf 3293467)) (node (node (lf 100615582834835) (lf 1130514567077117972) (lf 100615582834835) (lf 100615582834835)) (lf 12148056213) (lf 53332690018385) (lf 3359083)) (node (node (lf 1302559) (lf 1130525563669954602) (lf 1302559) (lf 1302559)) (lf 5570601027) (lf 1126030764498763946) (lf 7896071240443822080028))) (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (node (lf 1324114368627269666) (lf 118758262374436) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1712335) (lf 17249018081)) (node (node (lf 14026940557) (lf 128657893703776) (lf 14026940557) (lf 14026940557)) (lf 16040468655) (lf 66526963769369) (lf 3244331)) (node (node (lf 48929945329673) (lf 1130534358420930582) (lf 48929945329673) (lf 48929945329673)) (lf 1482905) (lf 1153045214564909264) (lf 3449251)) (node (node (lf 14966579355) (lf 16845881406) (lf 14966579355) (lf 14966579355)) (lf 15369576645) (lf 132507192058031) (lf 100067101294636))) (node (node (node (lf 7231862348606289805445) (lf 126456722931776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96768164659336) (lf 114361960628286) (lf 96768164659336) (lf 96768164659336)) (lf 12396716473473078771728) (lf 3326211)) (node (node (lf 10403094675) (lf 1130493675550572552) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 6107586587) (lf 3359035)) (node (node (lf 1269787) (lf 1130496975696117792) (lf 1269787) (lf 1269787)) (lf 12685058205) (lf 15772442819) (lf 100065759117336)) (node (node (lf 106113677910173) (lf 1130534363252768862) (lf 106113677910173) (lf 106113677910173)) (lf 126458200178882) (lf 132507124760752) (lf 125355869110316))) (node (node (node (lf 1206988890464952324) (lf 128657222615126) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 1417261) (lf 1728595) (lf 3162383)) (node (node (lf 86321931657349) (lf 1130496974353940492) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 53332690034767) (lf 3195211)) (node (node (lf 18143888187405) (lf 16845668388) (lf 18143888187405) (lf 18143888187405)) (lf 105015575691422) (lf 1612353544697692198) (lf 8634040080386325397528)) (node (node (lf 11208532131) (lf 7010528436916257636364) (lf 11208532131) (lf 11208532131)) (lf 1663051) (lf 2056371) (lf 136351522422836)))) (node (node (node (node (lf 548899) (lf 117659958689846) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 96767358402586) (lf 11611185285) (lf 11611185285)) (lf 114362766885004) (lf 206716307161176)) (node (node (lf 2214731789) (lf 136355548954736) (lf 2214731789) (lf 2214731789)) (lf 3288719399) (lf 16577716439) (lf 3277089)) (node (node (lf 819742003801809042) (lf 1130488178931875862) (lf 819742003801809042) (lf 819742003801809042)) (lf 30239992635415) (lf 6510288929) (lf 3244399)) (node (node (lf 2080595991) (lf 1130511270421233712) (lf 2080595991) (lf 2080595991)) (lf 15235326147) (lf 62129856929895) (lf 125354795368476))) (node (node (node (lf 2483200005) (lf 136352327729216) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 96768432144426) (lf 15503515811) (lf 15503515811)) (lf 14966972619) (lf 17248821441)) (node (node (lf 11879587985) (lf 136354743648356) (lf 11879587985) (lf 11879587985)) (lf 12819226791) (lf 123709622509721) (lf 3211569)) (node (node (lf 88520954929289) (lf 1130496975293464602) (lf 88520954929289) (lf 88520954929289)) (lf 2039961) (lf 1859683) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 1130517869235929162) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1026930679425286276) (lf 1080995317913796782) (lf 105564659515436))) (node (node (node (lf 1188963496839159812) (lf 136352327729216) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7181017131) (lf 8781650082664010203198) (lf 7181017131) (lf 7181017131)) (lf 15101206735) (lf 3383707)) (node (node (lf 12013723795) (lf 1130507969201946632) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 122610245066907) (lf 3244351)) (node (node (lf 120407194837147) (lf 1130517866417356832) (lf 120407194837147) (lf 120407194837147)) (lf 4362592311) (lf 195719848542276) (lf 105563317338136)) (node (node (lf 106113677893777) (lf 82472499068936) (lf 106113677893777) (lf 106113677893777)) (lf 48933166948361) (lf 974899) (lf 136350985551916))) (node (node (node (lf 11611021453) (lf 128657491050586) (lf 11611021453) (lf 11611021453)) (lf 26941055082509) (lf 14698602707) (lf 3293455)) (node (node (lf 702645114753925252) (lf 1130517865075179532) (lf 702645114753925252) (lf 702645114753925252)) (lf 12148170899) (lf 123710025195735) (lf 3244369)) (node (node (lf 103914654638235) (lf 1130507971215212582) (lf 103914654638235) (lf 103914654638235)) (lf 175926223028256) (lf 16577847527) (lf 125354526933016)) (node (node (lf 15235080355) (lf 82473304375316) (lf 15235080355) (lf 15235080355)) (lf 1486246156383641666) (lf 9224480056518695862450) (lf 105565330604086)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 7010555469509138186272) (lf 15369281669) (lf 15369281669)) (lf 1695823) (lf 1153058410315284696)) (node (node (lf 3288473609) (lf 8634112174264247173210) (lf 3288473609) (lf 3288473609)) (lf 4228243499) (lf 53332287348809) (lf 3260709)) (node (node (lf 963870386419851410) (lf 1130496975025029142) (lf 963870386419851410) (lf 963870386419851410)) (lf 12819292327) (lf 123710025179345) (lf 3482023)) (node (node (lf 6375596055) (lf 1130525564072607792) (lf 6375596055) (lf 6375596055)) (lf 14161633475) (lf 61030076833871) (lf 119857237147676))) (node (node (node (lf 10000343173) (lf 8486466149786613104704) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 7969849220534656024624) (lf 11879637157) (lf 11879637157)) (lf 16040845519) (lf 3195139)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 136904298930329) (lf 3375413)) (node (node (lf 88520954912905) (lf 1130514567479771162) (lf 88520954912905) (lf 88520954912905)) (lf 172627486720042) (lf 7181492323) (lf 9150287705672744402968)) (node (node (lf 53330676293661) (lf 1130534361910591562) (lf 53330676293661) (lf 53330676293661)) (lf 15503843529) (lf 1974385) (lf 123156845821996))) (node (node (node (lf 13490004101) (lf 131954818023496) (lf 13490004101) (lf 13490004101)) (node (lf 129204361732267) (lf 118760812511306) (lf 129204361732267) (lf 129204361732267)) (lf 14027399313) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 1130525561388253192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 1126021967331803290) (lf 3408193)) (node (node (lf 119857237680274) (lf 1130534359092019232) (lf 119857237680274) (lf 119857237680274)) (lf 35738356211743) (lf 134155788370116) (lf 123155503644696)) (node (node (lf 7084274890716363292816) (lf 104462731952136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 13490495625) (lf 2007267) (lf 105565196386356))) (node (node (node (lf 11611119757) (lf 125359358771296) (lf 11611119757) (lf 11611119757)) (lf 97318390292645) (lf 14698569875) (lf 3162391)) (node (node (lf 47832447000599) (lf 1130485979774369812) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 122610245099727) (lf 3178845)) (node (node (lf 103914654638229) (lf 1130525563401519142) (lf 103914654638229) (lf 103914654638229)) (lf 12953559201) (lf 1108016365720846502) (lf 136349643374616)) (node (node (lf 1351717) (lf 7231979442191768993812) (lf 1351717) (lf 1351717)) (lf 15772278987) (lf 2023543) (lf 109963377180726)))) (node (node (node (node (lf 106663500726404) (lf 109964048269376) (lf 106663500726404) (lf 106663500726404)) (node (lf 1368103) (lf 8781505950983259668512) (lf 1368103) (lf 1368103)) (lf 6375989323) (lf 2056381)) (node (node (lf 5436219409) (lf 131956025983066) (lf 5436219409) (lf 5436219409)) (lf 7449600047) (lf 48934106505241) (lf 3260711)) (node (node (lf 18143619768329) (lf 1130517865746268182) (lf 18143619768329) (lf 18143619768329)) (lf 1581239) (lf 141302345441489) (lf 3252619)) (node (node (lf 12819112095) (lf 1130514569895690302) (lf 12819112095) (lf 12819112095)) (lf 1459205866317692932) (lf 13503516619794991923246) (lf 136349911810076))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 8781532989073698357310) (lf 1450149) (lf 1450149)) (lf 62128917192777) (lf 3260675)) (node (node (lf 1812127763) (lf 1130484879457419272) (lf 1812127763) (lf 1812127763)) (lf 62125695672337) (lf 1117012018962432152) (lf 3359031)) (node (node (lf 10805780617) (lf 16845586458) (lf 10805780617) (lf 10805780617)) (lf 12953559221) (lf 15369789603) (lf 94568200896536)) (node (node (lf 87046200935750735069642768) (lf 1130525566756962392) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 117661570236610) (lf 202317723467824) (lf 1409068))) (node (node (node (lf 900803498022609028) (lf 126457259802696) (lf 900803498022609028) (lf 900803498022609028)) (lf 1053937981860438178) (lf 132506252353737) (lf 3195149)) (node (node (lf 83417800140907063963435012) (lf 1130488178260787212) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607889) (lf 794653) (lf 3547567)) (node (node (lf 18143888236557) (lf 1130507971080994852) (lf 18143888236557) (lf 18143888236557)) (lf 105565935550638) (lf 1892455) (lf 131951596797976)) (node (node (lf 1335331) (lf 118756383326216) (lf 1335331) (lf 1335331)) (lf 114912455598217) (lf 2023635) (lf 123157382692916))) (node (node (node (lf 1433745) (lf 136354475212896) (lf 1433745) (lf 1433745)) (lf 97318390243469) (lf 12618104419557713788950) (lf 3162395)) (node (node (lf 84023517546408279848181778) (lf 1130494775867523092) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (lf 12685058227) (lf 1008928926708908190) (lf 3391845)) (node (node (lf 846764701413228692) (lf 1130507971483648042) (lf 846764701413228692) (lf 846764701413228692)) (lf 141300197630113) (lf 1630363545429098538) (lf 98966515908636)) (node (node (lf 55528357404677) (lf 8781505944386189901844) (lf 55528357404677) (lf 55528357404677)) (lf 129207314800843) (lf 7986798647) (lf 123157516910646))))) (node (node (node (node (node (lf 548869) (lf 136351656640566) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 114359276273686) (lf 15369281699) (lf 15369281699)) (lf 13624713357) (lf 16577781943)) (node (node (lf 113261375897744) (lf 131957099724906) (lf 113261375897744) (lf 113261375897744)) (lf 846773498580074636) (lf 16577667287) (lf 3178785)) (node (node (lf 118207768879251) (lf 1130517865612050452) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 53332690018337) (lf 3391851)) (node (node (lf 2214846491) (lf 16845717546) (lf 2214846491) (lf 2214846491)) (lf 1614019) (lf 1126030764498567338) (lf 105563585773596))) (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164140578) (lf 7969849215037097885734) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 14966989007) (lf 17249018049)) (node (node (lf 10805715081) (lf 136354475212896) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 66526426767385) (lf 3260715)) (node (node (lf 48930482233353) (lf 1130491477735243802) (lf 48930482233353) (lf 48930482233353)) (lf 2039989) (lf 1013431976446263456) (lf 3473785)) (node (node (lf 12819095703) (lf 1130534361105285182) (lf 12819095703) (lf 12819095703)) (lf 13490495621) (lf 131407411994831) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 8855491103254022799424) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8781587032269226901566) (lf 1400875) (lf 1400875)) (lf 101553901350691461298454544) (lf 3449251)) (node (node (lf 12013707411) (lf 1130494775062216712) (lf 12013707411) (lf 12013707411)) (lf 11216124835161333678096) (lf 6107521051) (lf 3391803)) (node (node (lf 6107144219) (lf 1130500274231050272) (lf 6107144219) (lf 6107144219)) (lf 12684992669) (lf 15772442787) (lf 105563317338136)) (node (node (lf 123705863954589) (lf 16846274670) (lf 123705863954589) (lf 123705863954589)) (lf 1646665) (lf 1153054011731607728) (lf 126455380754476))) (node (node (node (lf 1206988891270258692) (lf 131955757547606) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 26941055131685) (lf 5839151171) (lf 3211535)) (node (node (lf 99516339658901) (lf 1130500272888872972) (lf 99516339658901) (lf 99516339658901)) (lf 450611) (lf 12913153249393756454942) (lf 3244363)) (node (node (lf 1946329101) (lf 1130534359360454692) (lf 1946329101) (lf 1946329101)) (lf 1581121) (lf 16040911075) (lf 117657945423896)) (node (node (lf 11476967587) (lf 96766418878476) (lf 11476967587) (lf 11476967587)) (lf 58829979639883) (lf 1859795) (lf 1474612)))) (node (node (node (node (lf 1161964990027153412) (lf 119858981978166) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 15369347237) (lf 104463939911706) (lf 15369347237) (lf 15369347237)) (lf 13960298636) (lf 25233924214)) (node (node (lf 3288473613) (lf 1966192) (lf 3288473613) (lf 3288473613)) (lf 4228259887) (lf 14967038103) (lf 3178789)) (node (node (lf 963857191877664914) (lf 1130491477466808342) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307581975) (lf 6510223393) (lf 3285391)) (node (node (lf 4228112411) (lf 1130514568956166192) (lf 4228112411) (lf 4228112411)) (lf 1663171) (lf 62129856929871) (lf 136349911810076))) (node (node (node (lf 4630683653) (lf 1572928) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 7969849217236121141290) (lf 12282355879) (lf 12282355879)) (lf 16040714443) (lf 1157561459784024256)) (node (node (lf 14027071633) (lf 128658296356966) (lf 14027071633) (lf 14027071633)) (lf 16040452263) (lf 119311441666201) (lf 3244337)) (node (node (lf 119307817394327) (lf 1130500273828397082) (lf 119307817394327) (lf 119307817394327)) (lf 1116998272919437464) (lf 6913040483) (lf 3416479)) (node (node (lf 1318945) (lf 1130522267282505802) (lf 1318945) (lf 1318945)) (lf 14430052547) (lf 1080995317913600174) (lf 109962706092076))) (node (node (node (lf 9740205143287027277828) (lf 117661166649416) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7181000739) (lf 130854635290686) (lf 7181000739) (lf 7181000739)) (lf 16174948559) (lf 3178761)) (node (node (lf 14161207443) (lf 1130514566271811592) (lf 14161207443) (lf 14161207443)) (lf 12953460909) (lf 122610245001371) (lf 3277119)) (node (node (lf 120407060603027) (lf 1130522264463933472) (lf 120407060603027) (lf 120407060603027)) (lf 4362592303) (lf 195719848542244) (lf 109961363914776)) (node (node (lf 123705863938193) (lf 87970057289736) (lf 123705863938193) (lf 123705863938193)) (lf 48933703852041) (lf 811059) (lf 100067638165556))) (node (node (node (lf 95118293049477) (lf 131956025983066) (lf 95118293049477) (lf 95118293049477)) (lf 1351106279510458404) (lf 14430134467) (lf 3326223)) (node (node (lf 810731505810817156) (lf 1130525561656688652) (lf 810731505810817156) (lf 810731505810817156)) (lf 12282388643) (lf 123710025195727) (lf 3342673)) (node (node (lf 86322065875085) (lf 1130514568285077542) (lf 86322065875085) (lf 86322065875085)) (lf 175926222913568) (lf 135805726941351) (lf 126454038577176)) (node (node (lf 12013887651) (lf 7010456383720266088468) (lf 12013887651) (lf 12013887651)) (lf 1486246157188972619) (lf 2040053) (lf 7896071254737473241142)))) (node (node (node (node (lf 1335443) (lf 128655075131446) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 96767761055776) (lf 125906229502117) (lf 125906229502117)) (lf 5436465227) (lf 2056427)) (node (node (lf 5435957257) (lf 126458467762266) (lf 5435957257) (lf 5435957257)) (lf 7449468971) (lf 66526963769431) (lf 3162407)) (node (node (lf 1253401) (lf 1130500273559961622) (lf 1253401) (lf 1253401)) (lf 12819292311) (lf 141302345490649) (lf 3539313)) (node (node (lf 6375858207) (lf 16845766704) (lf 6375858207) (lf 6375858207)) (lf 15235375299) (lf 61030076833839) (lf 123155772080156))) (node (node (node (lf 13221568645) (lf 8855401031261475225664) (lf 13221568645) (lf 13221568645)) (node (lf 1368229) (lf 104465416306736) (lf 1368229) (lf 1368229)) (lf 1712209) (lf 3219847)) (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 1117015867454570696) (lf 3391797)) (node (node (lf 10268876937) (lf 1130517866014703642) (lf 10268876937) (lf 10268876937)) (lf 172627486720026) (lf 15504023779) (lf 85772107743256)) (node (node (lf 35736342700049) (lf 1130525566220091472) (lf 35736342700049) (lf 35736342700049)) (lf 15503909065) (lf 62129856716849) (lf 125355869110316))) (node (node (node (lf 10268844169) (lf 136352864600136) (lf 10268844169) (lf 10268844169)) (node (lf 129204227498147) (lf 118761215164496) (lf 129204227498147) (lf 129204227498147)) (lf 16175079633) (lf 3293449)) (node (node (lf 1220629) (lf 16845438984) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 1126020317460381850) (lf 3440961)) (node (node (lf 119857371898002) (lf 1130494776941264932) (lf 119857371898002) (lf 119857371898002)) (lf 4228309039) (lf 134155788370084) (lf 125354526933016)) (node (node (lf 8265006124671624773784) (lf 8781505937789120135176) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14564335817) (lf 2007219) (lf 109963242962996))) (node (node (node (lf 774704907479523460) (lf 126458870415456) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318390292621) (lf 981902380672499858) (lf 3227927)) (node (node (lf 47832447049751) (lf 1130488178797658132) (lf 47832447049751) (lf 47832447049751)) (lf 169328347856932) (lf 122610245099679) (lf 3277151)) (node (node (lf 103914654638221) (lf 16845684774) (lf 103914654638221) (lf 103914654638221)) (lf 106115557105825) (lf 1925227) (lf 94568469331996)) (node (node (lf 55528357404707) (lf 7674701299961603538964) (lf 55528357404707) (lf 55528357404707)) (lf 14698504387) (lf 8121147495) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 117660629778496) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 118757993938976) (lf 56628540137507) (lf 56628540137507)) (lf 7449731147) (lf 2105533)) (node (node (lf 9731940489) (lf 136354072559706) (lf 9731940489) (lf 9731940489)) (lf 11879702699) (lf 66526426882073) (lf 3309863)) (node (node (lf 48930482233367) (lf 1130522263792844822) (lf 48930482233367) (lf 48930482233367)) (lf 1499289) (lf 123709622460577) (lf 3375481)) (node (node (lf 14966595743) (lf 1130517868430622782) (lf 14966595743) (lf 14966595743)) (lf 13490495683) (lf 132507192090855) (lf 98967589650476))) (node (node (node (lf 11074183301) (lf 8486529200181396406336) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 7969903271426765963326) (lf 11879620745) (lf 11879620745)) (lf 62127843385361) (lf 3285391)) (node (node (lf 5570224147) (lf 1130485978969063432) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681342992) (lf 1117015867454455960) (lf 3408183)) (node (node (lf 119307817394313) (lf 1130534358689366042) (lf 119307817394313) (lf 119307817394313)) (lf 12953559213) (lf 15772475619) (lf 98966247473176)) (node (node (lf 87046201075363972919820304) (lf 16443441240) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 126457663258818) (lf 132507191877809) (lf 8634058105779951190060))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 128654538801323) (lf 123709085524113) (lf 3244301)) (node (node (lf 10182728842672787832836) (lf 1130491476795719692) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8855301943827497320592) (lf 191321466421276) (lf 3227973)) (node (node (lf 2214830107) (lf 1130514568150859812) (lf 2214830107) (lf 2214830107)) (lf 105565935550622) (lf 65428391780391) (lf 136349643374616)) (node (node (lf 2617548835) (lf 7010429357724455305228) (lf 2617548835) (lf 2617548835)) (lf 119310502109321) (lf 2023603) (lf 125356405981236))) (node (node (node (lf 1695889) (lf 1835104) (lf 1695889) (lf 1695889)) (lf 846773498580123812) (lf 122610110882003) (lf 3195163)) (node (node (lf 10256777044239291973655) (lf 1130496974890811412) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 12148170917) (lf 1008928926440472734) (lf 3457381)) (node (node (lf 846764701413228684) (lf 1130514568553513002) (lf 846764701413228684) (lf 846764701413228684)) (lf 9445602264933595480224) (lf 1630361895557480490) (lf 100066027552796)) (node (node (lf 10773132750418740527108) (lf 118757188632596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 129207314768067) (lf 7986667575) (lf 125356540198966))))) (node (node (node (node (node (lf 286739) (lf 1490998) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 118757322850326) (lf 125905692565667) (lf 125905692565667)) (lf 14027366541) (lf 16577650871)) (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 14564384919) (lf 3211553)) (node (node (lf 118208171548823) (lf 1130525562193559572) (lf 118208171548823) (lf 118208171548823)) (lf 9002857884217955877012) (lf 53332689952801) (lf 3441003)) (node (node (lf 2214846487) (lf 1130534359763107882) (lf 2214846487) (lf 2214846487)) (lf 13624713411) (lf 1126029114627145898) (lf 109961632350236))) (node (node (node (lf 1409392645) (lf 128655746220096) (lf 1409392645) (lf 1409392645)) (node (lf 1324114369164197927) (lf 104464745218086) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 16040730831) (lf 17248952545)) (node (node (lf 11879456905) (lf 128658162139236) (lf 11879456905) (lf 11879456905)) (lf 12819226795) (lf 123709622509769) (lf 3391789)) (node (node (lf 84122774184073) (lf 1130493676758532122) (lf 84122774184073) (lf 84122774184073)) (lf 1581209) (lf 1153045214564843680) (lf 3539321)) (node (node (lf 14966579351) (lf 1130525565414785092) (lf 14966579351) (lf 14966579351)) (lf 125907571875973) (lf 131407411994799) (lf 8043645201829859950636))) (node (node (node (lf 13745036271621) (lf 128655746220096) (lf 13745036271621) (lf 13745036271621)) (node (lf 3154485291) (lf 118760007204926) (lf 3154485291) (lf 3154485291)) (lf 12396716473473078722576) (lf 3482023)) (node (node (lf 14161191059) (lf 1130496974085505032) (lf 14161191059) (lf 14161191059)) (lf 11879702701) (lf 52232909840411) (lf 3440955)) (node (node (lf 10404368998033204142098) (lf 1130507970812559392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864795044384964764) (lf 8634112179769926238370) (lf 8043645190834743672856)) (node (node (lf 88521223381137) (lf 7010429355525432049672) (lf 88521223381137) (lf 88521223381137)) (lf 48933703852101) (lf 140753663295664) (lf 128654404042796))) (node (node (node (lf 9731940485) (lf 136353804124246) (lf 9731940485) (lf 9731940485)) (lf 26941055131661) (lf 5839151123) (lf 3244303)) (node (node (lf 99516339626117) (lf 1130507969470382092) (lf 99516339626117) (lf 99516339626117)) (lf 417827) (lf 12913153249393488019486) (lf 3293515)) (node (node (lf 88521223397525) (lf 1130496976098770982) (lf 88521223397525) (lf 88521223397525)) (lf 35738356162593) (lf 131407143526567) (lf 119856968712216)) (node (node (lf 11476983971) (lf 104463000387596) (lf 11476983971) (lf 11476983971)) (lf 58829979607107) (lf 1859763) (lf 128654940913716)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 118757591285786) (lf 12148056197) (lf 12148056197)) (lf 13557596300) (lf 206716307161176)) (node (node (lf 5435957261) (lf 2031736) (lf 5435957261) (lf 5435957261)) (lf 7449485359) (lf 9076798002144061571222) (lf 3195173)) (node (node (lf 963870386017198226) (lf 1130493676490096662) (lf 963870386017198226) (lf 963870386017198226)) (lf 11437512784544503578662) (lf 53332287299617) (lf 3309935)) (node (node (lf 6375596059) (lf 1130517867491098672) (lf 6375596059) (lf 6375596059)) (lf 1728707) (lf 62129856929839) (lf 1277980))) (node (node (node (lf 4630814725) (lf 8265105220901695832128) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 104465013653546) (lf 15503646887) (lf 15503646887)) (lf 1827023) (lf 3162371)) (node (node (lf 14027202705) (lf 131956831289446) (lf 14027202705) (lf 14027202705)) (lf 16040583343) (lf 136904298930377) (lf 3260721)) (node (node (lf 10268893321) (lf 1130507970409906202) (lf 10268893321) (lf 10268893321)) (lf 4228276267) (lf 7181475939) (lf 3383707)) (node (node (lf 35736342732825) (lf 1130525565817438282) (lf 35736342732825) (lf 35736342732825)) (lf 15503794371) (lf 1080995317645164718) (lf 117659287601196))) (node (node (node (lf 1188989885118226436) (lf 123158724870216) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 10994736874783114616866) (lf 114362363281476) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15101206729) (lf 3211529)) (node (node (lf 12013756563) (lf 1130517864806744072) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 1126021967331868874) (lf 3350935)) (node (node (lf 86871888846994) (lf 1130525562998865952) (lf 86871888846994) (lf 86871888846994)) (lf 4362592287) (lf 195719848296484) (lf 117657945423896)) (node (node (lf 123708011454621) (lf 96766150443016) (lf 123708011454621) (lf 123708011454621)) (lf 14027399365) (lf 1666396739890462770) (lf 100067638165556))) (node (node (node (lf 10537246853) (lf 136354072559706) (lf 10537246853) (lf 10537246853)) (lf 1351106279510458380) (lf 14430134419) (lf 3195157)) (node (node (lf 1237015) (lf 16845471756) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 123710025195679) (lf 3277139)) (node (node (lf 103914386186381) (lf 1130517866820010022) (lf 103914386186381) (lf 103914386186381)) (lf 12953575601) (lf 16040911015) (lf 128653061865496)) (node (node (lf 15235113123) (lf 7010483405318030360596) (lf 15235113123) (lf 15235113123)) (lf 12175328519692063694914) (lf 2007269) (lf 8633941017687197483062)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 7674701306558673305632) (lf 125905692565637) (lf 125905692565637)) (lf 6376005711) (lf 2056411)) (node (node (lf 3288604689) (lf 8855491117547673960538) (lf 3288604689) (lf 3288604689)) (lf 4228243495) (lf 53332287348761) (lf 3211559)) (node (node (lf 18143619768341) (lf 1130507970141470742) (lf 18143619768341) (lf 18143619768341)) (lf 9076653868811560468630) (lf 123710025179297) (lf 3359091)) (node (node (lf 10805829787) (lf 1130534360165761072) (lf 10805829787) (lf 10805829787)) (lf 1613893) (lf 110620845065368920025317422) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (node (lf 1450151) (lf 118759067680816) (lf 1450151) (lf 1450151)) (lf 53331750412361) (lf 3227907)) (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 1008925627905540248) (lf 3424565)) (node (node (lf 119307280490633) (lf 1130522264061280282) (lf 119307280490633) (lf 119307280490633)) (lf 172627486654490) (lf 15772459235) (lf 94568200896536)) (node (node (lf 53330676293657) (lf 16846028880) (lf 53330676293657) (lf 53330676293657)) (lf 14430101699) (lf 202317723713616) (lf 131952938975276))) (node (node (node (lf 13490069641) (lf 1638472) (lf 13490069641) (lf 13490069641)) (node (lf 129204361715875) (lf 130856380121176) (lf 129204361715875) (lf 129204361715875)) (lf 15101206673) (lf 3326217)) (node (node (lf 29139004465171) (lf 1130534357481406472) (lf 29139004465171) (lf 29139004465171)) (lf 16174817457) (lf 794715) (lf 3473729)) (node (node (lf 1286173) (lf 1130496975964553252) (lf 1286173) (lf 1286173)) (lf 4228309023) (lf 1099004218327990436) (lf 126454038577176)) (node (node (lf 8265006124671624741008) (lf 107761266884616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14027399305) (lf 2056439) (lf 117659824472116))) (node (node (node (lf 1216014783430770704) (lf 128657893703776) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 95119232770189) (lf 1761367) (lf 3277079)) (node (node (lf 10256632915856673923090) (lf 1130491477332590612) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 169328347856916) (lf 1008928926708973774) (lf 3318163)) (node (node (lf 103914386137229) (lf 1130534359494672422) (lf 103914386137229) (lf 103914386137229)) (lf 12953460897) (lf 61030076604459) (lf 94568469331996)) (node (node (lf 55528894275619) (lf 7969849205141493235732) (lf 55528894275619) (lf 55528894275619)) (lf 15772246211) (lf 8121147479) (lf 117659958689846)))) (node (node (node (node (lf 872488965) (lf 119859653066816) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 7969849213937586257956) (lf 56628540203047) (lf 56628540203047)) (lf 7449862223) (lf 140754267570364)) (node (node (lf 10805715085) (lf 125359358771296) (lf 10805715085) (lf 10805715085)) (lf 11879702695) (lf 66526963769417) (lf 3162411)) (node (node (lf 48929945346057) (lf 1130525562327777302) (lf 48929945346057) (lf 48929945346057)) (lf 2039991) (lf 141302345441441) (lf 3408249)) (node (node (lf 10671579287) (lf 1130522266477199422) (lf 10671579287) (lf 10671579287)) (lf 125907571876035) (lf 132507192090831) (lf 100067101294636))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 111063425695806) (lf 1351817) (lf 1351817)) (lf 12396644407632502259728) (lf 3293443)) (node (node (lf 5570256915) (lf 1130488177992351752) (lf 5570256915) (lf 5570256915)) (lf 11216124835161333678124) (lf 1794139) (lf 3424567)) (node (node (lf 14563942553) (lf 1130493677161185312) (lf 14563942553) (lf 14563942553)) (lf 12953559197) (lf 15504007363) (lf 8633886957998994522136)) (node (node (lf 87046201075363972919787536) (lf 1130534362850115672) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 126458200129730) (lf 140753663541456) (lf 123156845821996))) (node (node (node (lf 9887652997286160605188) (lf 125358687682646) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 128654404575394) (lf 132506252353681) (lf 3260685)) (node (node (lf 86321931657363) (lf 1130493675819008012) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 1826911) (lf 3342661)) (node (node (lf 15944730714125) (lf 1130517866685792292) (lf 15944730714125) (lf 15944730714125)) (lf 105565935485086) (lf 1612353545167495266) (lf 1245208)) (node (node (lf 2885984291) (lf 7010456379322219577356) (lf 2885984291) (lf 2885984291)) (lf 119311039013001) (lf 2056419) (lf 126455917625396))) (node (node (node (lf 1433759) (lf 128658162139236) (lf 1433759) (lf 1433759)) (lf 792728653582860428) (lf 14564384979) (lf 3244315)) (node (node (lf 10256777044239291965458) (lf 1130500273425743892) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12148170901) (lf 1004422578034032798) (lf 3539301)) (node (node (lf 846763051944411276) (lf 1130517867088445482) (lf 846763051944411276) (lf 846763051944411276)) (lf 1597507) (lf 131407411765419) (lf 100066027552796)) (node (node (lf 10773348923200854310916) (lf 87970996813846) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1053962173398212802) (lf 16712130791) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p21552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0258dc2ab12e904ae0958b198c2e185454789b082570694560812b1275224e30b80970136250453b896e825727140958577098a185c30a88988b2f2c0c4da412b834a2b042cb89c5132a0a3c15586170c2a259c4958a8f160604ac4be8983083a063c26380770cc6199433386310c6a18e435486e30d32224c110830906b60d941628b178b162262449c6150c2e2a3c4be841d0e1500e601c80748b2f069456089c5132a0a3c15586170c2a2a3c58185971616259c4c1892b12fa107c09581a51606260c0c7889300ee2ad433383650c720d6c34c8309044d04ae04380970136024c046894312fe231c09588e2912706945818983098e063c5608263112601dc043809b012602344bf88c711c62c441eb81269127199433386350c721b8c34c82230e17002c1f44597834a2c0c56089c5132a0a3c15585970e1615dc44b8929112625ca44bc1e1160e093c34b872b0d41224e4e282ab132a06942cb870b0aee185c30a85df0bae131c2b988928e17069458186150c2e2a3c560893312da26bc0c781e1083e2b8404380970136024c046894913562334474812b8256166e01883d700b5165e58186150c2e2a3c560828f0b2e0aec2cd893312da26bc0c78b07083e2b0a320c6410d31166e20e85770b3618e434c8b0712e9166e385859a8b2f2c0c560828f162e10742bb85970e1618e434c8897160e25ca44bc6190b82185c30a8897160e131c4944b179606185430b8a8f051e25b44d78b07083e1a6431c870b0496165a581c42f16052c560c2815b00ee0184589c6630e521962588c03100e9049e30d8b0f00b604ac093817a961f186c586c031006605fa585c1a5054e0c5618a83629613076c1304b0783c2088a582c577098e0fb2581c61715d92c0600a826095ff05a44a24aed891a13fa189c6170c2a1074547898c85570aac1898ae783062b6e1af831b06c51ef62da89b68627271456d87bd05562b3c14a82ab046a0c4c11c835b06c60d940d481a515ce2bfc57688dd11b2237c57588b895ff25144ac88c915d62452576c267011a2bb2573c6170c2a10745478ae695b71ef456d8afd958e261257dc67501ed2be630b8419083e25fc53b898295ef2a3c4994af58096000407b42c3858601da3dec2350f792bce577807695e31c6c33a4aef8cea190638d8666858719ac16186410d612bb61478ab48f7b0aac3de831306c52aee0b88aac8f7b186c1558ae504fa271403c8183035206940d0819b130a0a543de8959121e249c49f8961012e107c5768abb023608e44614aed82ae056403a803711f11ef64e282ab15ca261414a819b034a06a40c187bd128a24544c9841f15d608e44644aeb8046024408d8ae980962ac603b8ab10c991ef64e282ab15ca26140ef8295033606840d481830c3609f430b861504ca1ef4189835b06ca0af43548a8f0c621a7c127857715cd1ef604b809b0f7a252c20189488f7b0a5430b8615083a15dc3de824f0d4218d43328077012e2494263894e95cf0a544c6895d129226bc1328097083e2ad2572c61503ce0982571c36f06260d6a570c28b00ee2ad433383650c720d6c34c830904412b7e55c836506120d6a55ec617155e2ad44dc8aab157905a60b48ad295bb1ca434a4adb8c3618541408285054e2b5a56cc28515af07941304ad58d0a06ea569c61702a12b46318864d00952b3e0cd837106bd2aee05d80770cc6199433386310c6a18e4342867d0cea06ec0a384e101f118f60d08aa88873025c55d81b90d0a1a2434586310c7218f433186950ca21abc03b822300a2012c162855b087200944dc83cf13512b361108acb8cee1c3434d4ac981ee012c33987290c992b1e30a8abe958b19e40f082210c821a72382c72d0e092b0e34e80770c8219aa560c617156d2afe153825c957b29dc4e14abb8306185c0c28187127a2adc4914ab983c2088255bc0c902a92ad615e8ab380ee1aa4558c7290cc52abe30b861501360af435486310cc601dc20a8710955b00dc03a4aab8c2e185420d8711951e26ca323c6470e212aa630b815486bb113c2df435b86ba01fc1ad46c18c2a0abc2d8808106bd192632486c095372a6c36141eb83d207ac2f54aa780d21042552c5f50c152a5654a86c295470bdc550c71f0d6b1cb435a46458e42191436a83688da30d0c30f464b8c961b4254fc64b0da20daa54ec36b06221b4435dc72f0d752a6e39786b295330b7c17b4a9781e60c4254ac72f0e391bc62f686128d6f1cbc37842db8e461ada165c2db05960212535c069039a05f22e9c5df0ba629aa549c2a504b52a461fc8408951f10a41c683fe951b0b04545c6950e521aa2544c3bd0c060eea099c0a50266016a543c60308520ef2542c42907752a0e21583fe9503180427b413d815a04f41efc3df00b529fe2df85c7054610cc0424475818e11d2221c41508850766052813d07ba016a0eac1d900f2075253ec0ab05b91486290861e94f7233426388d294f317c41088558879f108c1e784f9870a0ef227bc4f9010213da53bc19d0a32109427d4a7588460f5c1de4a7381520f6c02d4a7188460f5c1dd4a6f8bf2128c3074a6d868a187a535c33f0c3d29a60f3825894cf18342a68a658e3e1bee39686fa94c7031c068817a94c321e424a886494bf17e43074a5d857216ea52dc2e506960cca52cc1e7054a08c2136c2b904d9) (ReplayFast.packedGroup 6 0x2c4c03b466f854616fa06dc02101220564026866f01b52d16048808912822d144704b4f816e02d44948ac112212d364bc8b4b86622622139c61504e6097a13dc11904f51c860928720968f02245a34b49812202244a2893f007223725a3c05f009a2d0658c865c967f02ec07b4b3d85420d7a59cc123023e23ca572c6150f8d2a86335807708360aec4a44a9f880e26d2362c72d0d892a360488187037203dc4a6caf10d11234638686a484f704844864039814209ec01c48a386c61b523e3c1e7054a09823b7c6f70c7d1cfe3868668824b1cfc486812511791cfe08f811d11811c8648e894d02362342373c5bd0b591b0e1b7835a8d572a7c36143638e461c8218ac92f1582245a123c2e105ed08b61238363062a24ec11689a28c97262430d86170c3218541b2837d032e05540a88169002a030c0ab88e712020234013805f0cb61cac35582bd050e0a242cdc26112f508b6560861b0c321854116859b0c960df4190819702d20a143f3881505c2228a116c61b0bc6175c18b822d15ca08d413e859a8d830d94325459b8c2a1f1a18ac363048e185459c812b062a24b42cd892905161b9c1ad835f0d820c24040819b0ab616b449282270b66025c54646e786c6091c18a892d0b360d94494828b1672185c30a8adb159e060c0d489251272025c547893308362ad22cdc59b1672186c572823504f90d8e1238363167218543e382cd06be068449d43639276178c2eb8615158208dc18b89a306c6192e30a864b0696211a325c61510290fae1b4864b0d850d8e16687c6865f2a8417a43159672068456d4247848e2ce41318ac70c2a2b6c2ae8acf062a0684492890b12562cfc45f811b0edd091e123832f0dce24ba173c2e105e9091e19782e70d861cbc359826306120b941f58363114e25ec123873e916708d411b895b04ca262239fc30906c6098c453897b1582245c39f826504d226244738241119622cc0c181a3032e26844a38aeb14df106c4b1c2bb133522ce0508ac1122e185c30a815502d2005c4a3818715d6104c04283ff054622b64cd841d1349229e30a88ac8e7f098c30a895b05ea08fc11d88cb13121cfc473826712f6079412f473f81262cec560891702da240405a8119161619bc59e4363967206841b143eb85ca0c2419782e70d861cbc35982630c2a24bc5638b3906b60d8c49581a50336242c492855d06420dbc59f892d117e099408d82f50e7d0cbe1318615065e0fac18482e50696211c453892b04be097400a81e700fe24a418683270216242a453c6150692098c45183210fce229c456c25f04ba005403f8aa8914f17442ef8615114e255a1f5c32f0692098c30a88ad158224ac1f581db04bd0b9e5a08349065e0ce417382e507d61b9e56088ac87d7098c30b86190c2a24ac12f825d003207940f38083050e0a7415483ff124e24a4496893d126609ac110841d11b61a7437b86e707d60e044988407126a17142da88b2865f0cbc49d48a783f21554453432f865e0d242e885df0c2a2d1c1a5884711460c843f38555114e07e44b148a383e6186c30b86190c2a08ec1948321064e0df445a87e70ede065c0a882f5039e1ae445186db0e4e29ba5a3cac1069222b25a2c19702d122b62e885e30bbe175c30a8815062e0c7c18c8235045e22d43f38555115a17d445381f9168714b45334b418c2a0cd417282e1102a0c643f34b3f848208fc4968265124d2b060cf8ac0967b185c0b6890101b6055c0a8815300f2003c03a416d8c2e05b259dc617003e0084473890102db030c0b6815296730abc150812a9577027c55d466f8cde1cac3274b37925615dc4994a7b94f622fa59ac5c70b592cce213808496630a2414589668b372b1c15986150b3604ac1578acf15b602040c181a90b6216b42d9856f0c2e18544b3894112e60a2404b8a8f1566106c4b64b2388362b7a18ac1a506292b9e04e8b1095c3030c31e4aad80f22ab22cdc55d16622b9c59182af159e2b1c56d8ae100f2023404d809711ba166c4a548f991f2045c4874b3195ce2c8c1578acf158e0a3c570c2af0516185456d8081035216b42d98ae115662cbc20d898295c30abc145861503c22b8420985b10b5a156c2d98a8d160d2b9e59182af15cd2c8e159812a963f2c8c58f88e2965f185c30a8a8f12f92cb61b282c49657007c0304b29922623f44638b27823203da592c093011a22e2591c26b04ce255a58dc68916331c6c3284afd8c2e185420e8adf951e25b2422c07715de03fa350c09b00ed1a7e12589848c6b14740eb4631870e1042185c26b00c504ae0958b188577185c30a8a8e851f025c04988c0825726540958097051e0dc44a8428f82562c6c57e81e1138a15dc4ca828f0c3218541ad830915721a5c31a86a1049e0adc15d85c1108904ae4e28afd0aee04ac58d841d132a0a3c1858183030e062c318826712a223bc0b4893a8c731854423463183c2093c34f86a10c6218d4354869715be0af22aec327063a0d6a185c1e1051e1854570807704ca199c31c8699160e2ae42ae830906160d6c19483210fce22d417a8b219542183257ecafd130a098c0958b1b138a10744ca8615054e0984567801503b618f45908ae1012e2542590c18703162492095c12b12412c7e13288de826700cc0994b0b8042012a551caa30c1904ae585812a963b1cac32d4ab39566)) (q (ReplayFast.packedGroup 6 0x46c04880ef03c6060c124822512522cfc33986770e521c34326866904f601dc32989551543008c0254653812201e4025801d003e238401c807512d209dc5984351803e2a8213dc6170bc6175c30a8b2312e606a418b896b16d21b041f28ade844b046c04881e303062aac13d892d044a249c13983511255089608d809103c6060c040807f0c2a07745b58af505321bdc49e869d044909ee0c18aab04f6046c0488b3f0ce61ca4326865311ca007c0254aab823602441458b6a8ca7046c0c18b3f0cee1c3434d86730e521934048808100fe18543298b6b00960a6400180230cfe0896112855b0b612a860ad805e8cff261c13989648ca7046c0c1809106a30a445b542498492186c0d681e302fa09ee08d818304f62cfc33987290c9a19dc386869b023602440c1808100fe18545b5804b05160a4414c800300462b5c1128b530ab616c44c3427b823602440f1818300fe2dac1458291125a2d4c495424983c6055c08d809101de060c30b8615125202ec59f86770cea1c3438d86690cfe051c56f81830bc6175c263897303520c5c4b586c1069a0f9403b41e3830601fc30b85e30bae185456081a10346065c3298ab903c6092418b8b4512d625cc4a08b7716f2259c453826104c600540a9815704f60d9c5b4896916ca2d4c38688e10cbe017a13dc11b16ee2d140dc8a8d0d162d3c38688fb0cbe05b402f88e08493020403f861506a22aac57281e31572065c0d08183049225ec4a1809102362a8403b866704f61c6c0008afa95432b94040807f0c2a0a6c584898684f72ae40cb8ae51286046c0488ad084932ae40cb81a11582060c30b8aa1049209ec08d894716b623dc149801f018601dc0a9866302ae1ca432c805f04ce2d7a124caa103c62ae40d081830492000459d80f705262bca124caa103c62ae40c186170492054c0598ac89543065c0228091051e022457589448493065c0228249154206841248b63052b0a4c1448988849306840c1808100fe18541248aeb15a201dc1498295161226925adc8dd02da23da575c143045a065c040807f0c2a024404a894b11ba100c5ad89488493055c0a1822d03060224575824915d12bae04481e3157206840c1808100be2d1c32e865b078a1c6c39586750cca03f403b847705260a544d2856f07810d4657281e31572065c0d181a1030626844a7898301220a4c1a880770cc6199c394871b0d0a19d45ae8367046e264a1a8c1a30c2e18541a841e39572194c0cb81a30342060c30b861503c625cc4d0894f15ca260c149823512c22bac1a8c35116f72a3c4d74351810201fc30a841d1612270a0f1cab90ca6065c0d0818300fe185c30a81e3168a25ac4a0811b16462ddc5bc8967114e0984131801502a6055c1a8872b0cb6017c4708b5312d20d9c1468ab486a31994343807706a206e25bcc65316ee2c8c55c81971282046c0d0896b168a060c1498ae896ef007c01088e102da23ea591c6170c2a2c8a0f1c08100fe18540f18aab883e2c245554b758536261a5afc23712892d6e2bb86e712a5255e1b382c483c7078c4ab82350c2e1854547895c92af06840f1896315ca255c4c24acb951e266a4abcab9032e060c1498aeb12a1078e5728ab9028608b40cb81a10306078c2bb897b12860a6c11a8aeb12ad078e1848acb03c615bc11a896483c7020403f8615046216c40f1896495972b9455c81970342060c040807f0c2a2b2c584c56f0b612b2e4d28953130e0a4c5754ab995822482329c19703460684560818316b6194c4868917123e024414b8b5f00ee199c38d869900fe185455c82211612244a329c197008a2b2c3298aa181220a3c4a2465396b6065c0d181830ca60a5c5b5811b129e2dcc34e86f715412dce03f8615157208845b8cb0912852dae57a86f70d3a0884003800315912b2e5ad81970346060c03f86150ca60a5c5658b6b129e046c57a86f70d3a2ae41108b6f9612260a57ac6550cf22bd2565c653052e2d6c0cb818300fe024404488dd02da2d4c47b8943023202d455c8acb01ed2dae329829716b6060c040807f0c2a2dac38686690d36089c2ad80770b622db620f8aaa96d72d6c5b58b6516d91906320822696db065c4a84b6b96b62b040d085e30bae086c18b8b688ca72d6c56081a10bc6175c10d8317032e068c30b8b3b128e2684048811b0096194c3868b6510192da630b880c96cf2a3c4a44b658d1619dc0c18617023603dc07e80b309c2054c0ab81ba8d9b01dc1ac86690e1a1b325b0c94304e624fa5aec1830c2e046c07b81b901662d725adcb5b1582068c48f8b5f0342245c14b8197121a02440c1861700ee198c394865916c2236400f8b6504f623cc061815302ae01825b2cac116c2236400f81a3123e2d7c0d08917052e065c486809116c7060c5744ad195a2198a5b0cac10346247c5af81a1122e0a5c0cb890d0122060c03b86630e5219340b688f3004204840254b5f8c2e185420d8a8f12312d6e0cb81a100fe185c30a830d1676251c048811b0096193432787290e56198c32d8b5b05160a444c4897b114e2d4c130826311ce005402f8b5d82ae054a5adc1a1032e251c04881a31342060c30b8615151e266c20d807696b32624186891495af18544ac8ad712f12d5e15185b096ab2d5449e427383ca09ca5aac331130d1b7638d86dc96a7185413a825c96a3) (q (ReplayFast.packedGroup 6 0x185455e8b5504c609721aac08100fe18542d885ad0ab616cc1aa82268cbf078c49d465380fe0cc456b83770fe10aee15d89a28ca30a6404980770cc6199c394871b0d521a6416282230b1618e2271c28b010201fc30a85b10b5a156c2d9822306ab2a2c16242bb80fe00042878355009201340f180810c2a2b3c49282bb09c60a2c1488299128a250c4a98ac705a616b2271c08100fe18541b789450126138c4a985b10b5a156c2d982c50d5a1c6c34c8223160e2dc22aec2611285138e2c4812a809300040f1807f0092143c271892f159e2492287c19d0352251a271c07f000201241aa83650576268a21cc3bd078a013a21bc72d0e32173a15dc04d0002020403f8615159e0d6c184804705160a4414c89451286254c56382d10b59011e05d82bb1292131c20d80ef030602040228b730d3a1bdc335863f0cf21a0c03b8b3f01fe051c1478095008e1c8423b815712962d241ea81dd07760dfc006435593422b3c4a74049809a000407781e30bc6175c1a4830d062e2da43608049044a2704161c30d052e03bc0c18045033a0b0c3908b3f0cee1c3434d8b72858706740c186170c2a2a3c240894909ee0f94289894b012a01dc333871b0d322dca112c939033a2492024c30d052e078c49d834901de078c26f81ab16d2060c30b85d70c2a178405d84c7028a1dfc0e081c50e86203c27084e310162114247809500922a3c3fa83d51355013600080ef03c601fc30b85e30bae18544948941159e067418b896b12e60134112824986962da2026c001128206744b98b2300fe2b3c4b581e31252060c04086170c2a01344bb85ad0b6609244b3826104ba006413183ff12da131c13d82d312d2024c14682c284f7185c41c42498002250403f8acf12d6078c1988928809b00044a0807f159e25ac0f18929009a2552112c4c715bd01360008941033a25cc03f8acf12d60a6c59181e31252060c04086170c2a098412e801904c60ffc4b684c710720ddc4b4809315690006026824912ea046c04882250a1e09ec344868b0e361c3432886750d3219a4357804b0236060c00080f908ee046c048808100fe01441e2835515ae0a44583855b07810d5600f8003003a02440c1808100fe18541458437058a01dc11181570b6616442d6843884f708940d4811b0122060c0df81b902ae09ec33986770e521c3432686a90cd21a6c025801d0006007c01284371326141c1aa44378306020403c807f0c2a0a2c15e82c500ee088c13185b30b2201d42d688f086ab23944c58407131d09ee0c18091023606e40ab81bf0a1e08940d481e30aba02ec0ad835501f21ab4358827b0e361bdc4c988ed0ca219ac145804b00a201dc0128437153e269a2aec9271272141413d893701f202cc05a88f5007a0c0c09c80e88a1f089408d809103c6060c03f86151542193432887290e3619cc34486ad037e06e41aa892d05160af4131826504ba24aa1aac1570352060c05d815902b603e413d899311da241c14582bd04c62ab213dc61709c215743b34225844a0c24361404d8492046c04881e3030609ec1aa8aab0a1e24bc4c480bb167e2a34339815702b61ca432988e70c9a013401c802312b5143e0c1827b06aa046c048829716d50d5613d81e30492046c048807f125225ac05d850f151a197c470427b83c6092408d809100fe09ec494896b0a1e23841aa865f82ae056447d8aad0cbe255619889668cbf098c5a9827712d225541468023057a012c58c86ac86ab143c47081e31252092408d8091030601fc30a81b90d160d54198870d12ce1abc12e8b5304c60af44b4450f83c624a4124811b0122060c03f861502b606e434583310e1a259c32f825d04c6007c02f427b835a078c08d80910306020430d8619061a24bc2cd80bb04f6055c28781b906fa1a2438d86370ca219d407c84771562013400683c506fe0eea558c0230476256a13dc30d0b360244077818300f2194c55c899d15d6007400f8023004a239c4ad899900ea00e4131840516b2266c14584151569092608d809101de060c1b2824906120d6c13d830d0a1e194c2cd8ab9133a2bac00f8023004a239c4ad8999007210145ac899b05161054558805095d7078c49780bb035a03bc0d5811b0122060c04086170c321854026864d0e5218bc339800d01f20dfc23b83ff09ee266c294838113322b261e883ba9573194c0f1892f017606b407781ab023602440c180810c2e185455c804d0c9a1ca43178673001a03e41bf847707fe13dc4cd850115912ae600f80251572239a564c1e3125e02440c1804d0c9a1944394871b0c5e1a2400681bb07022bac4cc459b80fe18540ed81e10b35194e0d680ef03c606ac30b83c51592267432989990796267c240851309ed2b261e68ac915f5194e0f1892f0176046c04881830ca603e433987290cb22bac2038b2b11cd2bae0ad840711cd194e040847715d5143e0f1830906b60c3449780bb035a03bc0d5811b0122060c040861702ae143c0dd86890e36194433a865301f20f1423b84f715f62674289899f07962bca57dc3c501020f24579c99915d70e141dd450f8c3606b40f1817d06120d6c186892f017603bc0d5811b0306185c28084f708ee03e433987290c9a194c2878ac98902267a287c50f133a0f2c55cc4071331194e08d809100a109ee1b2824906120d6c1a5896a8493) (ReplayFast.packedGroup 6 0xc3442246c3853a2d4a1b7c36f06bd100e1c380a108210d5621080af01090a6630a8ae504c225b400c81db03ca0a644ae807700460d52155c093011223920f1c61b0c2a0974130808503ca028c142419b8b6200262ad80488003185403f808103c60aac0498089012a000449688db126a100c37386c2800300040cd800911670cc44d140ef812a26da000c2ab01260244000894515c60aac048800115ca03bc4a148478662245a3fac3e9165d1fbe2bb83ec8f27248c20e89188e23185c30a87108e332cbc26389828d9b020403c86170c2a01d4009803b07fe1022365c94302b223f2155c001046e0aaa361c00115ca078c360c22d166e24f21f7c57707dd18e630b84c70f25143e1498b74883f02ec07c42ab932a0004040807f0c2a2c240008ae50556011c20f81e30a1e2d540f18001083e0aac57280470a1e185c30a86390d8215dc1988af68d83060c4a1892b15f206640ce80771226260c33286690e561c3433e86f5165e197e05d84c7028e136c27246398c2e18541168331128606744c18899098e2cba287cae50306143c49789a512f6268453780770cca1cac3718b0512c5107e000808100fe185420f85ad055618e41b389a28c73107c00080810c2a01fc2d682ab0c32186c0d6837d0cbe18e4572804703c61b0c5aa81830d811b0e0c189a50d832ad434fc6150b1a211a31cc2b90c720004572869e8cbf186430d81ad0002020430a807f083e16b4155837d0cbe21245728367116625ea32fc00115ca020430a807f083e16b415580470c32186c0d6837d10920d9c4d2865f083a258a32fc1831565107e30c841f0b8119463318076883f0004040807f034b18545844047852a0a344bd40098002001e5728984800325d420f808100fe185400485b10ab600040cc8047034a001c4a780910cbe1b044c9836709c6076c0f086508d83020430a807f0b5a185c2de89b50d372a3c20a89ae8cbf060c03b86670e361a6403f861500922c1c5b7465184c2260a003c41f010201fc30a80090b62156c000819903c6060c0038925012215742cd826103b601222cdc92b03c201222aec6170c2a106c57b4007883e020403f8615001216c42ad85ad000206640c18617000e10e42ae804908362d9a2aec093012a25142de894a887301fc30a81db03c21572003c1a5083e020403f8615001216c42ad85ad0306185c0488a8f0872076c003800303c20984597841b098e01dc33186650cd21ca4395870d0c9a19f437a804b028e06c427244398b660124111841708361a544d587290b7a1aa44ab898c834b107c040807f0c2a00242d8855b000206640d280470306251c2cd89a1012229bc024441f8102185403f80090b5a00040d2841f052e0a2c148897b0576262220fc0810c2a01fc00485ad000206944b58293051a259c4b482bb85a20972004c001034a0024026c04d05320a6c4b5404d92ee0a5c4d24009938a013400081a5008e078c0048973134224e415d869a86a310745bd42bb8306020403f86170c2a098400c81db03ca0ffc4b089af0046107421c4009809a00040cc81a50c36185c30c835106fa002432f82bb083e25044b5896d0ca225a2341c3671071107e20f86190c3606940cc837d00fe185c30a81db03ba166c1308ad7128625f4328c367098e20e220fc41f030601dc334870d0dea199c38d86990c32186c0d2819906fa012411083090d821a0c3288949098e0922360c55b083e060c040807f0c2a266c4bd84c704c200641e1847709d11a0e32883670d060922328c41f0c2e20e43288683898e263232fc6190c3600040d2819906fa107c0f1818300fe1854494892f124a24b4495836704c2076c32840098c32186c00081a503320d441be841f03c6060c0048929125e249449681e106ce19421a8c41f009a078c30b861506a208b4494865f151e2cda32fc1e30306020403f861504c22d4c00c81db11b6007c21cc07706ab0124331855b0e52193421c4351883e01340008199030601fc30a80770cc6199c33487290e361c3432686990dea002415d8351128225244a18b61098e098455084e9002a2dcc08a84770612043a1a8c41f009a060c03b8009057619a438686f50cc61ca4326865900fe18541aa84c712fa09745a9826306a223a21aac04d000206640c180810bbe175c27484e508ee14142838355130225fc1ea86538ae60f021aac1e300fe186c30b8b5304e605f43c981b102b62a8446f42bb810201fc30b861507c60ffc00c8261165d002620f804d030601dc332872b0dc619f40008199034a185c30a8a8f083e060c07783311336131c2bb800881df0cc44a3404d800206640d281e300fe02440498089124a251c4a288dd16a60cc44a1400180022482024cac3044500261f7800902ba051a023c001034e2482000c5e30bae03bc000804d00920aec1a48317008e0d521acc18306b10d56186865f052e0d2407781e303060d540d5865303ba08841acc6990e361b2c1ac4355833a2542161c6170c2a10745b340478002013402482bb061a03bc2f185d706920c5c32f82970566024c1aa804705861a0c4e142c3861a197c1a4861b0c3218540ce837d04f60b0c3f74683852e1a0c34dc33113051a0e0c1808100fe185c30a826104ba006413183ff156a10744d74047852e0c3404983550cbe078c0c1807f008e1a0c20f86cc8d07)))) (q (q (ReplayFast.packedGroup 6 0x63a14dc1db04c60a6a281c5c10c2e185444c85df0bae13a644d858b0ae622521bbc00b132903f60058619086a03f42098419082a1c4454f85c70832105438884130c2e18542d682a9165e2a3c198899a81fb002c274812b09d203f421a800b0c3217144b1837686ff11dc24388dd1245001603b86650e561b8c4b1800507d10a6e03b86670e361a644b18ab504420c2412440fd886a002c30c84e90b8a258c30b86151312265c5a6818d151e0a6c572898d00ee25a4333871b0cea190407e89930a060dfa07ec0010c2e13fc2468477090203f21bfc18d053601dc33586f70e1e19a438686f50cca1cac37186630e5219344b184e50b3210ec1bf464180162b944b4829b031a258c30b8615010609840ed80490a0722642c5889a89d310d4274800b08622a7a274c435001613a421882ac89d3000430b843109d206340c5818f15da245a274c43509d210c400589630002185c30a850312d62a3c476828b133625ec03b81e10cca002439585a90dc616cc559824b07d9140e21a800b0c32171c2814639800223b2281c331086218542d682a9130913a600580010c3218544c4818d086223b40d2897912d2252c0f080090b8e16a21bbc9c50b6a0d42156c6190c2a0ab21a8c61711350a86150833108462672150c42312fd0a664a681be831f06340c789a0801708dc00082a1001504962838890823f190403b40e98c2a0a8c373400b9346002c4b180010c2e178c2eb8615031a03a4209811f09fe13ec4708501151e2c0c24083170f2609240928afd03370c344064125808a185c4dc8981137e29dc339812512a61ca4556411f8c2e185408f8b6d06a2270a08fc4130c2e185415185ad151e16f44da841b135503a60c6800101d2238402680770cce1c6c33a884501d2002c217818d0002258c470804d00ee198c39486850c2e13ec28084ff08ee137c02285e30bae23742cb8a770a262c0c18b890d0e4209240df40e9831a002c074811f009a01dc334870d0dea199439586e30cc61ca4326819b0662185430b8a8f031a00042748377165e0a7414c44e9936a260c057865e86ef063408f89630bbe175c274847706ee0f14329437792c60dfa1a4c15b0c71066e0c6807706620d2208fc0010c2a0a8c2d685bd05aa25bc4bf829703c2066a074c18d00161854041811f009a01dc33187290cb219343468423066225fc475827304c2097400f895f002200540ed8263154207f402f811505e603640ab80e91209047e0058427136d002e005811f083210545468710823f0ddc00580010c2e10bc27f8a8d08ee013408f4377801600041bb8419082a23843884377831a002c21a80010c2e186428184ff09f611dc470804d00ee199c38d867513022114581848111ba211c29483770cfd197e14e80848a0710bc005437f92c20fa2005c12d0016268a096c6170c2a105c34d400b831a04b44b180010a06013403b86690e1a1bd4005897309ca0cc4283896712820dde14e88de8017185430b8a8f031a01dc32f800b0662199439586e312c60dda005c3c5031a0dfc00580090779197e56183310c2a185c54786650e561b8c0c6896306921fd414e83e90531140e30b8615054616c4547855b0a0625d40c68963052e01dc332872b0dc60fa44d845038a0625d216ac61504ba0b5404245038016063414b8048825b258c30b86150106104c09689a1031e2a3c218899b009a271403b86630cca1ca439586590dc60fa400285030fde25ea281c6150d86097455e88e6825b104c4b186170c2a0634218804d00ee199439586e3151e04b41988377886a0fa45588b2e825b258c2188413031a013403b80010cca1cac33e86690e1a1bd430a8617151e04b442c83cd078a199c38d869906fe002c198837708ee0efc2ad822286ef063420980830c2a2374274891f130626ec130848715721b2a096c18d082625cc4b684e50a02141c281865f128225c4488812d06ed216630a8617086a258c30c8ac3158e226442c83b3112a162c2df889a958f199439586e30826258c1f487109587198c394864d12c12af6131806295730054096810c86ef01f41bb81d695631b0c20646cb8d9604c408646cb831a020c30a801501660304130814706621b2a556c685037d267e00082a0915b2a3c456436f855e000456d42a185420dba08fcb030902245c4cf80bb0316047c03b8aef01f12a7e30c8615055e2cd2546c00111c12a2e30b899d14ee251a537c6170c2a0ffa4d3c29f010923ae47586c312fd26964c386c311e1258e30b8615151e258a4c8c6190c2a10d420c8711055b0ab459a41a5855a06924c5c4550b8d260630b8001085e13fc23b8981090202ec07c811f137d165e2cb891a93032c0c49148dd831a23720cdc6150335258e26289b092c30014027495b884a10cc4dc48458002185c581842f122213fc05d8477090203e408f897081fb2d644c88915023e03f233fc29b031a000430b8967160610bc48984ff01760c3423b88448693199c38d86990cc61ca4326898715ca25dc1a4804d0002185433f829d03ba2a841308221022a0054184830d0216248a4aac0070c2e000421984ff031a23844a58b03090223b44b389811226253e08f830d16d5252e146829712d123b630c8615055216b40f185c691c3185c21984ff09f6186430a82a30b5a16f4240852911bf02ac04248dd8176) (ReplayFast.packedGroup 6 0x760028001127a13a449689331252107400e8191000e2c0c485401d81260014116861500ee198c33386690e521c6c386864d0d521a6437a801d12160c3408f82210b16076c31c401d812600140008615003a0054060825f04c223d4131807b16160b0415e81150242048c2da8365124a24dc31a8934803b001414a8aa10096249c00e802503ca006c1c28930852b00140008b0312720454085810d061211dc243822109ce24dc00184a1009d06561e7892281df26344bc8577132d002621881a50862021c00280010c2e0d545608ad302aa055c06182ab055200240c881950312001c48a88f31226243427f8481004205a453b891d11b2165c59c8267079a2d1a004c08708620d545608001025a185c0aa80c30166252c14d84ff08ee002448888fb12da046407c86730cee1ca4386864d0cd203bc03b40098862185c000829b09f6021c1aa8155002e186430a80090b520ef422d85c6801310c430b8001053613fc23b808706aa2b04569812d02aa030c15582a90166252c2ad8295160e078434e80090dee195433c80ef12320c3407f40ef8bc6175c18b8087000a08b430d86170c3210541f280ef04f629dc1be429b810e10c41aa8ac1000204b430b81550186252c14d8b77122223ec4b9811916462ba214dc08708620d54560800115a604b430b815501860aac154801712960a541ea840305350f5630a85a90bae18642f083bd0786123c1ea85c6880707842ad8009160e106c34e891f120e1bdc186811915e90aae00086190c2a16b404285c70c360aaa14ac8fd052a244a1aac94b000a000430b892d1252024c1aa84ff091a120448589370322253a1aac005000223b449581e1045a24b40498615000e24e42ae80090b5216cc1258ab2855702b40518180853f25b414dc91912060a56186811916d504b6000809101262bfc1554047852a011c4bc40ef81de246c1898904810f001411686170c2a04b414d89c5010e15dc56540878536021c14e897a853704b400086170c2a110c2cc8ae5053e0a6c1aa84e9086a0ffc20189a68b33185c30a8a8f025a01342218005045a000430b867d1582055414d80b301860a743418599158225f448981910cfd1a0e491898712ee06441868ac50a0519fe30b800102aa030c0598ac1000a08b420e857712ce23f44898119061a03dc33b870d0cd201dc0488089128605a4471467d80021854274829d04ba190616780848537186c30b829a89d300143604443846e110a1aac005045a000449a893d06aa2cda221c005088619040038083025a000430b8615009a19f45608155002a02cc0618261151e13a421180ee8cfb108c49a46418106001411680010c2e1854212895b085624d44d581550aee0054130897e888708dc22145998aee26c2221c005085e001c096804d012a020c00086170c2a110c5608155002a02cc0618261151e13a62098005045a13a403b86670e3619d4281857712da24641bf89028a07248c484837f12ed13a6209804512ce244c186807715de2ca2221c0950826020c002822d0c2e185449e8a8f166e09cc361825d124e236c131807700462c4c03143ef8322248c48c83cf8aee244a1bfc30d164d063e14b8966825b0a8c00280010c36185c096892f15a605540618431031d04b607482a3000a000430d8617086204b449a829b95a60554061818f85360212096c6150c2e03a40778431151e0a8c2d6818f0526001400088e1010a001c09680ab00ee198c39486e9136216cc07480ef0886270428389508627008416ac11900950a6e05080ab030103a621380e8810f001400086170c2a24bc043897a831f0a8c0008615086216b416a8984810f2c040aa40078322065448f8ac11271001600280910126001c0438945025603f61578ace810f267c003c8b3000d002e38a86db0db20db2003c0050126265400380050112002c4d2800112c6021c30b85df0bae185407e8899010a0b2427440fd800a024c04480950846263c4ce833111d5002e002809501260004005842701d22d2c0c7400b81de0016005800502560dbc002c0fd066200142cc86170c2a22b213dc24904f503f6002800b12c6186c30b86190c2a0a6c5b682a101fa271420e831314ee0df41618a8f13360dde1b3827a8627185c30a8b7a81fb001407e86170c2a26e420e8a8f13550a86189899685370014005800103c625ec597841b12aa260a0f1c41311d9063e4c789790552078a002c00b000a04ac1b78005800a22cc003400581fa063c4b186170c2a166402680770cca199c395871b0dc61a640028331133a25ac4e28a8f13362c1c1f7855b07020f3c4cc400581fa063c2cc804d00ee199439586e312c6185c30a8005133a25ac547899b05360f3c4cc838107d10a6e03b86650e561b8c2ad870b009100162cc800b12c61864002850312ed001607e818f0b3201341bb800b12c6185c30c86150cfa0a8414d86410106156c00288990b16170444d400580ee198c394864d0e2200141e7804f13520f141e583c106fe26fa150c59906ee03f400589630002186c30b861905620a8404280ad06fa1a0c4a1467d8c2e186430a897f0b8a26e43208b1706a1190603b86630e521aa430a811f00920c240ed824904be098c15e429b86ee185414d463984be098c559429b84c20a6c12e4599916610c400586391309063e0c681851516)) (q (ReplayFast.packedGroup 6 0x98c55a404d8a02027401881bf022a013207fc6150106256c12e8263155d03ee00189510c32186c1be861706ce131441c40ef8c32186c1be894b031a000430b88c912d22514150808f132603bc21784ff08ee03ec581891516b202ec56680fe81f718540ed81dd04be09dc4ac40ef8c2e239404580e9010613fc23b88dd16062452074c61b0c2a2b6412e408f9296063430b85e30bae131c13d8839062e04bc3b381b7036a139403b873f0de90116001861b0c2a018c154825d04c20794142808f013e0114001861500c60aa4130808f03b60064008894b0bc6175c30c85e1010206640ce85b10b5a0c5c2ad80e90b8e04f42478a7081d306740cc8001118a29ec45e824904460c341ac408f80c60aa430a826103b60974131800312960634047896d131a25241b38097156a138c0f1408f8c32000c30a80630552097413081db00320044131894b011e01e404085b10b5a156c2d980e9034e03bc07d85c707ae29c402d8477022a25d40c682230d3a1a5437b87290cf21aa415f8367083e243207dc001118a2304147836709c503be2ad81db003200444a5818d000218644648969122a2d6405d82290b8e1a741eb8a710dee016c23b8679022a03ea074c0790c32186c1be80190022252c0c681ab01de03a42e383d714e2041c02d40e98002234c20d80e881df006400086191192264c26385c704f60424538408f8c361854154825d04c2079414282631296063400081e3011e10cc042809d01d22322047c94b031a023c074809d008903a600088c1051e0d9c55a408f8002185c30c88c9128a264c04e84c7010a109c2938125131d021e198897c809b113c02d404996060c5a00ec4150d41002625584a700b5000e00085e30bae18542f0800900fe060c001892f126622fc4948297003a1b0449e82730d860974130841d124e236c13180110052011c047808b126a089449284df033204f418b890b126e123c18684791015007649482971266060c040807f0c2a03a42d889350ab6105400e86c304c2236c0ed8048803b24cc0748935082a01fc04086150b62156c4948001117e060c03c85e30bbe178400e808f0132236c4928031009a0664043401d852e166a001c01d0005021e0e0817100b608f406983af03e2006a026c0810c2a01fc2d680e9025901260478048803b021c077804d001201fc2ef85d70c2a00740ce806304e61b0c1308019023e048c00088d71182230c45c841d0052022c58a411f9562018e1988984803b178c2eb8063062e03bc004807f0bbe185400e86c304c20064206811f024715cc53a411f8002185c46288bd14f6066a00ec33112ce244c186801c80c703bc004807900fe18540cc81a700c6047c1eb8127031e004401882610245063e04080790bbe175c02d81070ca5048e19888e312860d244c1411f8002186c46988c10662231c361817d069222e2031c009034e0664558806281df26c400480810c2a01fc2d682bb01de002403f80810c2a16c42ad80e9000a048c198811e825b0b44366411f833a060c4bf894312ce244c20a8099061a047a095c4b10a51048e2f185d701de0c5c0748009010200042f081ab081a048c13d8a7b006210241e9838503b2123c1dd41238102185403f85ad01d2070c16986cc81df0024040861500fe16b415d8009034e03a40cc806386621864293861712fe250c38c812513050026004829d0d86103405784230109011e5a88062803b185c38c880c8013002400e80470d81029e1648084810f000412088cc808f09040008331119500761518001003a22fc05380458862021200ec00908620a8c00083311196029c0424009800209044634005800a0a4c148896a800b063c4bd400380020904465400180060004002812a800f1c34338400586de0002001c99f0003185c30a8003159600140018315125e185c00081550186240408c8087025a2cec116800712d62b944bd80470aee27140048ae90326061c4d08947086629dc156400988260692003c00500060c54497861700020554061890102322b4c0ab8087025a2cec585864f0e56196c0038187128e05a403088e6800f021c0018989000a0c544978617000205540618901023204b4585864d0e5219cc331828b016601dc07c8413083611dc27f89a08007185c30a8a8f000a08b4004800315ca13a456083ef0012000c57284e90c2e00040aa80c3010e04b45608005045a03bc28780450c36186400387111232240c010811915a201dc209899116da26ac4d78a7709fe0df4161848106ce05043a540078012000c57284e90c2e00040aa80c3010e04b45608005045a03bc28780450c3618640ca800700ee104c20d841d07ca105448489c31372046427f8a7709020df44a9814106ce1d1a003c005045a2b940ca86630e5219340038577062623f2003c6630e52193418989088007002404380050002185c026801d1582000c0c88189000e243453b81690819000e0438009009a007430b800102aa030c0968ac1053e00240268087003a048c001841d1389000e45386170002055406180b3025a2b0403b86630cce1ca438d864d0cea140c14a800316ee244416a88fa800701dc333871b0d32198c39486a90cb2098c002822d0582162c0248227000607741868063121e09dc46c4295922a23fc1bf89688247185c0008155018602cc560867f0d05) (q (ReplayFast.packedGroup 6 0x15ac2f542c187220e3c2f542bd86f60dd430f42bb88460ef215bc3d900b50ab621783c2845b077c127822d03fd0aae2cf808485432c74343423d847a0eaa14fc537020d0a6e58d81ba852b108c1dd429380f601e41af428f839e2b52146c0dd0517001c09e427b9632013a13bc51f0c3d09ce21884f884d30abc2d74049889e0122124c1bd06d508f61c583890bd508b60ec86a2807b00f40764229950e123a06dc0b701b5089e0c38aaa844b0a4444b41e38e461afa0edc72d0d4d04ee38d813a83b31c6c34841cf8e521942093c729024d06fe39486e0837b1b6c36c41b58db61ae20d2c7130e11066e3898700832b1c4c37e416d8e5e05b20c9c72f0e05064636786ec831f1b3c36f41678e1a059a0c1c70d0d1504b6395812c82e31cac347416d8e2e173a0b4c6f309b9059e3778468801b190c006413d8c76003209dc637001904b6319800c824f18bc00641258bde1552091c5f1060d047e30a85828213185c26841078c2a161a07fc61709a503ee30b84d481df185c26740e98bde154a059c5ef0ab1023e2f78556810f18542c240778c2a1602032c38d1509000600088ca80c7150c00d40498c4e171a023c34104f900764688680800b1ca433d400380c6000c5608001000a23344cd898d123208e411f894b12da257418681dd04421a7437b8661003a065c0b48ad311d2055c046826b0052017a00ec00300c6001400088cd047225b411f895d03ba266c4a58ac112320c3411086950e521aa44c68143045a252404b8367057a092c13188a712f900160a1822d1582186c2e886170bc6175c00e8239047e0c5c023819702d2029409d8ad302aa0a140ab8167001e229c183805b000a24840248b1f00ca0d940e7864b0c2e064403b8ab50826106c1f284fb12e60c343d04077811a23ba032c5d10bae18640eb832d095e184a024c00512d223fc472895912f22d64015826903ba088434e86f70cc20192023c9a30c32186c1be8ac10bc6175c18b801d028608b44a5827b07ca0f9c0778191016601fc03c8047128a250449f830d08722dcc34e86f70cd618fc03b808d16b602d404340478322252c560804702da023c04b836700ee2ad433182630e52229c588868502ae03ea023c04901d2011c1b38b1f1569011e472895912f209a402340b3929603bc30b81550166030c07f8941127e23dc18681dd00560884006876f0d3903fe30b815501862b4c0ab819112962b04047809706ce01dc55a866304c61ca4453868501f706e408b88f904ca23f2047c96911fe25645ac81dd159a023a077cac1121a24544878189012e0d9c55a826304ca229c489401d828608b456080010c36186446588c9117a0074146819106fa0a3c46080ef06ce229c1318ab507ca0dda00ec19715a6059c0ab81691582000430b88c9117a2c9445c88bb051a064401380fb00be196c3958665003a01dc467841b14ee234a07dc00104c6099c45388c681df2b0400088c9051e22f4460819106ce03bc45d80b5022e03ec0d188d3083601dc33186670e521c6c3428675037e03dc07c830909c209ea07dc001158222f430b8ad302ae06e4344868b0e361c3433a866901f201dc23b8413083613fc46940ef8002231c464861b0c2e05b406188b905022aa413387a703461304469408f816a045c07b408780560032031c2410089011e0148046809b0e141d54049812e022c4724003800608e4022c00111a9000e001893a801300d453940039346000c0008617031a252c022800900c6067453b8049119a26344d989ab0832026c2da80770cc61ca435486e9009a04ec05281d303ae2c3c28080ee809b2cb44c64049800601140048063033a185c53b804d138a265420e894b031a000402488c5112625bc052813b0b6a074c0eb8b0f0a02016c1e284450dda1b3c336801c8093000c4a580450012185c0318a770c321714026819d138a1074043899501f6186c2e885e30bae03fc052813b047e074c0eb87bd0a2e184c0478171060e0124196408f8c36185c074828501061f2427f82b708ee237404740ff8c2e29dc00085e30bae233c2da80ff062e22f4186881681ff067458140fb8f7a2122043c003008a00240318b4d0c2e29dc30c85c5138a1ef404340ef80b60f14222404d8c32185c53b85c5129606341b2804d132a1ef4077889312de0b1435886f70cd60072077c19d0636205c186808f96062482043c4c506a101361b2861714ee067400088d7132e26e4052823f082a026c4b2804d156a23c413182651622261c0e780ff09f5018e4d88003008a27142ef85d70c3217042b989c10c2e185426383511132162c44a404d92ca02341358ab480130114001894b0c36178c2eb861906fa0024026896d131a25241b3809701de26bc0d3831712320c343f8404d8012000c02681a70bc6175c18b86190c360df4084404d8c32186c001837d008a000407d88c9128a0a8404789928013186430d800306fa01144a5818d0002185c03188cd131a26cc4a48367012e021c07789af023e00c404e810709f613fc0048529009a1a2c38686690d5e01dc34f8956820f104c083411f9292186c474817d02b61e12077c001119a25240c6861b0c2e2db403b88390cc6051439487850d0a2c3c0be81bd037202742838505022a26ac1ef89ac80c7000c022806301f603ba084c4c504f5041e30a808304ba) (ReplayFast.packedGroup 6 0x4aa22bc4570896021240fc49510bd1fe6202817e836b06d42a647f58c0617ac0f3c53f03cd1fbe24a87ae8fdb080c107801a8fb3076c36947bd841e048a3d3c7a70c2118962fc86248f63182c3d3ca650a090d461f183508f4301bc0c04793828605ea26bc4d70f6116ee297857a8017002c2dd46d78572297436b83688edf0b74121468588921a123b3c7fd0eaa03cc42f44fb891e10bc27d475182f605f401b80ec8cdb17dc336474780fa13f2250c4a110a91b5e32386d68433039c10c81228e7f00ec0bf439f873e03a2398c4d710e11cbe15c85b886bf04fc1af472d806a090a395c21301651ca61d0808e898f131c3064723874603a2390c87d093e215a38dc4a30ebd1c6616f85f9061d1c5638a88208e2f1f8c3ed849f0fa91c5624f881a8e2710ac27e47118fb61c3626b87d88cdb14cc2c586de89271c3433684928e1f135c436470d90ba21ec24c884e8927219c24988548e1717e42fa88128e1314cc2c5857a8e0f17e42fb87ec813f05ec0bf809f03ad1c0e15c83688e0315cc21883ba8bc321dc26b886a8b97299c38f85cd0bc106d62e581b48dff076c38f46fd8b12170237bc037014201d237aca650c15081629d820502491bce30185ea8ddf08ac2a081f08ddb1fe426b87fa8c8b191430646eb89a615921b6c2b306d91a26344881e8dcf21bc26b887a8dcb01041d5462585be1892371c66f0d351b7e24c86de8dc308ec2e346df8c1e1c940cd855e8dbb14b42fa8a668db70b7c2fd816c8db30b642e3437b816604941d4837a8da3136c3ed46cf89b621f2337c66f0b8d1b365ab85c6865f0cbc52f46cb88aa149a1b6c1ad06d91b0e22a85228d8311542df40a785b2029a35fc4510b7d1ae62fa860c8d6307e4357c2df05e91aa631085be8d4f07cc30c46a1846e170234fc1d903f91a76159827c872b0e542a34421884210b42e2469b885a16c2197c2df065d1a6621084608cc70cf43314695802a005c130808307fd1a460a183588d1f005c00980ec8d1700540aa468989ae2082343c3a30bf91a1622980848c4717b4311861e8d0711b400d46818c4e148a33fc2d1050919f60e080848cf70e541ff467983de079409246438bea190c2ab46778746156233ac0ad08c119ce19786108ce310b42d6466d892a127c426429b85360db2335c46f0bd50fbe2f683ee8cd3189c293441f8bda107a333c35915360b9a332c58b1105198e16682848cc3114c1d28410842f0ea410b808e8cb708340594655841a04920a0c0590281194e19584b68ca312543a7459b859e0a121f4c2a90b590e062fc87ce813b025404e430b8946166a06dc38107d100a6014830a80c3048406d4027804e0182265c1a309950a961528a688c9f09042e1464b88660aa40424481885e12041504649801e005c1d5464386aa183a31fc537024918ee2dd84c50c2118e63a884d90e6118de05780ab0a49012e00f804a8997034426544c18346106a0f3c541003502260f38a9280970224260804a8b57150c1fb80768b5316a404185aa82e305c434b4635807601d224bc497093a21ea0dcc10907fd046e28d861e8117022c0dc4091830e0244010811a8537228c308416385720db2030c1630116018208dc11b0536012a319c24b14b518c61488b068c5f17e45908a988c4b182c0b6871c8c3314d409242f98d6a0be2309c3f900ed17f603984108bc31ad417a450f8a1e1842221c1b5087110fe1a28442831b046c09089ea8317062c0c68a9c84f7033c062817a813b10fc13d86ea806300c404e805a87d310541f4839b0dba1b922ebc4310779174603e807b0b61132e26581548b9f0e1c01f801a8b3f0fc418a459b836e16661b286108b2f0d140be8181018605522c3c0690819064e0c986b28af30f8c2bc45858fba1e2c06c87548b07189c22a85288b03181c2f545658a5e152a2aec3f9081d156629a80e88aaf162c299857885030d140398280873f0e7c1d3801a836b06d437f4555841209fa2a9c2110249143e38f86b5048d141e16f80d905ed1416297854c8a0717f454b433984960ce42bd84f9834a1b22272c31109f218320afc15f09c9138e2fc850282bf138c4f7815f13c113962728a088a070c4430784f98c921c9a19dc5f1067513ce23580fa89d317c436844e7889e14a2272c9ed02c6277a271c15902b62772270c1ed03de17aa26ec0ab033a021226ac1e504b1134e532860c89a311b424583910bd5133e020823c898f0d542bd44c58c8e1c92254c36514bd11e630084a908f113065a0805e895f00b406e42a7854e0212246c0cf02a911e631186f088d301f403d85ac8227067c064811288b71204222c42f0781104e2148412888701cc0c044398a5a153220fc6250c3d107623581088837030c0a74413871a0ef2201c07305090fbe310861e87cf1bc42ec8124836b06d417a43e587f20b4a1efc62905ae17021eac6270c3d0cee19d861e879f0fe407d4389839214921bfc53700ed0df61fc80ee86f714ec00d437780b20f821bac5ef0c3d0dbe314861e86cb228c1b54363839a0714042426f857209ba1afc13902f50d66170833886ab0d8c38343518a5e15f2150c385159106e60dc82a100bd0d2631883fe866314f403b431589e611ac0774313833e03240a743078962149216ac0cf029d0b4e23584eb01dd0b16039817c80c7151403142c38aca))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c41f4445890a11fc2f542498f560d2c3d142318e860d2c3a541eb8cfe1ee2003c0070d2502b62f686210c2a187c222843509be188422d86f10922144c05681eb063e0ca419584b70906201c416875f10fa06dc28889ff14221be4186824883d7188422d86a1088a188437885130c2a16842ce81eb08fa194a0f5c5ed03d60c7c11840ad8a2602b409f8373033a075a054c0a90b01122e403834b1059116e22284550c02176c2128a8109fa068c1e744458c4216fc2ce845b088a122c37848c18482171a314ca5f152a296a19dc629067522ce00c801705e1053e00b847101f6053c07746f58dea159217bc4db0f150b8e1a0820904f9035e17180d705ed17362fc8b210d5d0bd62e682f4882f105c04e48a78f1e1364438453b8bf214ea43ac053074a0f823abc87509461d5a237c46f0b7d1a763028316898f14cc2c584c689930d2c52d8369048a1a721ffc2b303290e4e1c984c907fd130607d84c101dd21b60fc81b488df10cc2374841886610ac19847a98f52092c42047f98c2e187a3cac53d11c900a634b8b1d00511cae22a84088e03167419846e18552098236cc42307810fae52d834b07d51b36270825885330b9419a414f8346053a07bc187053203da086c28904ca2ad2064c0c90219172e088810f00f2003c02d442988520e341e141b18b9620ec3a581b10f09172e2e58795035e1da22e5c1b703661cd209dc167027903e6578813b08ca03e2094c1290b93030408741b58b9617240da45cb8b96183234dc5e90bba123a33fc73709461eca303c86d0f710ff61fe80ee871312c41c441958a5e06540d286070a99158602088d283df097412c81ef00ed024e29b811e809f024c027434d869a0da210fc21f0ac113162dc84c50c1919a608c8117139905b6170816c8047008c04e430f85ca0d2c18746078b7607cc122827c8ba7138413045a380e6103a10cc343043100a60468028831706140c545818066016a2acc3410c3d154e0568b328a770d94306446f854613721bfc6cd0b7d0b6629a855282f300ec01f8178846701fc04085ac813f027c080c343042204942f382191179027e04f834500e6083433f409f813e040431384550cde16fc2ac80e9081214dc34d4101813e115431385c705b211bc33785bf075208141d0801b020212ec218837e8203189c2e382d908de19bc2df81c901be12ac3348a7f086605244538101080a199c46085b10c3214d4119870088df189c2918529038a29fa1bfc3631166021204fc09f0ab203a429c80fd88260aec204409f875208141d0801b013e14d439888cf1121027e1bf8731040a0ea407e83a1003611cc0a680fb07e20fe420088910bde14ec04f88f30659027e237814d1122185c30184f5018a027a29dc1250bde0cb42c084fd00fe16c411d85c289f708d418b409f813e021430e86d886ff0ea4102837f01d217942f3853909f50dfe1d4820507420dfc2f285e709f71cc400d80df1122053406980fb020a04041f884fc88df0b242d185c286ff0ea410283a1003604941bf85ef0e5618742378473029a03ec202840107e219bc2e9446f8c3a11bc11d82950b8d11be30e81f30a7611bc20386e088df037c082866708de229c0bc813f09f514ee30d8143019e181c451853a8e570ea410283a10036037c3988473029a1fe407d46678bb61774069453b8a76199a1d4c3a90e550dfe102853701d204941d4837f080a10041f983df0ba7234c45380850cfa0b6447843df859216842e140fd8bde0cfc31482d707be174c30f85c701d2101c200863d01fa000a479c605045e1c02333c8c30ccd15b62b685ea862b03bc07d831503460212478c055016114ee3f2832f100d081e29d8207024923be0cb8154807b06040be80c3007923b601f80ec9197232c42548eb8ba21712474c4eb0839064e0c9857a91cf09941b448e58b3a047a335c6030cd5238e15288d891c3038c021468b8d1609622c0c617112a160246fc4f301fe237621284fc91b70d2c3e748d990aa0192448c14d11211606235858091af0a74151811e821b067c08648d5833e0324085463d82fa060431e80c315c200fc00188d3870e006a07cc0b501f118f600c80150c2e055431e808111a329bc001484580f22112389c71301f50abe15785b0919f10bc1de4227943a276c51b8a07044e28a2466c14902f6066406948c391861f2a465c34b10310dfe29b837f020e079445f48c987ea1022463c14b0211231630288950bd50e161c288b88e631cc443e48c3849622d2303c6070cd5230629b81070cf222fe08385a104b122f609285e70a7214ec09188bb81c2006a45cc2e905d6006a44ac2ed112922ce2788668912b0bbc00d484f8e9a128c427487b912a027a250c75d094221ea456c14d01f521de43b882a914f052406f81c102f1228e390888e8fd30b9c3f246678cce1fa244dc07308191c5638a882a9133201c52d882c818b031406385ea912f067427e467d838e19f244ac19d02f5224e29b8654912311cc084475b893a1d6a43bc81d093a1d12423c84708191cf639e84a50fa91d3e252874e90db1ebc24e87368f5b1ebc24c87ac90ab180c2b9449b90ce1d7424d88548afb17e440b44e7848a0f8c2be436180f601e41b043bf870a0efa253c4a709cd21ae2c5855e90b3113c02c84b107c1211e2158348908b01f427f412b889e) (ReplayFast.packedGroup 6 0x259237fc4a50ebd09c613886ff0c1518e6252863892cf0c644b34061941e27f450e806113b5259e1908323076a201c22e849d12cb182c4b1c71f0d8a258a39bc7a50f5e241c39b4963911220b431987ba92c3084447a495f951e10223adc75b10c91fee3fd84a30e8125763fd84950fed249e1ad81d5035521fe4938242820b04140a047b58ffa21fc3da8633104517de2fa85f6906f0ddc25689568907120c3aa436f8bde0dba3a5c7f1106e140c3a544f985d213e2404c34108fe08241688a59050a090c19180308bef17dc2fc880892b7083420146a78d8a06f4473432f8d4e0cba3bec4db0ef9256624c885e8a73092c31443a18a720e8226bc4d70f650e861d080e8912b031407548598cfa0602379c3a310b1040e44a801b0206037c379495788521022109c619040a084c00d449f893e21e24aac34307a9245e15e85268d8313bc29343c3878616fa2c0c581104115e63608579122d1b8e31386c108aa1b8c48b45798b1215e227ac46b09e907be0f780868e8f01e43a348738b3a16fa40fc81f10e51b0631386c08e5b0104396491b85a2012224ec869093a1d7a0a9c0c302a51d464488750908b187429342b7908a0ada379c14d1235079e0f3892485ef0bdc439457b8af61bca3fac46d0fe9254e06180ea926f2a643f344eb83e624da247c4eb091d0a66362815d0531254630b83d4929f16942d380848ca71694329494d89c2097a0a3c34b028d056e15c815a92970664088494980fa02040e948bb917605fa4a3c86f127525163578a9903e603541b649438e4e07cc06a81bd06db10fc1b684028f4f1e9c3f3493b868a250a479c5e911e513e6478812289c707cc49d416980e20a0a0a3c24b09f1001617286e10696138c0c5836b017605740a3800502d118d631a807500262a0a4a1c07305050ffe32383ff0b712506039817e91df235c05082dc8887110c54843fd92460ff400d40b1856602c245dc8ef030121ae07388ba86bb189c1ae47d98a6621aa136c7d904d919362c5872e809f2b74326804e927f084431f413b898604ea473c34b11ce296a49cc5f5127124f6313898a92770b4420149398b16131249bc2b308070d142014935827210fa499c34b06d524c63138558925f184c2f2837c925b091423f473f807e1cfa495c8b7149924a65268a3f0aee28ba3f7c7ef0f65249e3e3827c82b728544f2815b141511762fb845c8ca31aec1874497892e1942492c6170bd6248e23984710035148e294819d0a45247e29b890992121d3a263c5f5098d117e22f85c48523298444541e183c20a44127491d939e16d44ec491b88e6034a384c079010211821aacaa506aa1c22247c46b091d20163a087f7093a201248cc39d1191245e31384550b8e10340508634922b17742f385728c6b103431a8408922709540f8491187f20cc2487c34b0d561b8235fc59d0d7d24361ac8a950c1523ee10682d101661704103863f0b8e101c47d490b8c3a171a0a7c345029e229a484c5a70661203640684d90efd21be100820b00351b4636887848d9f13644374365835e0d920a7c909029e12ac1a283410d9e03663c7875f01b21f92367c341029e1244367850f0fc91b3e367888e829f18744848345029d24261a2839e917b01c4021480b944e0894517474d952a297a370c34b05311b461a5877e8d9f0d1423c839e8c831b443bc439f8d9e1e3a177c9f10cd227fa114c5e705de0e7a0a7c14f05a613ac291844f0451107627586c286270b1c320422988d610741898228845b0a2411645bd8bce17742f185e909c21f1c3708572813b106404e456d819e054a22ec5f910150c1e14b856c829f0fd40a742b788ba0c1a09bc137056d02be05785bc833f067c55b46df868622f218ac46b062919862fb86de8c7b186c31e449b8e9a126a033c0670cc102a609a80a8899b133454146c38c4e1b0a483c34b0a0524161a283ee8a070b942814903889e10223c9c0d50f25196e1d1865a92030d2c14c815909511b2e31386ca91ff14b42af4443875600ec20641f983f2110a45bc8b1116e162c45a48fd862a0fec04284f589ea231a2a0c53d0a82098247dc6e104fd213629b8723013d13061fc84c108e603ac01f80370ab91d3e0838077055216ba3a6c74d09321d3a3a6c74d093a2132237c46f0b8d23e601f83aa91ef02ac0eb454d85ca10da17ac1f90df61ad417a854c837719fc2f283ce830f061c0dd48f5874602ca479c2c1077523c6008801501d50dee00a801906f60eaa472c0e701c2079a468c03f0479233e0be803702f51a0e12587088af7031c34144f98af613e419948678be222e446885ea90bb041c2028282909f006412c825f055216aa41cc34b035e14ea155c5a105551d4e1a088b902451bc61a2817a860f07441834497892e1bc4251885c8df3113c20846f1892e219a328c75d0ca21d4a2acc5f10ab11a862c585b68d2728a41868a06803b00740a346678222199a33fc3f9020d028e05180748c47083430c436f867e0dba15bc033056d12de1e884bb0c4612da2dec2a30b7a0b72216c5a90b5e10b4083465387e60cc22c0c495103915b618682208ad315a42b885ea8acf159c2b645118a7a15fc2b944df8ade0f0e21883c2872710ac1c944a18942213c252849f0ea5121641c84d90f09120e251887288ff0b44171447d90860d2c409445b9022)) (q (ReplayFast.packedGroup 6 0xac16f852f0dd607dc05c843701ae13641c1813d001a059c0c78499073500563af882d021e005205cc02b0c1a1c7c29786eb03ee10dc05c8383051612ba086c60d0e3e1c14086410f8bf2183438e86bb05ca0d2c188811d0a75043629786eb0506299a080c6171261036e04f84510d0d02fe1a9828e808b17f4469889a802b201c44485f9024e011400a860b0e4a191c05f882d01b6223205fc015024e0114446888306aa043c49c4015802a049c1088045017e049429580f114be1c7c38285790c1207544b084bd03622872078c65b1011036e3dd864d110502fe00a8101024d00564b2810d0bf2005423b80f101b6297c38f86fb027614bc3d886f5025a00bc42b8171017d04ee3aa88390f1504b652f872506820114096888d0cca0ffa06dc0f1021a01142fc8823104a1e0430587250336036c404845f1051036e38f86fb0a0a159401787250c8e20941e2812d1052190c35084d901b503c60788880825b1c94104834105a211fc52c8195048616241eb864e817f297c38f86c50bf21b84314824d0a9a02fc09d410d8bf20054305871f0d6a1b14086812d0f6a17e4305871f0d8a1ad437d84770aca14140b486330f3904b641187a50d621f42086c5f90c161c9c0de871f0d6a0054086812d0bf2182c38f86c50d6a1bec23b85650a0a1f940b4c02f0a5e2a640fb8625070602e409e816709861b82096c7dd0d5e2a640f980d506da1612086c5f90c161c7c38286b50df6208c3e887450a5e15942828507072e07cc0dc878081e317e414b401581e2005440a40f1802a049c02288270bee182c38e86bb0eb2241c4314015821a049c0228015077e29e200ac127008a005408681691012215c2fb860b0e3a1adc392819b0e3e1bec3a087f70ffa1ffc3cf87b10a5e05c433081fb03ea16542b182210d2e04b423380f108f505a63f987f70ffe19b4401412990da1e7a00ac129002a297c38e86bb0e3e1b1431987368253049c00a8a5f0e4e06f438f86c506820824264410d821a201a088c7b10a5e0a0c37a410d821a1d94086801514be1c943238111008a04a443288610c9a131c49c810f0f5d04a60888015021a14e4314892d0f5d04460868a5f0e3e1c1435a87d70d5e141c0f98789022223d442f411183e617e429786f510da0e5c0dc87ae821b04343af410f848a0acc171410d802a297c38e86bb120d00563f5881d0e8a005430484bb01e6033650381110252172c0cc89fd13b6048450e4015802a1faa065c2190dbd00560b487070c161c940cd8015019620cc3ec88348197049c00a870712c220943a288291046182c392819b0c8e1a8449c809b098e096c38e86bb0f6204341ab8502802b049c4b0801480c317c44aa4015802a246c383806110621bd41cb84290e5501863838127019601843a240cb8c161c7c382883d0dea0e5c1a8406181e614cc383860b0e3e1c142bc85f10686018408781110252032c06688cc80c324841ea40158c1212e41968015042229e41d38061140e0afc36f84b680c3084409285e714f20bcc1e28111022604a40cc806102460f6c120890a802b1c1c305871f0df6209400a83970aca208a00ac60909722074304832d14a21c1c30587250336087c10e85330852157c52985771462005450382bf81e61d1210ec2f30b66098c10482d108fe288c51b8a59005e0afc51486ad043a1a7a14bc2970c15139e47387c0896f1e0c26d882e84b714cc2c9855e843f14cc2ca821e802b043c088801500fe096a1a8c72b0f520d4222fc58b11fd116e313845e873317542de40f988aa104205ec0bd01f10dee23588fc860f00441bd42978e3e1c1437d852f0aca1414141c39703e606e649d84e70b4505c61cc85310a9505a602281278c120cb208dc745094a206a022c323008901ae035859a818f046c2084047850a0a0c1638260808b0c8409383b512ce049c10483410ec605a409183190b92188c13182f30ab6011422e835b093a05c41cb845a808b259c1048341024e05a409186090972113c022804704a21d82023c26111e20f442fe404592ce182425c844f04120d0449d804705060904038804501d6156400b80c70186145425b83b3037210220b4c3af02d1049e4b3862304121d8c09383b9060e0c64304885704c60bcc2ad835b09f21bfc0b8ca29148e288c52881dd052e00bc0fe8171044513e61a0820912ea1d8c31183b9060e05a4091867109f212f43b0828300e21a323b0c26100f60b1c09b887e8ce3082420185a311ca0b1c33888d88d1b08241a081230be224ec02380eb0482030c02288e90236257a0b4c3410be216f40b488b8860f0d042f883ab00e200fc14185bd0245049e18c86230c12215c104834104c60bcc24d84bb144628a40ee876114a2049c017812303fa17243468a0715ba0c1c1ad8a468ec3182424d84bb04120c643118857072e11743b0845b001e005c0948752824f00bc2f882f305d616f417f810f146227f450381df016a07f4346812707321d9a3b1c2090f8e08dc0234761821e117422d84a509321d84375876288b70d6c5038a29148e0c3422d86f5102925d6168887f00620a124b9c1b1143125c626d86d092df0d6c4b5496d874a010e037804292d7122c52348d18be223443de823c90cf0e741d2886686cf28741b38a4692d30464503496786320c8c4b388570dfe0c8440389658bf2) (q (ReplayFast.packedGroup 6 0x215c191835b09161bfc11683210646215c177835b09161bfc00281950a0217c41f2835105f615b40d98a4713f2283428f809102b22862048c48701210d4629e86150be2111452342f785860cc2177c321091617c419283230642215c00286150a7a0bfc05d82dd002e0c040ca822308460a5454485eb08d60d6c31c8a468447185411182dd821a111425d412d825a12ea111c51b036500a60ee8029044504ee49481d081d704ec07589c883370d0c0b8803b1175065619283210646128425e896e814f0aac05340198826066c00c819485a727dc4e88a491482008404e42bf8b9e1032154c52303a614a2151c0050f96001445a884b0c66206214bc8d705b9099e2d4800506b6099a147c16d003507460e8880a851b126c523428b847a0eac2ec816c85131a642074283897a12845234267919624aa12dc41303360e441db874e84b313442228524849f0e741fb8902849b126c116c4bb148d02464e98a19140202444fc4227893a232a110c35b0462291a10fc4b5148d08764fa89c7079227ca10cc54302db213c0b6421790760d2c407421580f601f42d741958a8606520ffc2a305b907ee4468665111107de0cc859d06b9035e08380d700ed07d628f855883bf17240a984f7124d07560ea897283a328bc51a826713cd06e603d80748367185430f41719172213c0b8419b877a175c209808303dd06663ca853d0e0216744714195917e01da0c7c07f00f20b720c6ca13143616d450b418b8c5a187a0b8c5e7117205b61fb810682131c4c0844169915e10e4454416789062d0c3ab41618826102a0a0c04d021904f64fe896913b504ee0c682ee81bb03744e541118c2a14f4088412d8c2a14f422241118cd61fd400d410d821a04441e583c713b104464eb83cd149d043e2098408821b294452a83c913b503ae33489ca81cb291c349822681bb28141e48a02819b03344ed40db885a047a06bc2a904b100fe01f8894819b27f408c80cc802f005c00980ea817f295c51b85b514a902f6367878c817700fc47c801701d502e624f88528117100c49d829d0ba500ae1fa814d0035005620182810bfa226c0f2856111221a52006c74509462082002c807017200143f3800d0a92209c2fc860d0e3e1ad43578727037a1b1447380ba801b02e400a8115000a003404587e70b9a17e43068727037a1c7c36284e70bf2183438f86c50e3a1aec16f8aa30b9a00ac43681f706961b8452d830f0c8a0c440c58289049e0894351852d017a05b2006c00d0bf2022c306871f0e4e1b140de80db000a1e6205dc5f90c1a1c9c0de871f0d8a173416f8aa300560d2c52d822d06d1003600285f9002a0d14045860d0e3e1ad436280bb00e600340bf40bb81aa039449b408b800a209a006c1430dc1001605f80150646035c002808b001a20b405d85f90c1a1c7c382878f111a136443882d307c6155c31188828177053c2fc860d0e4e06f438f86c50176190206bc08b000a053c00a80dd01ca035a06ec82d0bf2183439381bd0e3e1ad44a287e48117022c41685f90c1a1c9c0de871f0d8a1e3c06dc6e102ba043a045c82d01ba0052006c5f9105a183439381bd000a005406d800d011604343ba87b3036624ca086c5f90c1a1c7c3628632801b0054006810c81b70054416810d000a0c8c304814f01b617e43068727037a1e3c08781ad036604442558582822317e43068727037a1c7c36287db017702ec2e6410f89160daa086c0bf0bf220b43068727037a001400a810d0956160c0d68932821b0054002882d01ba053c2fc860d0e4e06f438f86c50df60bdc05d850481bb17e43068727037a1c7c35a8945021a0c8c3ee40d7842a048c06b85e70e51035e10a81230ea6179c10b408b8956160c22a841d0d86074431a8846803f007c04540bf8bf2258c30640bb83e61322002c015064600143f240078faa12643eb4005800e00142fc882d0c1a1c7c36286b5002a2a6405d80bf0de604443c484990f0d02fe2e681f301b902ee2fc882d0c1a1c7c35a8a9901aa17340f98007000a1c9c0de8015022a055c05d894501ba140406b80be81bb182447a8492817f037405f87ac81bb219424c8852800f1f94002882d002a04542a485f90c1a1c7c35a8a990d8a240400340bf8bf2183439381bd0e4a191c0b1872f0572297404c858f0b1a02fc32240bb800a0054006c609021e027a003c5cd0bf2183438f86b5153200ac16f871d0d761b1429c834b0dc218a418880bb03be07fc00380dc800b20b400a8005001a1f92017c7d7092a1f6a006c5f90c1a1c7c35a8115001a2a6440f80d5005e035c2fc860d0e3e1ad454c86c50f1604460b086e0805f25644284005905a00540968111005e14042fc860d0e4e06f438f86c5000a1de2017c1150a0222042fc860d0e3e1c9c0de86c5000a00ba096c1110c8204444168015022a0bdc2fc860d0e3e1c9c0de86c5005e136c002c4d90009044608887dd105a04442fc860d0e4e06f438f86c50d6a25143da411182ae20b400a8115005e17e4306871f0e0a044429c879c805f17e43d886f5005e183438f852f0d8a1ad454c81f70c4a05a42328467051903d61a980f50621049e1a586e102b214ea053c0a70b89044e31388fa821f114433b83a3106d035e0e484b10282044c0bd861d025502e61918015802a201a006c5f90c1a1c7c35a8a990b9a) (ReplayFast.packedGroup 6 0x1042019c24311ae29f42948730806317c41d782c301a21fb2012c0250ee500b651d89d5149629140168416804b0634090891c8047271c4fa89fb13e6009404e4017802e0c0417f83030a7a00241918325064217c40d9862d089e093c435822b03e2095c066803100460ed409b896f093a223a018c07900d229ac20683f90d15005e2f883230c2a14f4004801700a622542ed8953079e180c02b8325064200a409b896e8053127405e40238a7a08ac0f882570edd005e192801706420c0400485f10c2a00a200bc32106020c0c29e861500120c9419185f1002e00fc260803100d62174122825309160f44301835b078a0ecc2b58571010a090c0ef82b30a02008c40283eb10ed008e4e88a41143e292420c802280630c8c26085f10c2a14f401f86030be6176c478832506020bfc181832101ae08b41f9824303660acc0c782970c5a13fc31b8491091602f4307871d0e4e1aec0de83690e95005e1918017064a0c841ad82ff060600241f083b3076a12e42e480310c2a07d42f88a910ab2054c23a8515035500c6192832300120ed41f084b9002e0c0417f83030be2185454880c708ea1bdc2b482428053113c0c540138eb6222a004c32506420024133819500260d0c0048323005200c411f8033030205fc09181c5039a123402d80350ab900ce30a85f105fe039c07081330152016c03e8063077a09641e04029802600240198029006e082401d40378686028a014c013068606540198321064a215c30a83230be200a410e835b021a00dc25d848703ea02ba014c01300660c84192800910ae0c8c2f882f705fa00a41ad848b057600da014c6150a860b742a180288067004c00483210606039c0708857006623e4183838b07ee16ac083874f042a29642138243008a07fa019c01305fe0d0c1928009032a0c8c19085f106b6122c4e98a39006e0aec1e583910446291a009c32500120c84133800906460c841798033002600c4120823f047203ac01d835b091628844fc89e7146a289c51c802d04d602340ee81fd03b219740b2805e8027002401988570026024410483410147048c2f3841304e601da048c00910ae004c01dc25b077d004e01980090642004c104834102460d6c2f3848b006e00a620984230e9d004e0148009032a043c051844b00260ef2014c009005100de4e98a390792290a019c009064600cc01880a901760582019c009064600ec11b8a59006600dc1718075014608540878405010d00ee18180090646090c01d86f704ea0b1c06d8543017603f201dc009064600ce05d80298826103a004c19506460c94190855b007600c4120823f047200241a18091000a00cc091835b1196245421885ad050e289c51a8a210052279a019c031006602a402d846911ca2364026840a81230d0c01880910302048c0e281cd129e2452048c031006602a4070805b154e0c1c15f4009807608e411f8241064600c4192832101220464004834105f61552004c321064a0c8c01d8241047e08e404880050232232c1ad80310012048c1758915046611a416a81d3021604b40ac40098646065401d861d027600d4004805b014a149c2408528827700ec11f8321064a0c8c12082390122001446580050062056c208412d93f2280408b8a1882330c841928323032a00ec120823f0472024401880330602016c03d807900fa0d84234806b000a156c465841b04ba0464032813a82330014465885511d219ec177409180620244075c3410509024630a85f1012217a42ee89150b4e1b34018855b06b615d424581d08123185401885f1012200d4145409181220d6c096848b051902461ad85750ab6180c245840f0a22074201dc5f101220d0c01d82090336048c2f485e30bba022c01d82090122066c0ca8653080610fc0e28312815f03ac118403b833602bc0488343032a0c8c19283210be2093400288cb06b6215c00081190076048c11088d0807717c40ca8091068602bc0cd824d06420c9400288cb06b60004191803b070a09dc3d0403b851a0bac2ee834307720eac39f803b11aa123c45d424d815e066c04883430a7a05b406e87bd07550886301820f097605020cdc09101ce01340574119880e14840c040dd85d60ba42f380d707f2066a057c091032a0c8c19280af0412037442b83430246178c2f88119043b148421f41198686048c2f1810d097607d41dc818100da1d4a06ec0af041202441918325064217c417f80e701ba00141ad885711960004472824d05ba108c2bd822b03e20fa442a40dd85fe08242f886150a7a033443582c1071a15ac03b40cd8a7a08ac48940af864a0c8405780050232033419080af000a0c8c192835b10ae232c086875d049a087424380dc819b024419080af000a0c8c19282ff019a046621a88cb0231033600285f106b6215c465800111ca0b72057c09106460c9419085f1015e0bdc101820f05fa0444096849b019a088217bc3430246010c0b840af812218542f882ff06a202bc14a838f071a0bda057c2ff060614f430a83210be2180c2f5846d015e08ac43540af848602bc42a435185fe0c9442b853d0c2a0c8c2f882dc85f70e6409141ab835615a4189824285df24a4443422d8a7a18541528567023d056e21a81198f72222c36b882a81bb037408c89d281230c94048888e82b31ccc3b8874902b61ce2048c3250642)))) (q (q (ReplayFast.packedGroup 6 0xfcc2d1889b0892154c2d586e480e30074033807300e1025e0088046803f045409a8139143a291c4f489db0312007a048c1a903421d42046c0e30f4102261fc861300fa253c3a7407d87f2052c07f4071867e0c9c01e8662806f080401b401d80020072019c5f90c1a1c7435d871f0d8a18bc1a5830f14b600cc29d864503c2045c04b86a50306061a00ec07100ce01f440385f90c5e183438f86c5003a049c416401d80e217e43068727037a1c7435d871f0d8a17340f9862f05be098c00285750da21c643c2800d14b61b842648225029e14b436d84c3003901f603883810c1a1c7c39386c5037a1f3c3e986e106960dac0ae877a803b1e4452d86e1061e03d40f080b7003901e62fc8129070101c600087e5100e0c9c06c862e80cf1f9443687ba80c301c41d2855c80bf1f4c43687aa80bb18ac48b40578106247a029c2ed0451013e21c8882809719f40bc404380da238201fc605157e022412f825d129a07b4041869d091223ca01dc6ff10ad00de12a885c806b276c02589e8806717e417284e4805b018c147402588661d3a006c6e1006e296a000c31900010026387887880030034000800905b203c2006c0090002084431f81250bce0b6401286e30019009610880ca801b0c841928001042218fc00288cb06b60c8c4b0828280030c84245800d06420d6c0048325005a0094080800101790096016802500120034190835b064a22ac000832506461dcc190879b035e00cc35582a280670c8c19287730f36206400481f7116217ec29681af06d6243c3698143028a153444e8463079d0006313806100021154460402d801200343138321000a18542ac8009001a0c84002861500c2009419181f7005a1d0c409877f06ca1ae2016c02d110220e43bb87970d7200d436e402d8e6a1db435c871f053214ea012c321105900361908325001a0014465800906460094452802d048a11fc461402586420c940068005105500361908009001a082416880eb004a085c0398970804b0c9401288a5004a0024006847f048a0c84191883b0ed2203c2fc862914b60b9436386c503c61b4c188811d06d5009619280250012003423f824506420c8c425802d8ee620640db86ab14b50096006800908fe0b4410480eb06420c8c12280730e3600940d884a90ef9009601687f10e9a0cca006c02500120c94191800d0066128424b845107be00c4373403386420c94191800d00120d6c01288cb032a1b9c22883df078a15d42d984bf07f200cc5208a3d082a0fb40df86e90882025404d89d1048228ca019c45107f2103425c806906f500c61fc858706f50036190848b064a0c841ad8009064600cc38580310eae07ac0b387fb001a1ae401ac71f0d4e1c9a018c03500120c841ad8033064600c40ca4037848a050c0dd403188a21c2c3078727037a1c7c362835b148620b42cc80370a1a2284018880e806f1cec18587be806b0c84191881109061dac41f84a9036e227a019c323064a06641da84970972291a018c8e70db90096190832309160d6c0ea40218ba2116a004c32106b60c9401280051196008416c8008804b24fc00440238b3e0fe43a74021916e16a45264009864a223c010834104120024190870b0c1a1c7c39386c5037a20b4264880680430c94447800906421c2c306871f0e4e1bec36281bd004200942458022804b05a43e4884911ce205a011c6c50046009436e402d85ca1fc2012c7bb100e239c4164023907e1c0c3e1402190861f14457847d0e05005e122889880130c841928009000a223a009c15f0f3500260048321002e00841a180130412048c1ad85e90bba194c104853d080624ec0398867046e1444207401380420c9419185f10066080c17e80170686083c088801309721404248823b047e07cc29e861500120f14190816d01ae113c0d987ed0a3e14540c0817b14c601740348405028605242f5894f0be6047c1228023049209c4465402386b6008c0168031004a222a018c60f0e3e1b1419b40138be200cc10182fd002e00841a1820f022208d411d823f03e60c841ad853d0c2a00241e283250646035c0d983f30c5a140422783e1080a06040bf81ad06c6235401882b1048a004c11882270279004e169860710ee004c136836a8067002401080170a7a0d0c09182eb05d205b406e801b00a6010a010c0210412005c1a0812305d6002432982e906420d6c29e83af0036014c1a081230bba17a443388bc805314f408f82a50ae5008601a85a70a7a008426a867f114d00860048021064a0c8c00b83b5097200cc29e8491006a16942d383210052090c10d82a50cfe02f422e860f090a2034328871c80672b9c1ee86f88053113c0c781ff14fa23bc033840d02e20fe409184ff1089008601a85a706420d6c00b853d0ab600241e28323064a0ed42b78033047e08ec26a848b0cfe00a451289f7146627445168021009e18c2019c0090a7a005c19080370a7a05b41da832106b60c9419188751172048c30e803300ae0aa424b896a8067090c477840d07f200ca01ac32500120c8c1da8035097214f4190811f054a0f441ec86f911de090c10781b909a900d629e8331023e00d415285dd0a2100d600b853d064605b43098331023e0a942888855006a13543f6807f02a2199a01ac0090642048c30e8035006f0f5c2298297048500d60198ae707a6) (ReplayFast.packedGroup 6 0x109c44d406181de231c1fd831280670e7c1a2807307f2157444d8025084a179401980610cea150c00c40858bda18840428087073e241430b8730810f1fe426b4085873e0d143dd40818bde187c03ec5df0ca901e61f88312808f224c0398345041a081c02340778bca179c069406f85c201bc3c9833880df092c0c9824680cf06d43d340658746027a02bc29f00ae1352031c62b06e9017e0f985cc80b30b344ad403d8802237a01bc073006e00f42fe806b0511015610283a90742006a028c20507520e84081404f8b12013c0fd404d87ea0132027c5370c25013623888c911ba03ba025c3970ab900ae14080730806168c0f2817f041600aa019c04b016e00ca025c0b7004500ce1be86130cfe0f3c3a381a30c9500c63048717076a1f7a00ec4f5003900b612a809c803f114c1d5401d8762021200bc07f010216c2003c01d002e01cc1a28263000e02a4002860900020b44201828103e60914129835b005a1154228844d014a1c7c19686c502ae19f442c817d01aa050c17c8717003e236c19b402d802e001c00e80a9000a0b44140889b0afe170a00bc007002e114422a872101520014003801708a2066422a860908b2007401683f90062168418a835b0916087a018c3f90c2607bc04385e50592296407d814d00c601bc396855c805b0004003801708aa02ba014c1c5039a00a200bc6090152005c000832c802f005c003801d0392160c24880a90002001403c860b0e3e14042ba81570fca0bd402f80330f45005e05486090002005c1964019875623e43d040178152001400b8001000e007405283df0e3e1ad405e8031015d005e00e80a9000a001c00b81c1038e0f7c00c40298c3a05d420683f3014d006633e83f30051005e0548005000e005c016861d10e60062016c0a9000a00742a4808d017600040548005152202ba00bc115000e16cc1e28059002e276c52a8a1d012a014432b81910a1a111a00bc04b0152001400384ad0c3a1afc4ab845d0c1e1c7c36280010262005c0548005081a0fe4057401781520074002802d080a005c083404b8152001c00284ad07be0074000813906be0604025853d0b3a184c398404b803a01a40548005000e255c2028029029602ba014c2ab03dd001e00e803504c60004014804f0a0202a4002857502ae001c025844f10ae046c39e84a500661d02025c0010bfa226c1f98037038a012a01bc073068a10fc04d817c800f013c0548005003a00d40398345000200a424885490392023421f817d01aa037c0318037089e215c24c800707ca165c0cf81a30d3601342d183f7082621bc066801a800f001c31787f6806b00040334029800202a4304832d003a00a402781c9087e04d401a4037868a17f401b804480970d8c1898253050100a60548609000200a4196402d8a8a179c2f2806f02de05dc069802c805302a400280770052086402785490152001400e896f0096112c1fc851306fa01f42f2890908ad012e1fc8442805302a400280b50c221c9432380010146012c21a85b70b120154301802880ab012c0548005000201dc05186110e4a191c032404b809600042a4807701520074002804f016a028c03c853d039214a4292861d1082023405f84f100aa16ac08f83ab154e0a9c4b540558b12253c262806900aa02c205fc01d009e072402580b501520014292884100ee08641dd404b8152001402780770002028c30887250c8e12ac0258065886a16dc2c485ab0529012e02784ab0a9201dc054801d000a02d40e480bf0c3a149c10c884109fe01fc0d1806500960eaa05fc04f0956019400e80c3009d02d600080b50afa182c38f87e105ea1eda05ac54900ee215c027801d0152001430887250c8e031c05a8435089616dc2c485ab077902d60e48a1d022a1404294852514aa187421e808d028208e4120812f026a28a405f8a37140e27f42198269016a291c1b3830d01ed031e03b804f09561b6402784ab00ee0efc03240c383920234061406580ca1022061c0a9000a152405dc219075501de027801d039202a4002844f02560e2430e808d00ee0fe427684ef081a01a404289090bca02de031814d079d01de027801d0392113c1c48059096202a4002824f000201dc29e83b510820adc27f82970352069c05180bf09be0392051c7b710da1f8203bc04f003a0724095861d0152001422783890962093c15684f100ee05540be80a9000a013c00e844f07120724095861d011a12c412782ad00ee018c012840506ed01de06f8104804b009403b404f800202a4304832d016e013c00e80a90c120014051860d018602ec1fc859f09ea13cc189814d0806228c1d6886e8187183400e80a90dda1c4439381bd0e3e1ad44a2868881771c9c0de871f0d6a1604017894512b9013e05b80a50e421c7c02c86b5017a0ed400e80a900f202bc052871f0d6a02f400283f909e605342698721009e008c0f980bb00c502f6017895d0d621fba05bc0a9000a185400e86090c5a019c53680b7137902ee071896c806b01cc131811502ae00d405bc13f126902be26b886d0e2102a60008070813b22441fe409b818623b2038c549003a019c038809b067e01cc1668663050207cc12280a50e3e1bec28287e705f203540bf81430139029630680a38bf2201a04ec6fb0d8a14141ac87e68137072c0e18073059a198c1408253010a)) (q (ReplayFast.packedGroup 6 0x5c259894b02e605ac03b8054802f0c7c001c01708aa000c09f8680802f1154313846e8007115431385bf000602cc00e80ab0c32006c00b806503a5007616b8003803a006c2f7862706e20dcc4a8845506ea177c001808f080a10841a4401d8c4e170430c80490036027c010801703a5006e31384550b8e0b4400d86150bde0af43138455036600040148346803714dc39185ef0c4e06cc365893d00020b4416b80ad109a0d1a008c0a111d5003e29a82a101d1003607483910785002e1a28073001624ea004c01d003e003c008801b0696002401186330d8a1b4c1b581ad003e092c1f5800d004a0acc172839f0c4217042e38589028e14ac07484070c7a13a43f24025803e00740068025001f00043f0400d80220c24007800d000a00aa012c0010c420044004802304960fac15986330d92069400f87dd0dfa16ea011c01f003a0044184800f001a00141cf85e1110a1f9c44386170c4213a200fc00f105a0034444801f0022002431986c705b61ac4440401f803a2234007882d001e0e7c0048263001a0044184835b040a097c444834b0c66092c36383eb05b60acc17381f304d623d405989e3013e101c31085c6803b0024006801100360ae41f5824b1111006e007882c801b0024131800d0e620fe44408537053e19e406b400d8e6200440078009105a003436382db0d62005600087e48023201c00d888d0e620e7c0048263004608641fc8015003a08bc29e82130cfe035c00881ed004a01a4206801f0ab9009648885a50a7a18144a78089034e06a418b401d8e62008c004826300021f9444182e103f2007444040238012003c41688890572092c0118883098e0c7c4474023863e002413187311112092c30b8001004617bc33b8619007e08ec515401d803a18fa00dc731063e00040118001001e0024131839f013e0e8410283a900a2213400c806500aa114447a872300a6006c0a68891082217641f8837f0c3a21ec0608abb09f602441578b3d0b85008e004888f110221b43f2400f8636003a00ec3f900ad003e00780a91102007433b8321001e18243f288a3065e201a00ec39f0e62008c30b833b06de0c6c00e402380460c6c0164023801e008c2fc8731009e002400087e5004a18342e6872503e6191c47a802f04ca16e4446402f8bf218343928647111a222426385b7114210ec42d40258e620e7c00a80548047008c18d80010f99008e18d8731009e17bc30b839f067e187c0078803004a008c00488010496131c4094025873e0cfc004852b0a6e20041bc806e80470fe438580230cfe009407f895d048a050c486402d801e02a4440401d801e01c4440400f873e0cfc3988617083e223a004c00f06360022007c009073e1eec02c800f110202a4447400f86520022005c17f048a1a42004c00f111e21f400787bb007a0e7c03980010012002c27181b5003a1c32005c39f09c606d436e802c801300f41cf80730012002c0f981b50dba0074016c031005d00763088a650085002e01e8009073e0d1449d840305660a74005882900d60074308863b0e3e10d437d85fd11360e5c1fc8565104d007638a801d0b01002e1cf893b08060a741598345005a002c3f0806b00660a4400e80b8806700dc1cf4009873e1a243888009036a13ac01940438a9e012c033403d873e011c440403785c2184428789430ce500ce005802d8a1a142414d400b8c76142c005402b80021f8a00dc923115a006a00cc677013d003e00787ba802b053423983ce801f1cc4042802d001e00041cf83450c2e17b40238073003200ac48c85fd11360fc401983130806080443780150a8e053427e817f0c020312019c39f00e60d140a584f5058a05fc44b81c1112223b2015c39f00e600041a28449005601fc0a584f5058a05fc44b81c10d1e224443780ed12760044130402b88921a14189828108060944015803d073a0534437402b8806082c4918047068a185c2f685a300560fd41ca886f029a0314300810880330e7c039800f068a17b401980190e122374448803705120134437806a806f01cc02383450c2e100407785db0bd2133c04b823c8033011c1a285fd113619241c383f110de0eac00c893b080601ac39f81970cbd00ce1cf8047001e185c2f684f508d6167c30083130502100c27085d3041601ec23085fd0c920112016c5ff001e00041cf83450bda00b43e380330bca14fc2a0807b0106010c03f84fd076a0cac0eb80368087185c448886f011500ce2b9843107d100b6007831f00020e7c0168891006622cc4a34033873e0c7c007802d112217fc2f680430066082c0f3403392760e7a016c02d0066010e10086ee806717fc2f680330a7e010c0a6814b003621bc036827f085e0c4a021c5e5068a0b1407d8281033a01e2019c3450c2e17ac49284cb00da082c39f8b0d119e09fc021819d11ed00b62ff8001068a185c2f685e7005a0bc40a680c5128100b62f385ff002208040f48573085e08cc234831309fa090c1da832b00b5003e18f839f0bda224c01985ff0a7a194c016867f00020d1430b825304aa0184492820b001d018617880cf04f6031433e887a801f0d14007806d05e20a142f584dd099605f2016c0330a7a0e7c043802d059e0222019c39f0066018401680878416080404e402d868a0a1413e806d005901861cf82cf00c217941fc892f0112) (q (ReplayFast.packedGroup 4 0x1c1432381bd0fd2091c0f9861911061a0c444831b105a00440b1800f0e5e29742c485910132024c0e782450cb2009c1374005802a001402f8806800f2204005831d000d002e00a800700261c7c36286b5006a002c00c800700261c7c35a82470029006600a82f301b100461a7836b030a0cd2007c2b5069900361068005803218fc444800d0032186444680110e3e1c140028009001e220c34187ba801b003400cc0071101002e173824703e6002a00bc8e70d5d004e3088013063a1272009c60d0bea220c30883b5063a00ea008c60d0bea220a007c33d00fa018a005c0d50015003600480038006160c36584550036189c00684790d5219bc219800f0b61003622a80030c4e004404f80650032129c00640118026186422a801b0c4e005c0088113075201d200bc0130006189c22a86cb00361864206842b06fd004e00186cb08aa006c2f78627003e186c00e840d01f2211c1c38393099a10ac2a880410d8224f453f837f002e0b2c14988c5068e001446583050025007622a86270039007e00186cb08aa006c2f7862712a2211c00ec0390b8d005e13c80808007189c00b851d0b8e08ec00140178c4e1b0c28c846e8007006c2f786270c32000c1f381250966147428b85df0b8e017400b894906fd005e00181250bbe189c1f383ef08f2) (ReplayFast.packedGroup 3 0x1875f0002001c3f28009022a0364009800d0012201c43480f301aa04540f186d5100e003c002800b06d6280400881ad01921bc43dd400d900e004c4348907001d002600087e50012001c4034009801e2a6435986bb0012003448388688027003400440118d7a078c35a86c50daa005a002c0050915003e002882c80070cac001400d88f2000a005c00506b5001e18f8002800b0ca4001c88f000e000c32d88570016129400a850f0006001c02380050031002e3af80058006001c18e800c800700240038003002a00043dd888d05c20014009871f0e4a1c9c0ed86b50d8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21552 : (runProg 6 (evenMask 217) (s21552,get4 s21552 0) p21552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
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
  have u29 := (R (R (R (R (R Z5550 u42 42) u63 63) u93 93) u106 106) u127 127)
  have good : Claims4 f s21552 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5469 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R (R Z7263 u52 52) u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u102 Z1951 102),(R u121 Z3047 121)⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z5778 u42 42) u63 63) u106 106) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1126 u118 118),(R u99 Z2220 99),Z3446⟩,⟨⟨Z520,Z6136,Z520,Z520⟩,(R u92 Z1326 92),Z2454,Z3789⟩,⟨⟨(R Z704 u110 110),Z6480,(R Z704 u110 110),(R Z704 u110 110)⟩,(R u1 Z1666 1),(R Z2766 u118 118),(R (R Z4981 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5610 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z7537 u52 52) u116 116),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u71 Z2007 71),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z5846 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1163 71),Z2260,Z3519⟩,⟨⟨Z557,(R (R Z6228 u52 52) u116 116),Z557,Z557⟩,(R u92 (R u84 Z1431 84) 92),Z2500,Z3860⟩,⟨⟨(R u71 Z745 71),Z6592,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u102 Z1744 102),Z2855,Z5214⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5643,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z7787,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R Z2053 u38 38),Z3326⟩,⟨⟨(R u65 Z415 65),Z5972,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1205 u20 20),(R u46 Z2297 46),Z3579⟩,⟨⟨Z594,Z6300,Z594,Z594⟩,(R u126 Z1544 126),(R u121 Z2548 121),(R (R Z4803 u42 42) u106 106)⟩,⟨⟨Z785,(R (R Z6704 u52 52) u116 116),Z785,Z785⟩,(R u99 (R Z1816 u67 67) 99),(R (R Z2926 u116 116) u118 118),Z5299⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5756 u42 42) u106 106),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R (R Z1075 u69 69) u93 93),Z2081,Z3378⟩,⟨⟨Z472,Z6052,Z472,Z472⟩,(R u57 (R u29 Z1242 29) 57),Z2402,Z3661⟩,⟨⟨(R u46 Z659 46),Z6392,(R u46 Z659 46),(R u46 Z659 46)⟩,(R Z1604 u127 127),(R Z2635 u52 52),Z4870⟩,⟨⟨(R u1 Z823 1),Z6937,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1870 u116 116),(R u121 Z2959 121),(R (R Z5379 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5476,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z7298,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R u102 Z1971 102) u110 110) u118 118),Z3071⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5785 u42 42) u63 63) u106 106) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1132 7),(R u99 Z2230 99),Z3471⟩,⟨⟨Z538,Z6168,Z538,Z538⟩,Z1341,(R u46 Z2465 46),Z3806⟩,⟨⟨(R u7 Z713 7),Z6500,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1694 65),Z2825,(R (R Z5012 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5614 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z943 u3 3),(R (R Z7628 u52 52) u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u99 (R u71 Z2016 71) 99),(R u126 Z3305 126)⟩,⟨⟨(R u71 Z367 71),(R (R Z5861 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1171 71),Z2274,Z3545⟩,⟨⟨(R u92 Z575 92),Z6244,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 (R u84 Z1438 84) 92),(R Z2506 u110 110),Z3866⟩,⟨⟨(R u71 Z751 71),Z6628,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u102 Z1757 102),(R Z2872 u127 127),Z5242⟩⟩,⟨⟨⟨Z159,(R (R Z5651 u63 63) u127 127),Z159,Z159⟩,⟨Z1027,Z7793,Z1027,Z1027⟩,(R u102 Z2057 102),Z3339⟩,⟨⟨(R u65 Z424 65),Z5988,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1215 84),Z2332,Z3594⟩,⟨⟨Z626,Z6328,Z626,Z626⟩,Z1553,Z2560,Z4836⟩,⟨⟨Z797,(R (R Z6746 u52 52) u116 116),Z797,Z797⟩,Z1831,(R u57 Z2939 57),(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R (R Z5760 u42 42) u63 63) u106 106) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1082,(R Z2105 u42 42),Z3386⟩,⟨⟨Z487,Z6080,Z487,Z487⟩,(R u121 Z1270 121),(R Z2427 u63 63),Z3689⟩,⟨⟨Z680,Z6408,Z680,Z680⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u99 Z2655 99),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R Z7032 u52 52) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1893 u5 5) u38 38),(R u121 Z2963 121),(R (R Z5417 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5498 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R (R Z7421 u52 52) u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z5822 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1141 7),Z2242,Z3491⟩,⟨⟨(R Z544 u67 67),Z6184,(R Z544 u67 67),(R Z544 u67 67)⟩,(R Z1364 u28 28),(R Z2479 u64 64),Z3829⟩,⟨⟨(R u7 Z722 7),Z6520,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u99 (R u65 Z1701 65) 99),Z2831,Z5021⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u67 67),(R (R Z7683 u52 52) u116 116),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u99 (R u71 Z2022 71) 99),Z3318⟩,⟨⟨Z386,(R (R Z5868 u63 63) u127 127),Z386,Z386⟩,Z1177,Z2286,Z3550⟩,⟨⟨(R u92 Z582 92),Z6264,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u29 Z1461 29),(R u57 Z2515 57),(R (R Z4741 u42 42) u106 106)⟩,⟨⟨Z771,(R (R Z6668 u52 52) u116 116),Z771,Z771⟩,(R u99 Z1796 99),(R Z2877 u127 127),(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5666 u42 42) u106 106),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z1050,(R (R Z7813 u52 52) u116 116),Z1050,Z1050⟩,(R u102 Z2068 102),Z3353⟩,⟨⟨(R u65 Z431 65),Z6016,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u84 Z1221 84),(R Z2344 u110 110),Z3614⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z6344 u52 52) u116 116),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1558,Z2596,(R (R Z4860 u42 42) u106 106)⟩,⟨⟨Z802,Z6852,Z802,Z802⟩,(R u99 Z1846 99),(R u121 Z2950 121),(R (R Z5342 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R (R (R Z5767 u42 42) u63 63) u106 106) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,(R (R Z1101 u30 30) u54 54),(R u121 Z2126 121),Z3417⟩,⟨⟨Z497,Z6100,Z497,Z497⟩,(R Z1282 u93 93),Z2434,Z3716⟩,⟨⟨Z689,Z6436,Z689,Z689⟩,(R u92 Z1638 92),(R u99 Z2659 99),Z4901⟩,⟨⟨Z859,(R (R Z7080 u52 52) u116 116),Z859,Z859⟩,(R u102 Z1899 102),(R u126 (R u121 Z2998 121) 126),(R (R Z5442 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5508 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R (R Z7459 u52 52) u116 116),Z910,Z910⟩,(R u7 Z1987 7),(R u126 Z3195 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z5834 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1148 7),Z2250,Z3501⟩,⟨⟨Z548,Z6212,Z548,Z548⟩,(R u92 (R u84 Z1422 84) 92),Z2489,Z3835⟩,⟨⟨(R u71 Z736 71),Z6572,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1715,(R Z2850 u63 63),(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5631 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z7774 u52 52) u116 116),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2036,Z3322⟩,⟨⟨(R u1 Z396 1),Z5956,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1197,(R Z2291 u106 106),Z3570⟩,⟨⟨(R u92 Z588 92),Z6284,(R u92 Z588 92),(R u92 Z588 92)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),(R u121 Z2541 121),Z4782⟩,⟨⟨Z779,Z6688,Z779,Z779⟩,(R u99 Z1805 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5686 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1070 u69 69) u93 93),(R u102 Z2072 102),Z3372⟩,⟨⟨Z452,Z6036,Z452,Z452⟩,(R u84 Z1227 84),(R u62 (R u46 Z2358 46) 62),Z3619⟩,⟨⟨Z653,Z6360,Z653,Z653⟩,(R Z1578 u63 63),(R (R Z2612 u116 116) u118 118),(R (R Z4864 u42 42) u106 106)⟩,⟨⟨Z810,(R (R Z6876 u52 52) u116 116),Z810,Z810⟩,(R u99 Z1853 99),(R u121 Z2955 121),(R (R Z5374 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5771 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1113,Z2196,Z3428⟩,⟨⟨(R Z515 u3 3),Z6116,(R Z515 u3 3),(R Z515 u3 3)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2450 u127 127),Z3764⟩,⟨⟨(R Z700 u110 110),Z6452,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u92 Z1651 92),(R (R Z2740 u54 54) u61 61),(R (R Z4942 u42 42) u106 106)⟩,⟨⟨Z882,(R (R Z7143 u52 52) u116 116),Z882,Z882⟩,(R u102 Z1905 102),(R u57 Z3022 57),(R (R Z5465 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5470 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R (R Z7270 u52 52) u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u102 Z1954 102),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5782 u42 42) u63 63) u106 106) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1127 u118 118),Z2222,Z3447⟩,⟨⟨Z522,Z6148,Z522,Z522⟩,(R u92 Z1328 92),Z2459,Z3801⟩,⟨⟨Z705,Z6484,Z705,Z705⟩,(R u1 Z1668 1),(R Z2767 u118 118),Z4982⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5611 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z7562 u52 52) u116 116),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u99 (R u71 Z2010 71) 99),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z5849 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1165 71),Z2261,Z3521⟩,⟨⟨Z561,Z6232,Z561,Z561⟩,(R u92 (R u84 Z1434 84) 92),(R Z2501 u110 110),Z3861⟩,⟨⟨(R u71 Z746 71),(R (R Z6596 u52 52) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u102 Z1750 102),Z2858,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5646 u63 63) u127 127),Z87,Z87⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z7789 u52 52) u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2054 u38 38),Z3327⟩,⟨⟨(R u65 Z418 65),Z5976,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1206,(R u46 Z2302 46),Z3589⟩,⟨⟨Z599,Z6304,Z599,Z599⟩,(R u126 Z1545 126),(R u121 Z2550 121),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z787,Z6708,Z787,Z787⟩,(R u99 (R Z1817 u67 67) 99),(R (R Z2927 u116 116) u118 118),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5757 u42 42) u106 106),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1076,Z2083,Z3382⟩,⟨⟨Z477,Z6056,Z477,Z477⟩,(R u57 Z1245 57),Z2403,Z3663⟩,⟨⟨Z663,(R (R Z6396 u52 52) u116 116),Z663,Z663⟩,(R (R Z1605 u93 93) u127 127),(R (R Z2637 u35 35) u52 52),Z4872⟩,⟨⟨(R u65 Z840 65),Z6973,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1871,(R u121 Z2960 121),(R (R Z5380 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5480 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R Z7351 u52 52) u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R u102 Z1972 102) u110 110),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z5786 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1135 7),(R u99 Z2232 99),Z3472⟩,⟨⟨(R Z540 u67 67),Z6172,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1355,(R u46 Z2467 46),Z3821⟩,⟨⟨(R u7 Z716 7),Z6504,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1695 65),Z2826,(R (R Z5015 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5615 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R (R Z7641 u52 52) u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2018 71),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5862 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1172 71),Z2275,Z3546⟩,⟨⟨Z577,Z6248,Z577,Z577⟩,(R u92 (R u84 Z1440 84) 92),Z2507,Z3868⟩,⟨⟨Z754,Z6656,Z754,Z754⟩,(R Z1762 u106 106),(R Z2873 u127 127),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5652 u63 63) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u29 Z1032 29),Z7795,(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u102 Z2058 102),Z3341⟩,⟨⟨(R u65 Z427 65),Z5996,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1217,Z2334,Z3609⟩,⟨⟨Z629,Z6332,Z629,Z629⟩,(R u29 Z1554 29),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z798,(R (R Z6762 u52 52) u116 116),Z798,Z798⟩,Z1833,(R u57 Z2941 57),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5764 u42 42) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1088,(R u121 Z2121 121),Z3388⟩,⟨⟨(R Z488 u106 106),Z6084,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u121 Z1271 121),Z2428,Z3691⟩,⟨⟨Z681,Z6416,Z681,Z681⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u99 Z2656 99),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z7051 u52 52) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1894 u5 5) u38 38),(R u121 Z2964 121),(R (R Z5433 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5502 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z7435,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1977,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z340 7),Z5828,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1143 7),Z2247,Z3493⟩,⟨⟨(R Z545 u67 67),Z6188,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u92 Z1372 92),Z2485,Z3830⟩,⟨⟨(R u7 Z723 7),Z6524,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1703 65),Z2837,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),Z7701,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2023 71),Z3319⟩,⟨⟨Z387,(R (R Z5870 u63 63) u127 127),Z387,Z387⟩,Z1182,Z2287,Z3563⟩,⟨⟨Z583,Z6272,Z583,Z583⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),(R u57 Z2518 57),Z4749⟩,⟨⟨Z774,Z6672,Z774,Z774⟩,(R u99 Z1797 99),Z2878,(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5669 u42 42) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1053,(R (R Z7838 u52 52) u116 116),Z1053,Z1053⟩,(R u102 Z2069 102),Z3355⟩,⟨⟨Z436,Z6020,Z436,Z436⟩,Z1223,(R Z2345 u110 110),Z3615⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6348,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,Z1559,(R (R Z2607 u116 116) u118 118),(R (R Z4861 u42 42) u106 106)⟩,⟨⟨Z805,(R (R Z6854 u52 52) u116 116),Z805,Z805⟩,(R u99 Z1848 99),(R u121 Z2951 121),(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5768 u42 42) u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1103,(R u121 Z2128 121),Z3422⟩,⟨⟨Z503,Z6104,Z503,Z503⟩,Z1288,Z2438,Z3742⟩,⟨⟨Z690,Z6440,Z690,Z690⟩,(R u92 Z1644 92),(R Z2661 u116 116),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z864,Z7137,Z864,Z864⟩,(R u102 Z1900 102),Z3018,(R (R Z5444 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5588 u42 42) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z917,Z7460,Z917,Z917⟩,(R u7 Z1992 7),(R u126 Z3199 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z5836 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1149 7),Z2251,Z3503⟩,⟨⟨Z551,Z6216,Z551,Z551⟩,(R u92 (R u84 Z1425 84) 92),Z2497,Z3854⟩,⟨⟨(R u71 Z739 71),Z6580,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1734 u38 38) u42 42),(R Z2851 u63 63),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5637 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z7775,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2047,Z3323⟩,⟨⟨(R u1 Z398 1),Z5960,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1198,(R Z2292 u106 106),Z3572⟩,⟨⟨(R u92 Z589 92),(R (R Z6288 u52 52) u116 116),(R u92 Z589 92),(R u92 Z589 92)⟩,(R u126 Z1539 126),(R u121 Z2542 121),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z780,Z6692,Z780,Z780⟩,(R u99 (R Z1813 u67 67) 99),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R (R Z5276 u42 42) u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5701 u63 63) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1072 u69 69),Z2073,Z3373⟩,⟨⟨Z461,Z6040,Z461,Z461⟩,Z1228,(R u62 (R u46 Z2364 46) 62),Z3620⟩,⟨⟨Z654,Z6368,Z654,Z654⟩,(R (R Z1601 u93 93) u127 127),Z2613,(R (R Z4865 u42 42) u106 106)⟩,⟨⟨Z811,(R (R Z6879 u52 52) u116 116),Z811,Z811⟩,Z1857,(R u121 Z2956 121),(R (R Z5375 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5772 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1114,(R Z2213 u35 35),Z3441⟩,⟨⟨Z516,Z6120,Z516,Z516⟩,(R u92 Z1315 92),(R Z2451 u127 127),Z3776⟩,⟨⟨(R Z701 u110 110),Z6460,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1652,(R (R Z2741 u54 54) u61 61),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z883,Z7144,Z883,Z883⟩,Z1911,(R u57 Z3033 57),(R (R Z5466 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5471 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R (R Z7285 u52 52) u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u102 Z1957 102),(R u121 Z3059 121)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5783 u42 42) u106 106),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1128 u118 118),(R u99 Z2223 99),Z3469⟩,⟨⟨Z523,Z6152,Z523,Z523⟩,Z1331,Z2461,Z3803⟩,⟨⟨(R u7 Z707 7),(R (R Z6488 u52 52) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u99 (R u65 Z1689 65) 99),(R Z2769 u118 118),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5612 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z941 u3 3) u20 20),Z7601,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u71 Z2012 71),(R u126 Z3303 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z5852 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),Z2262,Z3522⟩,⟨⟨Z564,Z6236,Z564,Z564⟩,(R u92 (R u84 Z1435 84) 92),(R Z2502 u110 110),Z3862⟩,⟨⟨(R u71 Z748 71),Z6600,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u102 Z1751 102),Z2863,(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,Z5647,Z141,Z141⟩,⟨Z1023,Z7790,Z1023,Z1023⟩,Z2055,Z3333⟩,⟨⟨(R u65 Z421 65),Z5980,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1207 u20 20),(R u46 Z2304 46),Z3591⟩,⟨⟨(R u29 Z609 29),Z6308,(R u29 Z609 29),(R u29 Z609 29)⟩,(R u126 Z1546 126),(R u121 Z2551 121),(R (R Z4828 u42 42) u106 106)⟩,⟨⟨Z788,(R (R Z6712 u52 52) u116 116),Z788,Z788⟩,Z1818,(R Z2928 u118 118),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z5758 u42 42) u106 106),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1077,(R u57 Z2097 57),Z3384⟩,⟨⟨Z478,Z6060,Z478,Z478⟩,(R u57 (R u29 Z1248 29) 57),(R Z2425 u63 63),Z3665⟩,⟨⟨(R u46 Z670 46),Z6400,(R u46 Z670 46),(R u46 Z670 46)⟩,Z1606,(R u99 Z2651 99),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z6990 u52 52) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1885,(R u121 Z2961 121),(R (R (R (R Z5381 u42 42) u63 63) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5487 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z903 84),(R (R Z7368 u52 52) u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5787 u42 42) u63 63) u106 106) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1137 7),(R u99 Z2233 99),Z3488⟩,⟨⟨(R Z541 u67 67),Z6176,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1358,(R u46 Z2469 46),Z3823⟩,⟨⟨(R u7 Z719 7),Z6512,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u99 (R u65 Z1698 65) 99),Z2828,(R (R Z5019 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5616 u42 42) u63 63) u106 106) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z7656,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2019 71),(R Z3315 u127 127)⟩,⟨⟨(R u71 Z369 71),(R (R Z5865 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1174 71),Z2277,Z3547⟩,⟨⟨Z579,Z6252,Z579,Z579⟩,(R u92 Z1443 92),(R u57 Z2509 57),Z3875⟩,⟨⟨Z758,Z6660,Z758,Z758⟩,(R u99 Z1793 99),(R Z2875 u127 127),(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z5663 u42 42) u106 106),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u29 Z1041 29),(R (R Z7796 u52 52) u116 116),(R u29 Z1041 29),(R u29 Z1041 29)⟩,(R u102 Z2059 102),Z3351⟩,⟨⟨(R u65 Z428 65),Z6008,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1219 84),Z2336,Z3610⟩,⟨⟨Z632,Z6336,Z632,Z632⟩,(R u29 Z1555 29),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4839 u42 42) u106 106)⟩,⟨⟨Z799,(R (R Z6791 u52 52) u116 116),Z799,Z799⟩,Z1836,(R u57 Z2946 57),(R (R Z5317 u42 42) u106 106)⟩⟩,⟨⟨⟨Z290,(R (R Z5765 u42 42) u106 106),Z290,Z290⟩,(R (R Z1098 u30 30) u54 54),(R u121 Z2123 121),Z3390⟩,⟨⟨(R Z490 u106 106),Z6092,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u121 Z1276 121),Z2429,Z3696⟩,⟨⟨Z683,Z6428,Z683,Z683⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2657,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),Z7059,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1895 u5 5) u38 38),(R u126 (R u121 Z2992 121) 126),Z5434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5505 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z7442 u52 52) u116 116),Z908,Z908⟩,(R u7 Z1981 7),(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z5831 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1145 7),Z2248,Z3498⟩,⟨⟨Z546,Z6192,Z546,Z546⟩,(R u92 Z1373 92),Z2486,Z3832⟩,⟨⟨(R u7 Z725 7),(R (R Z6528 u52 52) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1704 65),Z2838,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5622,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z7703 u52 52) u116 116),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z2030,Z3320⟩,⟨⟨(R u1 Z389 1),(R (R Z5871 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1191,(R Z2289 u106 106),Z3564⟩,⟨⟨(R u92 Z586 92),Z6276,(R u92 Z586 92),(R u92 Z586 92)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),(R u121 Z2535 121),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z775,Z6680,Z775,Z775⟩,(R u99 Z1799 99),Z2888,(R (R Z5271 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5670 u42 42) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1056,(R (R Z7844 u52 52) u116 116),Z1056,Z1056⟩,(R u102 Z2070 102),Z3357⟩,⟨⟨Z440,(R (R Z6024 u52 52) u116 116),Z440,Z440⟩,Z1224,(R Z2346 u110 110),Z3616⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6352,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u29 Z1564 29),(R (R Z2608 u116 116) u118 118),(R (R Z4862 u42 42) u106 106)⟩,⟨⟨Z807,Z6855,Z807,Z807⟩,(R u99 Z1849 99),(R u121 Z2953 121),(R (R Z5353 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5769 u42 42) u106 106),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1105,(R Z2131 u106 106),Z3425⟩,⟨⟨Z512,Z6108,Z512,Z512⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2440,Z3754⟩,⟨⟨Z692,(R (R Z6444 u52 52) u116 116),Z692,Z692⟩,Z1646,Z2719,(R (R Z4927 u42 42) u106 106)⟩,⟨⟨Z871,Z7140,Z871,Z871⟩,(R u102 Z1902 102),(R u57 Z3020 57),(R (R Z5453 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5608 u42 42) u106 106),Z35,Z35⟩,⟨Z932,(R (R Z7484 u52 52) u116 116),Z932,Z932⟩,(R u7 Z1993 7),(R u126 Z3203 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5837 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1158 71),Z2252,Z3505⟩,⟨⟨Z553,Z6220,Z553,Z553⟩,(R u92 (R u84 Z1428 84) 92),Z2498,Z3858⟩,⟨⟨(R u71 Z740 71),Z6584,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u102 Z1739 102),Z2852,(R (R Z5198 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5638,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z7783,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2049,Z3324⟩,⟨⟨(R u1 Z402 1),Z5964,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1203 u20 20),(R Z2294 u106 106),Z3574⟩,⟨⟨Z590,Z6292,Z590,Z590⟩,(R u126 Z1541 126),(R u121 Z2544 121),(R (R Z4789 u42 42) u106 106)⟩,⟨⟨Z782,(R (R Z6694 u52 52) u116 116),Z782,Z782⟩,(R u99 (R Z1814 u67 67) 99),Z2914,Z5288⟩⟩,⟨⟨⟨Z247,(R (R Z5754 u42 42) u106 106),Z247,Z247⟩,(R (R Z1073 u69 69) u93 93),Z2074,Z3375⟩,⟨⟨(R Z462 u42 42),Z6044,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1232,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3635⟩,⟨⟨(R u46 Z656 46),Z6380,(R u46 Z656 46),(R u46 Z656 46)⟩,(R (R Z1602 u93 93) u127 127),Z2631,(R (R Z4866 u42 42) u106 106)⟩,⟨⟨(R u1 Z814 1),Z6892,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1859,(R u121 Z2957 121),(R (R Z5376 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R (R Z5773 u42 42) u63 63) u106 106) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1124 u118 118),Z2216,Z3443⟩,⟨⟨(R Z518 u3 3),Z6124,(R Z518 u3 3),(R Z518 u3 3)⟩,(R u92 Z1316 92),(R Z2452 u127 127),Z3780⟩,⟨⟨(R Z702 u110 110),Z6472,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1656,(R (R Z2744 u54 54) u61 61),(R (R Z4956 u42 42) u106 106)⟩,⟨⟨(R Z885 u20 20),(R (R Z7168 u52 52) u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1914,(R u57 Z3034 57),(R (R Z5467 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5472 u42 42) u63 63) u106 106) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R Z7288 u52 52) u116 116),Z897,Z897⟩,(R u102 Z1963 102),(R u121 Z3060 121)⟩,⟨⟨Z334,(R (R Z5784 u42 42) u106 106),Z334,Z334⟩,Z1129,(R u99 Z2224 99),Z3470⟩,⟨⟨Z526,Z6160,Z526,Z526⟩,Z1339,Z2463,Z3805⟩,⟨⟨(R u7 Z710 7),Z6492,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1692 65),(R Z2770 u118 118),(R (R Z4992 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5613 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R Z7603 u52 52) u116 116),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u71 Z2013 71),(R u126 Z3304 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z5859 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1169 71),Z2273,Z3528⟩,⟨⟨Z574,Z6240,Z574,Z574⟩,(R u92 (R u84 Z1437 84) 92),(R Z2504 u110 110),Z3864⟩,⟨⟨(R u71 Z749 71),Z6620,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1754,Z2864,Z5239⟩⟩,⟨⟨⟨Z152,(R (R Z5649 u63 63) u127 127),Z152,Z152⟩,⟨(R u29 Z1025 29),(R (R Z7792 u52 52) u116 116),(R u29 Z1025 29),(R u29 Z1025 29)⟩,(R Z2056 u38 38),Z3335⟩,⟨⟨(R u65 Z422 65),Z5984,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1209 84),Z2310,Z3593⟩,⟨⟨(R Z621 u5 5),Z6316,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1547 u93 93),Z2556,Z4830⟩,⟨⟨Z795,Z6739,Z795,Z795⟩,Z1829,(R (R Z2930 u116 116) u118 118),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z5759 u42 42) u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1079,(R u57 Z2099 57),Z3385⟩,⟨⟨Z483,Z6068,Z483,Z483⟩,(R u57 (R u29 Z1253 29) 57),(R Z2426 u63 63),Z3668⟩,⟨⟨Z679,Z6404,Z679,Z679⟩,Z1614,Z2652,(R (R Z4882 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z7007 u52 52) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1888,(R u121 Z2962 121),(R (R Z5414 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5493 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R (R Z7393 u52 52) u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5788 u42 42) u63 63) u106 106) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1139 7),Z2238,Z3489⟩,⟨⟨(R Z543 u67 67),Z6180,(R Z543 u67 67),(R Z543 u67 67)⟩,(R Z1363 u28 28),Z2472,Z3824⟩,⟨⟨(R u7 Z720 7),Z6516,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u99 (R u65 Z1700 65) 99),Z2829,(R (R (R (R Z5020 u42 42) u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R (R Z7658 u52 52) u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u99 (R u71 Z2021 71) 99),Z3317⟩,⟨⟨(R u71 Z370 71),(R (R Z5867 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1175 71),Z2285,Z3548⟩,⟨⟨(R u92 Z580 92),Z6260,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u29 Z1458 29),(R u57 Z2512 57),Z3881⟩,⟨⟨Z770,Z6664,Z770,Z770⟩,(R u99 Z1794 99),(R Z2876 u127 127),(R (R Z5268 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5665 u42 42) u106 106),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1046 u5 5),(R (R Z7810 u52 52) u116 116),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u102 Z2067 102),Z3352⟩,⟨⟨(R u65 Z430 65),Z6012,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1220 84),(R Z2342 u110 110),Z3613⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6340,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u29 Z1556 29),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4859 u42 42) u106 106)⟩,⟨⟨Z800,(R (R Z6837 u52 52) u116 116),Z800,Z800⟩,(R u99 Z1845 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5766 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R Z1100 u30 30) u54 54),(R u121 Z2125 121),Z3413⟩,⟨⟨Z493,(R (R Z6096 u52 52) u116 116),Z493,Z493⟩,(R u121 Z1277 121),Z2431,Z3703⟩,⟨⟨Z686,Z6432,Z686,Z686⟩,(R u92 Z1637 92),(R u99 Z2658 99),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z7073,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1897 u5 5),(R u126 (R u121 Z2996 121) 126),Z5439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5507 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z7456,Z909,Z909⟩,(R u7 Z1986 7),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z342 7),Z5832,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1146 7),Z2249,Z3500⟩,⟨⟨Z547,Z6200,Z547,Z547⟩,Z1393,Z2487,Z3833⟩,⟨⟨(R u71 Z733 71),Z6532,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1712,Z2848,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5624 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z7728 u52 52) u116 116),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2035,Z3321⟩,⟨⟨(R u1 Z392 1),(R (R Z5872 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,(R Z2290 u106 106),Z3566⟩,⟨⟨Z587,Z6280,Z587,Z587⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),(R u121 Z2538 121),(R (R Z4774 u42 42) u106 106)⟩,⟨⟨Z777,(R (R Z6684 u52 52) u116 116),Z777,Z777⟩,(R u99 Z1802 99),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R (R Z5671 u42 42) u63 63) u106 106) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1062,(R (R Z7851 u52 52) u116 116),Z1062,Z1062⟩,(R u102 Z2071 102),Z3359⟩,⟨⟨Z446,Z6028,Z446,Z446⟩,(R u84 Z1226 84),(R u62 (R u46 Z2351 46) 62),Z3617⟩,⟨⟨Z652,Z6356,Z652,Z652⟩,(R u29 Z1565 29),(R Z2611 u118 118),(R (R Z4863 u42 42) u106 106)⟩,⟨⟨Z809,(R (R Z6861 u52 52) u116 116),Z809,Z809⟩,(R u99 Z1851 99),(R u121 Z2954 121),(R (R Z5373 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5770 u42 42) u106 106),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1108,Z2189,Z3427⟩,⟨⟨(R Z514 u3 3),Z6112,(R Z514 u3 3),(R Z514 u3 3)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2448 u127 127),Z3756⟩,⟨⟨Z695,Z6448,Z695,Z695⟩,(R u92 Z1649 92),Z2735,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z873,Z7141,Z873,Z873⟩,(R u102 Z1903 102),(R u57 Z3021 57),(R (R Z5464 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5609 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z7535,Z935,Z935⟩,(R u7 Z1997 7),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z5842 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1161 71),Z2259,Z3517⟩,⟨⟨Z555,Z6224,Z555,Z555⟩,(R u92 (R u84 Z1429 84) 92),Z2499,Z3859⟩,⟨⟨(R u71 Z742 71),Z6588,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1741,Z2854,(R (R Z5212 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5642 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z7785 u52 52) u116 116),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R Z2052 u38 38),Z3325⟩,⟨⟨(R u1 Z405 1),Z5968,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1204 u20 20),Z2295,Z3575⟩,⟨⟨(R u92 Z591 92),Z6296,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u126 Z1542 126),(R u121 Z2547 121),Z4795⟩,⟨⟨Z783,Z6700,Z783,Z783⟩,(R u99 (R Z1815 u67 67) 99),(R (R Z2925 u116 116) u118 118),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5755 u42 42) u106 106),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1074 u69 69) u93 93),Z2076,Z3376⟩,⟨⟨Z467,Z6048,Z467,Z467⟩,(R u57 Z1239 57),Z2401,Z3641⟩,⟨⟨Z657,Z6384,Z657,Z657⟩,(R (R Z1603 u93 93) u127 127),(R (R Z2634 u35 35) u52 52),(R (R (R (R Z4867 u42 42) u63 63) u106 106) u127 127)⟩,⟨⟨(R u1 Z817 1),Z6923,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1862,(R u121 Z2958 121),(R (R Z5377 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5775 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1125 u118 118),(R u99 Z2217 99),Z3445⟩,⟨⟨(R Z519 u3 3),Z6128,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u92 Z1317 92),(R Z2453 u127 127),Z3783⟩,⟨⟨(R Z703 u110 110),Z6476,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1659,Z2761,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),(R (R Z7200 u52 52) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1923 u69 69),(R u121 Z3046 121),(R (R Z5468 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21552 ok21552)
