import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810742494416699403) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 102266124582956) (lf 15503581351) (lf 15503581351)) (node (lf 1062962225558880396) (lf 134699301781512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121032761) (lf 765688907164893196) (lf 8121032761) (lf 8121032761))) (node (node (lf 352267) (lf 14362402902) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 9150539922645040398388) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1130507971215212582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 82468741365782) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 1117018061242564708) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 7896107285733515526202) (lf 105016045559963) (lf 105016045559963)) (node (lf 1603338648727339044) (lf 5903588682303826657288) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162439) (lf 8191183121224739258404) (lf 3162439) (lf 3162439))) (node (node (lf 990879889489084556) (lf 1117009263874179096) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7822338331541218279556) (lf 7896161336625625464904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943823) (lf 7231889363602151653384) (lf 16040943823) (lf 16040943823)) (node (lf 3539307) (lf 882806686732550200) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1138823) (lf 12080701492) (lf 1138823) (lf 1138823)) (node (lf 101166882275464) (lf 7896161321232462676012) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714443) (lf 1130525561656688652) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 8781478918390379118604) (lf 1810621) (lf 1810621))) (node (node (lf 112709673787525) (lf 17046683655) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959857203) (lf 12482723894) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 138000118644778) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 765696603746287642) (lf 3522845) (lf 3522845))) (node (node (lf 47830836387863) (lf 1053928081825431576) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 116561655005256) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 6493929528659879837704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 7010591501604692099110) (lf 3490125) (lf 3490125))) (node (node (lf 10625473221738958618640) (lf 1144050653250650136) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 40136939708425) (lf 9371900864724097204300) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973843120) (lf 7453340364479616499720) (lf 15973843120) (lf 15973843120)) (node (lf 3506553) (lf 882809985267433534) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106501) (lf 1116991672695062580) (lf 106501) (lf 106501)) (node (lf 8633913991695816810634) (lf 963869282075590708) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916739) (lf 1130496975293464602) (lf 14295916739) (lf 14295916739)) (node (lf 1148555359906676926) (lf 76972793921548) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1187975) (lf 1117002668079775816) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759972) (lf 17046683702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070935) (lf 138001058168888) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 7453250305681208459296) (lf 3309867) (lf 3309867))) (node (node (lf 3825410057) (lf 125351036895256) (lf 3825410057) (lf 3825410057)) (node (lf 14161633475) (lf 117661971955796) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 7453178234893030866952) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 91266445082662) (lf 3424599) (lf 3424599))) (node (node (lf 15235113123) (lf 117658213859356) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 9371927890719907987540) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 8191264170624869285896) (lf 2023635) (lf 2023635)) (node (lf 9060139032) (lf 111057654333510) (lf 9060139032) (lf 9060139032)))) (node (node (node (lf 581639) (lf 981886982677020730) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 136351522422836) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 1130494776941264932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 7010591492808599076886) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 1053958870097805396) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 1053967664244621366) (lf 1515577) (lf 1515577)) (node (lf 6778806339) (lf 138003608223814) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 999887085186564128) (lf 3424567) (lf 3424567))) (node (node (lf 981870491076804746) (lf 17046683672) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111478853827) (lf 136354072559706) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906726117) (lf 7453223270889304653832) (lf 15906726117) (lf 15906726117)) (node (lf 3457381) (lf 909820590197129258) (lf 3457381) (lf 3457381))) (node (node (lf 15369347237) (lf 8043744272225569259548) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 9372063002007264231514) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 720652910891106316) (lf 8121147479) (lf 8121147479)) (lf 125351036649483)))) (node (node (node (node (lf 155659) (lf 11543085067) (lf 155659) (lf 155659)) (node (lf 11208532105) (lf 117659287601196) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 1130525561388253192) (lf 1695823) (lf 1695823)) (node (lf 2089211) (lf 765688909446594572) (lf 2089211) (lf 2089211))) (node (node (lf 1400971) (lf 15301640199) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 9150548929844295155764) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 1130514568285077542) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 8781559988681230073878) (lf 3211543) (lf 3211543))) (node (node (lf 945853788618670227) (lf 1117019160754192486) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227824150620029098) (lf 8633977048683239768122) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 125909316706469) (lf 6493884492663606050824) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 882795691616272420) (lf 3293511) (lf 3293511))) (node (node (lf 990895282853224588) (lf 1035945568885194776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8412670172896167501956) (lf 8634031099575349706824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911023) (lf 765686710423339016) (lf 16040911023) (lf 16040911023)) (node (lf 3359091) (lf 909828284765225016) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 900818886352863243) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 8412679162496524402732) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396576851988690042896) (lf 1130494776001740822) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735135) (lf 882782497476739084) (lf 8523735135) (lf 8523735135))) (node (node (lf 112711552966797) (lf 918844284206678088) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959840787) (lf 1035930175722176566) (lf 3959840787) (lf 3959840787)) (node (lf 1810637) (lf 1130514568956166192) (lf 1810637) (lf 1810637)) (node (lf 3277089) (lf 828746999200677914) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279781031942) (lf 1053936877918584856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819316910) (lf 126457259802696) (lf 12819316910) (lf 12819316910)) (node (lf 135255904018658) (lf 7453160220494521352200) (lf 135255904018658) (lf 135255904018658)) (node (lf 3244369) (lf 828753596270444582) (lf 3244369) (lf 3244369))) (node (node (lf 10805805200) (lf 7822230220953321111580) (lf 10805805200) (lf 10805805200)) (node (lf 57729796874309) (lf 8486529206778466173004) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 882780298453483528) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 104460584534078) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 1105974) (lf 565253) (lf 565253)) (node (lf 26941055131685) (lf 1144013269854765108) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1130514567479771162) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 8191048005539336503318) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 963882479772155980) (lf 1695883) (lf 1695883)) (node (lf 1098981675520925860) (lf 1053952271081603126) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 17114587351) (lf 138001460625470) (lf 17114587351) (lf 17114587351)) (node (lf 3522861) (lf 7231979448788838760480) (lf 3522861) (lf 3522861))) (node (node (lf 50029725442067) (lf 981886979388424216) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530236715075) (lf 128657088397396) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630361895557480490) (lf 6125039683181291503624) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3440987) (lf 828755794622611498) (lf 3440987) (lf 3440987))) (node (node (lf 55528894275619) (lf 128653330300956) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 9150621005030519259220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 999873891047030792) (lf 2056371) (lf 2056371)) (node (lf 196619) (lf 122052770775110) (lf 196619) (lf 196619)))) (node (node (node (lf 1122313) (lf 1116994971498381370) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 8633977045384704884788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553951382) (lf 1103489671851704356) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 8781478923887937257494) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 1035945571099918422) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119897) (lf 1144050653250650166) (lf 66524279119897) (lf 66524279119897)) (node (lf 15772459235) (lf 138002265931850) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 765702101304426532) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 1026930672914726936) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 136354743648356) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941709) (lf 6272640657369000624136) (lf 1941709) (lf 1941709)) (node (lf 3408231) (lf 882802288686039088) (lf 3408231) (lf 3408231))) (node (node (lf 125906229502117) (lf 9371981903129110954012) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 9150639028225121796196) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 6789140486433576091660) (lf 8523800631) (lf 8523800631)) (lf 128652189450264)))) (node (node (node (node (lf 548883) (lf 954857684640038923) (lf 548883) (lf 548883)) (node (lf 12416589989) (lf 128654404042796) (lf 12416589989) (lf 12416589989)) (node (lf 7449747535) (lf 1130488178260787212) (lf 7449747535) (lf 7449747535)) (node (lf 2056429) (lf 7453277316283856453644) (lf 2056429) (lf 2056429))) (node (node (lf 42334217707533) (lf 15436144742) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 9371927873127721943092) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 1130534359494672422) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 7010483408616565243930) (lf 3326231) (lf 3326231))) (node (node (lf 3557007385) (lf 10469212184) (lf 3557007385) (lf 3557007385)) (node (lf 9224227823600260169882) (lf 9150539925943575281722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074083391570215076) (lf 630578719991365640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490121) (lf 8781532974780047196196) (lf 3490121) (lf 3490121))) (node (node (lf 6375612447) (lf 1117012562409111576) (lf 6375612447) (lf 6375612447)) (node (lf 56630687948871) (lf 8486529204579442917448) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411994831) (lf 792708306576998408) (lf 131407411994831) (lf 131407411994831)) (node (lf 3506547) (lf 909828285167910968) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597587) (lf 954862086377865268) (lf 1597587) (lf 1597587)) (node (lf 10994736881380184383498) (lf 9371927868729675431980) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1728595) (lf 1130507970141470742) (lf 1728595) (lf 1728595)) (node (lf 14093884494345342271550) (lf 882782499758440460) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7527046286980976582794) (lf 1026930675263766600) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 13690830902) (lf 12550824099) (lf 12550824099)) (node (lf 14832738461) (lf 1130507972423172152) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 882790194729222170) (lf 3162407) (lf 3162407))) (node (node (lf 2214797335) (lf 963869282075574296) (lf 2214797335) (lf 2214797335)) (node (lf 139650796044462) (lf 116561923440716) (lf 139650796044462) (lf 139650796044462)) (node (lf 135255904018598) (lf 8781325793804024987656) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375445) (lf 7231979452087373643814) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 9371756723147742019612) (lf 2886000675) (lf 2886000675)) (node (lf 12101532530700077023300) (lf 9371981929517390020684) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1666396739890462770) (lf 882780300735184904) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1105931) (lf 999906875724578884) (lf 1105931) (lf 1105931)))) (node (node (node (lf 13221568645) (lf 126453166161974) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 109963242962996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933445) (lf 1130493677161185312) (lf 5704933445) (lf 5704933445)) (node (lf 3293443) (lf 720658410730946582) (lf 3293443) (lf 3293443))) (node (node (lf 927837190414745734) (lf 1026932874555457612) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 34638441930775) (lf 1117004865827602486) (lf 34638441930775) (lf 34638441930775)) (node (lf 1144036915530088654) (lf 134703328313412) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3375413) (lf 882793493264105504) (lf 3375413) (lf 3375413))) (node (node (lf 85231410240267290920763402) (lf 13690830872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 125358687682646) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411962027) (lf 720650712538939400) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244383) (lf 7231979454286396899370) (lf 3244383) (lf 3244383))) (node (node (lf 10773132750418740527108) (lf 8412616103305648078876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410282221763) (lf 9372062998708729348180) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 6125012663782550487052) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112159246352408) (lf 122052770775120) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 9740205138888510980100) (lf 13422911560) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 8633995059783214399540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2040023) (lf 137999715794980) (lf 2040023) (lf 2040023)) (node (lf 3244301) (lf 855766397941694486) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 1035947770123173978) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 138003608223824) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 792723699068698660) (lf 3522875) (lf 3522875))) (node (node (lf 2214830093) (lf 1026932871938015256) (lf 2214830093) (lf 2214830093)) (node (lf 125908377215173) (lf 139653412798566) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906480301) (lf 747672309632122888) (lf 15906480301) (lf 15906480301)) (node (lf 3539303) (lf 96764003139632) (lf 3539303) (lf 3539303))) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 1130485978969063432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114800375) (lf 7453223273088327909388) (lf 17114800375) (lf 17114800375)) (lf 774704907143184412)))) (node (node (node (node (lf 1138821) (lf 1053936880133685292) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 8412616112101741101100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989319) (lf 1130507969470382092) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 828739301948194828) (lf 2007261) (lf 2007261))) (node (node (lf 81000833945388945089052676) (lf 15704612970) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 9150620987438333214772) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029609626) (lf 1130514568553513002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 738675005982015514) (lf 3277083) (lf 3277083))) (node (node (lf 10182836931263069306884) (lf 963856087935844376) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12685058221) (lf 9150611983537613340730) (lf 12685058221) (lf 12685058221)) (node (lf 61029942616135) (lf 5903633718300100444168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375437) (lf 999889284209819684) (lf 3375437) (lf 3375437))) (node (node (lf 4228112407) (lf 1053968763756265496) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 9371981927318366765128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452495) (lf 828737103596027912) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408249) (lf 101162049732664) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 1035926879402246196) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 9372062976718496792620) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 1130525562327777302) (lf 6107619411) (lf 6107619411)) (node (lf 140203773386943) (lf 909804095912099852) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 253963) (lf 1053952273028038728) (lf 253963) (lf 253963)) (node (lf 3825639461) (lf 15301640246) (lf 3825639461) (lf 3825639461)) (node (lf 12913148743045081579550) (lf 134702523088952) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 84669375234074) (lf 3309863) (lf 3309863))) (node (node (lf 31338296188951) (lf 1116991671687872536) (lf 31338296188951) (lf 31338296188951)) (node (lf 5033746499) (lf 126457528238156) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 6272586614173472079880) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 909818389160575014) (lf 3490133) (lf 3490133))) (node (node (lf 11476983971) (lf 102265050841116) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8634040113371674230868) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 999873890375745544) (lf 2007251) (lf 2007251)) (node (lf 94567060045848) (lf 999906875724660804) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1105927) (lf 12483387450) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 119858847760436) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098999269653364932) (lf 1130514567882424352) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3449251) (lf 6789149499130388987926) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1144030862041055286) (lf 34638307581975) (lf 34638307581975)) (node (lf 14899970208) (lf 1130534361507938372) (lf 14899970208) (lf 14899970208)) (node (lf 3506485) (lf 999887084515278880) (lf 3506485) (lf 3506485))) (node (node (lf 120407060603027) (lf 15301640216) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 139652339056726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023324234498218) (lf 6272631650169745866760) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3514795) (lf 909820588183830570) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 8634103167064992415834) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007221) (lf 7453178237092054122508) (lf 2007221) (lf 2007221)) (lf 117656804573208))) (node (node (node (lf 900799099506311300) (lf 14227767303) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 8043735278220454035508) (lf 12819243183) (lf 12819243183)) (node (lf 16711852233) (lf 1130534359360454692) (lf 16711852233) (lf 16711852233)) (node (lf 3211535) (lf 7453367393773962166294) (lf 3211535) (lf 3211535))) (node (node (lf 188435) (lf 1144034161180262490) (lf 188435) (lf 188435)) (node (lf 1414164371814563866) (lf 128655343566906) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 134706147213416) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 7231952429390097743908) (lf 3178821) (lf 3178821))) (node (node (lf 103914386186381) (lf 981901273039798296) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747289221) (lf 8043699260418551283784) (lf 117111747289221) (lf 117111747289221)) (node (lf 1648378493627318350) (lf 747672311913824264) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3391851) (lf 7453340390867895566392) (lf 3391851) (lf 3391851))) (node (node (lf 1324114369164140550) (lf 9150395803058917769260) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 130305886871693) (lf 1130496974085505032) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114783959) (lf 7453232280287582666764) (lf 17114783959) (lf 17114783959)) (lf 10470121500))))) (node (node (node (node (node (lf 155653) (lf 94567328563244) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 109962706092076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 137997836664840) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1693419988264484920) (lf 7453250294686092181516) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 614411) (lf 14630838362) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 9371900851529957670964) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275530) (lf 1130511269750145062) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 999881586957139990) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 1144039658134208523) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 8043681238323460374586) (lf 105015911276715) (lf 105015911276715)) (node (lf 13134550210374361710628) (lf 6051162634893771505672) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211591) (lf 8781478931584518651940) (lf 3211591) (lf 3211591))) (node (node (lf 990895282853224602) (lf 1144030862041055256) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8412634141899923931268) (lf 8043735289215570313288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943791) (lf 765686708141637640) (lf 16040943791) (lf 16040943791)) (node (lf 3285391) (lf 7453367412465659838520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 12080021515) (lf 1204359) (lf 1204359)) (node (lf 101166882259080) (lf 9150539918246993887276) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040845519) (lf 134699570495500) (lf 16040845519) (lf 16040845519)) (node (lf 1126034063100707004) (lf 7231979437793722482700) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 112710479126669) (lf 17046757502) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873587) (lf 918836583665713206) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 1130534359763107882) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 7453250302382673575962) (lf 3178785) (lf 3178785))) (node (node (lf 47832447000599) (lf 1116978477548142616) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 117661166649416) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 6789077433839769534472) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539277) (lf 7231952430489609371686) (lf 3539277) (lf 3539277))) (node (node (lf 10625473221738958618640) (lf 94568469331996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729796874311) (lf 8043744298613848326220) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973843120) (lf 855758701360300040) (lf 15973843120) (lf 15973843120)) (node (lf 3539321) (lf 882809985938522174) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 1116991672963498036) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 981883680853508148) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 1130504671874973722) (lf 14295916691) (lf 14295916691)) (node (lf 1040505) (lf 999876090070286348) (lf 1040505) (lf 1040505))) (node (node (lf 1433745) (lf 1144024265575612488) (lf 1433745) (lf 1433745)) (node (lf 1098981675520925874) (lf 918844280247222326) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070927) (lf 1130511271360757822) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 7010591498306157215776) (lf 3375405) (lf 3375405))) (node (node (lf 10330428900450345598984) (lf 126450682740760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15235375299) (lf 119860995244116) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 693629114774667272) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 6789194546121779052586) (lf 3490135) (lf 3490135))) (node (node (lf 8338730055520019054755) (lf 119857237147676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 8486529211176512684116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 909801898499457032) (lf 2023603) (lf 2023603)) (node (lf 102258473893899) (lf 1071967769371164742) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 1122439) (lf 1026922976333217803) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 139650057355316) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104419007622332438) (lf 1130496975964553252) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 7453313350578433622038) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 1053958868151468043) (lf 3288604689) (lf 3288604689)) (node (lf 31339772813337) (lf 1053968763756265526) (lf 31339772813337) (lf 31339772813337)) (node (lf 7181492323) (lf 16845176902) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 6789149506826970382372) (lf 3522871) (lf 3522871))) (node (node (lf 981886983818403978) (lf 918844280247222296) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 125907571876035) (lf 139652607492186) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906726093) (lf 738665111048454152) (lf 15906726093) (lf 15906726093)) (node (lf 3506533) (lf 7010591507102250238000) (lf 3506533) (lf 3506533))) (node (node (lf 12148056197) (lf 9371909845535072895004) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 8634112179761805312100) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 7453205258689818394636) (lf 8121147447) (lf 8121147447)) (lf 125353654517784)))) (node (node (node (node (lf 286731) (lf 11543863340) (lf 286731) (lf 286731)) (node (lf 12416589991) (lf 119858310889516) (lf 12416589991) (lf 12416589991)) (node (lf 5436465227) (lf 137997836943368) (lf 5436465227) (lf 5436465227)) (node (lf 2056427) (lf 8781415867995595816972) (lf 2056427) (lf 2056427))) (node (node (lf 1663115) (lf 15301927012) (lf 1663115) (lf 1663115)) (node (lf 167129056116752) (lf 9371909858729212428340) (lf 167129056116752) (lf 167129056116752)) (node (lf 121510733373595) (lf 137999850012710) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 82470352060438) (lf 3227927) (lf 3227927))) (node (node (lf 1946361875) (lf 1144040758518464614) (lf 1946361875) (lf 1946361875)) (node (lf 9224227824150620029082) (lf 9150485882748046737466) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820260036) (lf 7010393326728413020168) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 882795692287361060) (lf 3342663) (lf 3342663))) (node (node (lf 2214846491) (lf 1053959967663112216) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 9371900862525073948744) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114718415) (lf 8781415865796572561416) (lf 17114718415) (lf 17114718415)) (node (lf 3391859) (lf 101160439038008) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 918833285130780683) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 9150548925446248644652) (lf 58827831861283) (lf 58827831861283)) (node (lf 1513254010252525584) (lf 1130496975025029142) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8523735103) (lf 7453367388276404027404) (lf 8523735103) (lf 8523735103))) (node (node (lf 6346382602072256233604) (lf 918844284475113544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 1053944574500094006) (lf 12550840499) (lf 12550840499)) (node (lf 1810589) (lf 138000521101360) (lf 1810589) (lf 1810589)) (node (lf 3178789) (lf 828747000811290650) (lf 3178789) (lf 3178789))) (node (node (lf 10134634630) (lf 1116987273641295896) (lf 10134634630) (lf 10134634630)) (node (lf 17047216314) (lf 128656283091016) (lf 17047216314) (lf 17047216314)) (node (lf 1108016365720846502) (lf 675614716265152520) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260753) (lf 8191183122324250886182) (lf 3260753) (lf 3260753))) (node (node (lf 1335331) (lf 8043591149838238384156) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 8634103159368411021388) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 104460584615998) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630814725) (lf 442379) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 102266661453876) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 137999044706330) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 6789122477532624715798) (lf 3227907) (lf 3227907))) (node (node (lf 1433735) (lf 981896878281670732) (lf 1433735) (lf 1433735)) (node (lf 31339772796967) (lf 954875276826345526) (lf 31339772796967) (lf 31339772796967)) (node (lf 17114587343) (lf 1130525565012131902) (lf 17114587343) (lf 17114587343)) (node (lf 3178801) (lf 855771895499833376) (lf 3178801) (lf 3178801))) (node (node (lf 50031738724379) (lf 1116994970222805016) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412128323) (lf 136353669906516) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407546245291) (lf 6789122469836043321352) (lf 131407546245291) (lf 131407546245291)) (node (lf 3473755) (lf 7453313361573549899818) (lf 3473755) (lf 3473755))) (node (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 113813212455107) (lf 9371981933915436531796) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 5903633720499123699724) (lf 1859795) (lf 1859795)) (node (lf 1138712) (lf 1071978764487606342) (lf 1138712) (lf 1138712)))) (node (node (node (lf 40133852209157) (lf 13422362631) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709976289488486564) (lf 7822338320538517733428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761493) (lf 134701180829732) (lf 1761493) (lf 1761493)) (node (lf 3326217) (lf 7231979443291280621590) (lf 3326217) (lf 3326217))) (node (node (lf 10805715085) (lf 1035945571368353878) (lf 10805715085) (lf 10805715085)) (node (lf 1405154423445291032) (lf 109963645616186) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15369789635) (lf 1130525565817438282) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7453250307880231714852) (lf 3440955) (lf 3440955))) (node (node (lf 2214830107) (lf 1035937872303685656) (lf 2214830107) (lf 2214830107)) (node (lf 117111747322053) (lf 139653278580836) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941677) (lf 6789149491433807593480) (lf 1941677) (lf 1941677)) (node (lf 3424615) (lf 882802289357127728) (lf 3424615) (lf 3424615))) (node (node (lf 125905692565637) (lf 9371999917527620468764) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 9150639029324633423974) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 7010501415318493364236) (lf 7986798679) (lf 7986798679)) (lf 136348502523928)))) (node (node (node (node (lf 548899) (lf 963864887586111532) (lf 548899) (lf 548899)) (node (lf 11879620745) (lf 136350985551916) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 1130493675819008012) (lf 5302214727) (lf 5302214727)) (node (lf 2056413) (lf 792710507210866700) (lf 2056413) (lf 2056413))) (node (node (lf 42333143932933) (lf 15435874315) (lf 42333143932933) (lf 42333143932933)) (node (lf 1450159) (lf 8634103146174271488052) (lf 1450159) (lf 1450159)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 720660607472500762) (lf 3490073) (lf 3490073))) (node (node (lf 5704491033) (lf 900805692213133336) (lf 5704491033) (lf 5704491033)) (node (lf 12685107381) (lf 8486484160886587736122) (lf 12685107381) (lf 12685107381)) (node (lf 1099008066820014244) (lf 8190984947447971807240) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 90165322760228) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 1144034160575987736) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 8634103157169387765832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994799) (lf 8781442887394336833544) (lf 131407411994799) (lf 131407411994799)) (node (lf 3539315) (lf 909828286778523704) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597603) (lf 963869285364187188) (lf 1597603) (lf 1597603)) (node (lf 10994736881380117200906) (lf 8486529189186280128556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5839167571) (lf 137998776188950) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388959) (lf 909804095509413900) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7527046286980775231620) (lf 1026930672914726923) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 14227767350) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 134702523007032) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 882790196339834906) (lf 3211559) (lf 3211559))) (node (node (lf 1677910025) (lf 981883680853491736) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 117661435084876) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 5903651732698609958920) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 855775193363628070) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 10469425180) (lf 11208532131) (lf 11208532131)) (node (lf 12101532526851584983048) (lf 9150639015030982262860) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2023669) (lf 8781532959386884407304) (lf 2023669) (lf 2023669)) (node (lf 117656804573195) (lf 107759119417412) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 11074117765) (lf 136348770959414) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 112162266251316) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 186922681647172) (lf 1130496975696117792) (lf 186922681647172) (lf 186922681647172)) (node (lf 3318163) (lf 6789140491931134230550) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 1035940073541779532) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 981901273039798326) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 138001863196740) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 882793494874718240) (lf 3391797) (lf 3391797))) (node (node (lf 85232590831888008332066826) (lf 14227767320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 126458199326806) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411765419) (lf 720650714149552136) (lf 131407411765419) (lf 131407411765419)) (node (lf 3277151) (lf 7453340383171314171946) (lf 3277151) (lf 3277151))) (node (node (lf 10773348923200854310916) (lf 8486403079600620503068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314784459) (lf 9150566962934502342742) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040053) (lf 6272586616372495335436) (lf 2040053) (lf 2040053)) (lf 112159514787864))) (node (node (node (lf 9740205143287027277830) (lf 13691314252) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709976289488437388) (lf 9150503893848021368884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711868617) (lf 1103503965503078436) (lf 16711868617) (lf 16711868617)) (node (lf 3260685) (lf 8191210135125922136086) (lf 3260685) (lf 3260685))) (node (node (lf 11879587985) (lf 1035947770391609434) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 119859250413626) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442819) (lf 16845176912) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 7453277329477995986980) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305635340) (lf 1035940071326973976) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111478853765) (lf 136355146301546) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 7453232278088559411208) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 96764003221552) (lf 3178857) (lf 3178857))) (node (node (lf 56628540137507) (lf 7527082324569524437036) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886871749) (lf 1130488177992351752) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 8191093036038052151308) (lf 16712130791) (lf 16712130791)) (lf 810733704162213916)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 101166882275492) (lf 8486403088396713525292) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731143) (lf 137998105100300) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 7453313345080875483148) (lf 2007229) (lf 2007229))) (node (node (lf 81000834017446539126980612) (lf 16644104312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450129) (lf 9150639001836842729524) (lf 1450129) (lf 1450129)) (node (lf 9224362949183415074970) (lf 138000118448170) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326235) (lf 6789149501329412243482) (lf 3326235) (lf 3326235))) (node (node (lf 10182981046451145162756) (lf 981870486713761816) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12685058205) (lf 8634112156672061128762) (lf 12685058205) (lf 12685058205)) (node (lf 61029942616103) (lf 6051207670890045292552) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 6789167522324991524902) (lf 3391821) (lf 3391821))) (node (node (lf 6375596055) (lf 1117019159478976536) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 7896161338824648720460) (lf 1646665) (lf 1646665)) (node (lf 9372022478413690945710) (lf 828737105206640648) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3424633) (lf 999900279326097464) (lf 3424633) (lf 3424633)))) (node (node (node (lf 73733) (lf 1053941277911760948) (lf 73733) (lf 73733)) (node (lf 129205167038635) (lf 12080037940) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839151171) (lf 1130534358420930582) (lf 5839151171) (lf 5839151171)) (node (lf 1148555360443678942) (lf 8191264172823892541452) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 647179) (lf 1053952271081603083) (lf 647179) (lf 647179)) (node (lf 1387139475112869924) (lf 15435874358) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12913288357382577569822) (lf 138001057972280) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162411) (lf 84669375315994) (lf 3162411) (lf 3162411))) (node (node (lf 31337759301641) (lf 1144013269854748696) (lf 31337759301641) (lf 31337759301641)) (node (lf 13624713411) (lf 128656551526476) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 6493947543058389352456) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 91264834388006) (lf 3539285) (lf 3539285))) (node (node (lf 12013854883) (lf 109961632350236) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 9150548947436481200212) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 74773770584072) (lf 2007219) (lf 2007219)) (node (lf 94560952975371) (lf 107759119499332) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 73735) (lf 900822189384204346) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 125356405981236) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 137999447359520) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 747680006213517334) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 1026937272333533268) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 981902372551442486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859683) (lf 138002265882694) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 87967910117408) (lf 3522869) (lf 3522869))) (node (node (lf 120409073885339) (lf 15435874328) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681079912863791333380) (lf 125358956118106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023324234301610) (lf 6493992579054663139336) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375461) (lf 93463857643562) (lf 3375461) (lf 3375461))) (node (node (lf 125906229436579) (lf 8486457122796149047324) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634004080183119200394) (lf 8634112174264247173210) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 8781343810401557757964) (lf 2023543) (lf 2023543)) (lf 117653515730955))) (node (node (node (lf 1138699) (lf 14228185172) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 8412670159695316156468) (lf 16040468655) (lf 16040468655)) (node (lf 2040009) (lf 1130496976098770982) (lf 2040009) (lf 2040009)) (node (lf 3244303) (lf 882787995705966614) (lf 3244303) (lf 3244303))) (node (node (lf 221203) (lf 1144034161448697946) (lf 221203) (lf 221203)) (node (lf 1414162721943142426) (lf 136351925076026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139264581) (lf 138004682096744) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195205) (lf 828752496087728164) (lf 3195205) (lf 3195205))) (node (node (lf 103914654638221) (lf 1026937269984591896) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907840311429) (lf 8486421118188385828936) (lf 125907840311429) (lf 125907840311429)) (node (lf 1648386740300070990) (lf 8781397851398063046664) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3441003) (lf 855785089639366712) (lf 3441003) (lf 3441003))) (node (node (lf 10847144912192639614982) (lf 11543167020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 1103483072902791176) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 6789167508031340363788) (lf 16577781975) (lf 16577781975)) (lf 954848892238331932))))) (node (node (node (node (node (lf 286725) (lf 837764092583575563) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 112161729380396) (lf 11879637157) (lf 11879637157)) (node (lf 8707854107422429315212) (lf 1130514566271811592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130745) (lf 765688907835981836) (lf 16712130745) (lf 16712130745))) (node (node (lf 1155211) (lf 14630469643) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8043744285419708792884) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275482) (lf 134701315047462) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 82470351978518) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 1053968765702455398) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 8412616119798322495546) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603336999258325028) (lf 6124949611188743929864) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 7231979450987862016036) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615939724) (lf 981902372551442456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670170696942895236) (lf 8412670170690432434248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718439) (lf 7453250292487068925960) (lf 17114718439) (lf 17114718439)) (node (lf 3309935) (lf 882806687403638840) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 12080734260) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 9371900847131911159852) (lf 1400875) (lf 1400875)) (node (lf 130856783569098) (lf 1130534357749841932) (lf 130856783569098) (lf 130856783569098)) (node (lf 2089087) (lf 7453340366678639755276) (lf 2089087) (lf 2089087))) (node (node (lf 112711552868493) (lf 17046683659) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691405347) (lf 963872580610506806) (lf 3691405347) (lf 3691405347)) (node (lf 14832853149) (lf 1130507971886301232) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 765696604417376282) (lf 3211553) (lf 3211553))) (node (node (lf 84022336846697872777953286) (lf 1144000075715018776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719070832541726) (lf 119860189937736) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 108203214755541699262988326) (lf 7010438362724686807048) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178833) (lf 828753595599355942) (lf 3178833) (lf 3178833))) (node (node (lf 1297054836638023696) (lf 9371720694350722990108) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 44535120453641) (lf 9150566957436944203852) (lf 44535120453641) (lf 44535120453641)) (node (lf 1949872) (lf 855758702970912776) (lf 1949872) (lf 1949872)) (node (lf 3187075) (lf 882809987549134910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 1144013270459334708) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1053941275965177908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 1130507970409906202) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 7010456384819777716246) (lf 3162371) (lf 3162371))) (node (node (lf 1695889) (lf 954875280248963148) (lf 1695889) (lf 1695889)) (node (lf 1098979476296319140) (lf 954873077803057206) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 17114587355) (lf 138001460543550) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 828750297064472608) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 136347495350296) (lf 1269787) (lf 1269787)) (node (lf 1017928978064244931) (lf 125358553464916) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1630363545429098570) (lf 8191047997842755108872) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359067) (lf 792726997603581994) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 999873890375827464) (lf 2056419) (lf 2056419)) (node (lf 196615) (lf 122052099571782) (lf 196615) (lf 196615)))) (node (node (node (lf 1237127) (lf 1035930178205564986) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 7527172400960118521908) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248573974) (lf 1103483074781839396) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227913) (lf 828744800177422358) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 1117009264881107028) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136309) (lf 1144040757645852726) (lf 66524279136309) (lf 66524279136309)) (node (lf 7181459523) (lf 134706147213382) (lf 7181459523) (lf 7181459523)) (node (lf 3178809) (lf 7010510435711887654948) (lf 3178809) (lf 3178809))) (node (node (lf 8043618171440365453450) (lf 954873077803057176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747289283) (lf 126459138850916) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906726061) (lf 8191093033839028895752) (lf 15906726061) (lf 15906726061)) (node (lf 3539301) (lf 828759093157494832) (lf 3539301) (lf 3539301))) (node (node (lf 15369412773) (lf 9150611967044938924060) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921925) (lf 9150621013826612281444) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 8191075021639542636556) (lf 8523800679) (lf 8523800679)) (lf 126452897726488)))) (node (node (node (node (lf 548875) (lf 900814488306286603) (lf 548875) (lf 548875)) (node (lf 11879637129) (lf 125355869110316) (lf 11879637129) (lf 11879637129)) (node (lf 5436465223) (lf 1130534357481406472) (lf 5436465223) (lf 5436465223)) (node (lf 2056411) (lf 6789194529629104635916) (lf 2056411) (lf 2056411))) (node (node (lf 1155085) (lf 15301640203) (lf 1155085) (lf 1155085)) (node (lf 167129056116752) (lf 8634058110177997701172) (lf 167129056116752) (lf 167129056116752)) (node (lf 122610245066955) (lf 1130525563401519142) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 999881587628425238) (lf 3277079) (lf 3277079))) (node (node (lf 3556974611) (lf 1117021359509012586) (lf 3556974611) (lf 3556974611)) (node (lf 9224227824150619963546) (lf 8043699252721969889338) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099008066820260004) (lf 630578719320277000) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408201) (lf 8191237164420267802660) (lf 3408201) (lf 3408201))) (node (node (lf 2214846487) (lf 1117010363385823256) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 8412679177889687191624) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718383) (lf 792708305905909768) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 101162049650744) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 918833289358835764) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 8486484153190006341676) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1513254010252492816) (lf 1103483073842315286) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523604031) (lf 882782498147827724) (lf 8523604031) (lf 8523604031))) (node (node (lf 7526974222789667537028) (lf 963880280480464968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 1144016568389681206) (lf 12148170915) (lf 12148170915)) (node (lf 14832804045) (lf 1130525564072607792) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 8191210137324945391642) (lf 3227941) (lf 3227941))) (node (node (lf 117657878806662) (lf 1144008871808172056) (lf 117657878806662) (lf 117657878806662)) (node (lf 139650796044462) (lf 136352864600136) (lf 139650796044462) (lf 139650796044462)) (node (lf 130857387704486) (lf 8191029983444245594120) (lf 130857387704486) (lf 130857387704486)) (node (lf 3293521) (lf 828753597881057318) (lf 3293521) (lf 3293521))) (node (node (lf 2617548835) (lf 8412526031313100505116) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 9150611993433217990732) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 882780299124572168) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 909834881834991684) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 1138742) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 8043618184630142189620) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1130525562596212762) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 7010483406417541988374) (lf 3252619) (lf 3252619))) (node (node (lf 1695879) (lf 1026932874287022156) (lf 1695879) (lf 1695879)) (node (lf 31339772796951) (lf 963882476215304246) (lf 31339772796951) (lf 31339772796951)) (node (lf 140202699612375) (lf 138001460822078) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244337) (lf 855771897110446112) (lf 3244337) (lf 3244337))) (node (node (lf 50031738740763) (lf 1144016568389681176) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150531) (lf 139652204838996) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307900137643) (lf 720650711867850760) (lf 130307900137643) (lf 130307900137643)) (node (lf 3490139) (lf 828755796904312874) (lf 3490139) (lf 3490139))) (node (node (lf 55528357404677) (lf 139648446742556) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410416455883) (lf 9150639019429028773972) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 675616914617319436) (lf 1859763) (lf 1859763)) (node (lf 109960223064088) (lf 111057654382666) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 9739988966106397196292) (lf 13422878792) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707655931444491223180) (lf 7896125296833490157620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711868629) (lf 137999715713060) (lf 16711868629) (lf 16711868629)) (node (lf 3178765) (lf 855766397270605846) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 1117010364392734806) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 112162668904506) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 138002266128458) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 765702103586127908) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236557) (lf 1053952271081603096) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 128658296356966) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676941) (lf 7010510420318724866056) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 882802290967740464) (lf 3457383) (lf 3457383))) (node (node (lf 125906229436549) (lf 9372062967922403770396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920104516) (lf 9372063010803357253738) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986798647) (lf 7231862344203410636812) (lf 7986798647) (lf 7986798647)) (lf 136348770959384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922481624170540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 139649520484396) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 1130494775330652172) (lf 6375989323) (lf 6375989323)) (node (lf 2056381) (lf 7010591487311040937996) (lf 2056381) (lf 2056381))) (node (node (lf 42334217805837) (lf 15436177510) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 9150611980239078457396) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029675210) (lf 1130511270018580522) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 7453205266386399789082) (lf 3162395) (lf 3162395))) (node (node (lf 5704687641) (lf 918820090991050776) (lf 5704687641) (lf 5704687641)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 630578721601978376) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 90166933372964) (lf 3244363) (lf 3244363))) (node (node (lf 4228112411) (lf 1117018059967332376) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 9371972920119112007752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485263) (lf 7010591485112017682440) (lf 140203773485263) (lf 140203773485263)) (node (lf 3252619) (lf 8781560007372927746104) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 981883683873701940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 9150611975841031946284) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 1130514567211335702) (lf 6107603027) (lf 6107603027)) (node (lf 140204310388927) (lf 76971183226892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 139275) (lf 1026930675532202056) (lf 139275) (lf 139275)) (node (lf 837768498751226002) (lf 14362001462) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909938767) (lf 1103492971728814136) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 909811792090808346) (lf 3227943) (lf 3227943))) (node (node (lf 3825410071) (lf 1026919677798285336) (lf 3825410071) (lf 3825410071)) (node (lf 4765294659) (lf 119860458373196) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 6051225685288554807304) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 7453340380972290916390) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 900805692213346332) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 9372062994310682837068) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 909801896486158344) (lf 2056437) (lf 2056437)) (node (lf 85770966892568) (lf 909834882237677636) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 13221601413) (lf 139647037456438) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510409228) (lf 116560312827956) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916741) (lf 1103483074513403936) (lf 14295916741) (lf 14295916741)) (node (lf 3326211) (lf 7231862349700968775702) (lf 3326211) (lf 3326211))) (node (node (lf 1140957193) (lf 1035940073810214988) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508503) (lf 1026937269984591926) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826977) (lf 138001863278660) (lf 1826977) (lf 1826977)) (node (lf 3424565) (lf 909815090625691680) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 14362001432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 128657222615126) (lf 55531042086981) (lf 55531042086981)) (node (lf 129207851638955) (lf 8781370829800298774536) (lf 129207851638955) (lf 129207851638955)) (node (lf 3318163) (lf 7453367404769078444074) (lf 3318163) (lf 3318163))) (node (node (lf 12148056227) (lf 9371864809538799108124) (lf 12148056227) (lf 12148056227)) (node (lf 129207314800843) (lf 8634103164865969160278) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007269) (lf 7010456379322219577356) (lf 2007269) (lf 2007269)) (lf 116557292929048))) (node (node (node (lf 9731907717) (lf 13690830859) (lf 9731907717) (lf 9731907717)) (node (lf 11879702699) (lf 9371864822732938641460) (lf 11879702699) (lf 11879702699)) (node (lf 1745097) (lf 1130525563267301412) (lf 1745097) (lf 1745097)) (node (lf 3326221) (lf 855766399552307222) (lf 3326221) (lf 3326221))) (node (node (lf 792721505079361672) (lf 1117012563415990362) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1414164371814629418) (lf 125356808634426) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442787) (lf 138004682096720) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 792723701350400036) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1117004865827602456) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571875973) (lf 139653681234026) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324327) (lf 747672310303211528) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342697) (lf 7231979461982978293816) (lf 3342697) (lf 3342697))) (node (node (lf 1324087979878400006) (lf 7822230229749414133804) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 112713566560397) (lf 1130491476527284232) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 738667311682322444) (lf 16712130775) (lf 16712130775)) (lf 10470088732)))) (node (node (node (node (lf 1335429) (lf 1144008871808172043) (lf 1335429) (lf 1335429)) (node (lf 96768164659336) (lf 7822338316140471222316) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 1130514566540247052) (lf 7449862223) (lf 7449862223)) (node (lf 1941725) (lf 828739302619283468) (lf 1941725) (lf 1941725))) (node (node (lf 81000834017453136196747268) (lf 16643981323) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 9371999930721760002100) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1130525563669954602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 6494019610548032061466) (lf 3440925) (lf 3440925))) (node (node (lf 30238247673875) (lf 1026906483658555416) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992669) (lf 9371999934020294885434) (lf 12684992669) (lf 12684992669)) (node (lf 57731273252903) (lf 6124994647185017716744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 7453250308979743342630) (lf 3440973) (lf 3440973))) (node (node (lf 6375858207) (lf 1117021358502264856) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 8486457149184428113996) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960177) (lf 7231979435594699227144) (lf 16040960177) (lf 16040960177)) (node (lf 3449251) (lf 8781650079365475319864) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 1053941275965161483) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 918833285130797108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151123) (lf 1130491477735243802) (lf 5839151123) (lf 5839151123)) (node (lf 1148555360443678910) (lf 909804097522712588) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 9961593097067841011718) (lf 1053952273296474184) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 103915996995749) (lf 15704342582) (lf 103915996995749) (lf 103915996995749)) (node (lf 12913288357382309134366) (lf 1130525564609478712) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195179) (lf 6789140497428692369440) (lf 3195179) (lf 3195179))) (node (node (lf 2214797321) (lf 442392) (lf 2214797321) (lf 2214797321)) (node (lf 14161584323) (lf 136353133035596) (lf 14161584323) (lf 14161584323)) (node (lf 13282196222757368004680) (lf 7231817306008113594376) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359063) (lf 91266445000742) (lf 3359063) (lf 3359063))) (node (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 8412697198885266473044) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 1071931485487415304) (lf 2056439) (lf 2056439)) (node (lf 94567328481304) (lf 999906876395864132) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 188423) (lf 918836587893719098) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 126455917625396) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 1130525562998865952) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 7453232285785140805654) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 1026937269984591883) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855638) (lf 1035945568885194806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6913040483) (lf 16442327110) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 909815092638990368) (lf 3359031) (lf 3359031))) (node (node (lf 120409073868947) (lf 15704342552) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115941660810297348) (lf 126458467762266) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224435015574619766954) (lf 6789140484234552836104) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3391845) (lf 93465468256298) (lf 3391845) (lf 3391845))) (node (node (lf 12148121765) (lf 8634031075386093895708) (lf 12148121765) (lf 12148121765)) (node (lf 8634058124478226456714) (lf 9371981937213971415130) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523817079) (lf 6272613637970259607564) (lf 8523817079) (lf 8523817079)) (lf 119855827861528))) (node (node (node (lf 106507) (lf 14227767307) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8486457135990288580660) (lf 11745452199) (lf 11745452199)) (node (lf 136353804878024) (lf 1103483074916057126) (lf 136353804878024) (lf 136353804878024)) (node (lf 3260687) (lf 882787997316579350) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 1053967666190827620) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559987) (lf 139650460008506) (lf 105016045559987) (lf 105016045559987)) (node (lf 57731139018789) (lf 5534653800828964536328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 7453313358275015016484) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682637) (lf 1035944469373550616) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182341) (lf 8633995070778330677320) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943847) (lf 6494019600652427411464) (lf 16040943847) (lf 16040943847)) (node (lf 3457387) (lf 8191210153817619808312) (lf 3457387) (lf 3457387))) (node (node (lf 11745419427) (lf 1116987273641377836) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472097464516) (lf 1130504670667014152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1144050661371723990) (lf 7010528436916257636364) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 1035913685262712860))))) (node (node (node (node (node (lf 548869) (lf 11543830572) (lf 548869) (lf 548869)) (node (lf 12416508069) (lf 116559775957036) (lf 12416508069) (lf 12416508069)) (node (lf 1062970472097415308) (lf 137997836746760) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905708437688) (lf 8191120057635816423436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269899) (lf 14630871130) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 8634040095779488186420) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224209946) (lf 137999849930790) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 909809595080851478) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 1053968765970890854) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 8486403096093294919738) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727093284) (lf 6272523563778688778248) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260743) (lf 855774093852000292) (lf 3260743) (lf 3260743))) (node (node (lf 990895282651873420) (lf 1026938369496236056) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670172895966150788) (lf 8486457146985404858440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911055) (lf 8191120055436793167880) (lf 16040911055) (lf 16040911055)) (node (lf 3482023) (lf 882806689014251576) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 900818890580885556) (lf 1597575) (lf 1597575)) (node (lf 58826892337187) (lf 8043744281021662281772) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396576851988690042896) (lf 1130488178931875862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800639) (lf 855760901994168332) (lf 8523800639) (lf 8523800639))) (node (node (lf 95118293049477) (lf 17046790270) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405331) (lf 981886979388424246) (lf 3691405331) (lf 3691405331)) (node (lf 1810645) (lf 138000521019440) (lf 1810645) (lf 1810645)) (node (lf 3244321) (lf 7010591495007622332442) (lf 3244321) (lf 3244321))) (node (node (lf 84023517438318590189256710) (lf 11543085080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551866543) (lf 125357748158536) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 675614715594063880) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211601) (lf 7453313359374526644262) (lf 3211601) (lf 3211601))) (node (node (lf 10805813393) (lf 98966515908636) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 9371927886321861476428) (lf 57729259986953) (lf 57729259986953)) (node (lf 1933488) (lf 8781505937789120135176) (lf 1933488) (lf 1933488)) (node (lf 3219847) (lf 104458973921342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 303109) (lf 442375) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 1116991671687888948) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 137999044624410) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 693636810684973078) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 963882479503720524) (lf 1433739) (lf 1433739)) (node (lf 1098981675319574692) (lf 1035937872303685686) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038159) (lf 1130514569895690302) (lf 14967038159) (lf 14967038159)) (node (lf 3506477) (lf 828750297735561248) (lf 3506477) (lf 3506477))) (node (node (lf 32437673631771) (lf 12482723864) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 126458065109076) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 693629116385280008) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391835) (lf 792726999885283370) (lf 3391835) (lf 3391835))) (node (node (lf 55528357404707) (lf 126454307012636) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291233317385855918090) (lf 9371972926716181774420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 74773770665992) (lf 2056403) (lf 2056403)) (node (lf 1105944) (lf 6979977286) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1368199) (lf 1053944576715079738) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 7822320306140008218676) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967038103) (lf 1130507971080994852) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 828744801788035094) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 1026938371845161046) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136281) (lf 1117021358502264886) (lf 66524279136281) (lf 66524279136281)) (node (lf 15504023779) (lf 138004682096710) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 6789167521225479897124) (lf 3359035) (lf 3359035))) (node (node (lf 981886983751221386) (lf 981894675969933336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840311491) (lf 128658162139236) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941733) (lf 8781388844198808289288) (lf 1941733) (lf 1941733)) (node (lf 3359079) (lf 8781478938181588418608) (lf 3359079) (lf 3359079))) (node (node (lf 15369281669) (lf 9371972895929856196636) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 9371981942711529554020) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800663) (lf 6272631652368769122316) (lf 8523800663) (lf 8523800663)) (lf 126453166161944)))) (node (node (node (node (lf 286739) (lf 918828887084204043) (lf 286739) (lf 286739)) (node (lf 12416508041) (lf 126455380754476) (lf 12416508041) (lf 12416508041)) (node (lf 6376005711) (lf 1130485979237498892) (lf 6376005711) (lf 6376005711)) (node (lf 2056379) (lf 792710504929165324) (lf 2056379) (lf 2056379))) (node (node (lf 42333143965709) (lf 15301959780) (lf 42333143965709) (lf 42333143965709)) (node (lf 20401496080) (lf 9150566944242804670516) (lf 20401496080) (lf 20401496080)) (node (lf 122610245066907) (lf 1103512761730449446) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 6272613645666841002010) (lf 3293463) (lf 3293463))) (node (node (lf 5704687635) (lf 1117021359777448042) (lf 5704687635) (lf 5704687635)) (node (lf 9224218816401005428890) (lf 9150503897146556252218) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099004218327990436) (lf 7453115184498247565320) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 882795693897973796) (lf 3457353) (lf 3457353))) (node (node (lf 4228128799) (lf 1035947767908483096) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 8412697192288196706376) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485287) (lf 7453277314084833198088) (lf 140203773485287) (lf 140203773485287)) (node (lf 3473779) (lf 1071957873766481976) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335443) (lf 954862082686615563) (lf 1335443) (lf 1335443)) (node (lf 10994736873683535806474) (lf 9150566939844758159404) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1513254010118275088) (lf 1130504671606538262) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 69826438225983) (lf 8191237151226128269324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7527046280383705464964) (lf 981894678989979720) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 13422362678) (lf 12148170899) (lf 12148170899)) (node (lf 14832803997) (lf 1103486374658949176) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 882790194058133530) (lf 3309861) (lf 3309861))) (node (node (lf 14362534022) (lf 12080021528) (lf 14362534022) (lf 14362534022)) (node (lf 17047216302) (lf 139651399532616) (lf 17047216302) (lf 17047216302)) (node (lf 135255434215590) (lf 675614717875765256) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342673) (lf 8781478932684030279718) (lf 3342673) (lf 3342673))) (node (node (lf 2885984291) (lf 8486313007608072929308) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 9150621000632472748108) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 8191237149027105013768) (lf 679987) (lf 679987)) (node (lf 9059893259) (lf 107757508804676) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 11074084997) (lf 112159514787894) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 9150422829054728552500) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1130534358689366042) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260675) (lf 720658408449245206) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 1026932871938015243) (lf 1695919) (lf 1695919)) (node (lf 34638441930791) (lf 981896874993221686) (lf 34638441930791) (lf 34638441930791)) (node (lf 140202699612367) (lf 1130534361105285182) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326257) (lf 882793492593016864) (lf 3326257) (lf 3326257))) (node (node (lf 50031738707987) (lf 13422362648) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 119861129461846) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962059) (lf 7453205256490795139080) (lf 131407411962059) (lf 131407411962059)) (node (lf 3211615) (lf 8781478934883053535274) (lf 3211615) (lf 3211615))) (node (node (lf 55528894275589) (lf 7822320292945868685340) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509478091) (lf 9371999948313946046548) (lf 129206509478091) (lf 129206509478091)) (node (lf 1728691) (lf 675616916899020812) (lf 1728691) (lf 1728691)) (node (lf 109960491499544) (lf 999910174930747466) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 79791760533807327459983364) (lf 13422362635) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 8043699249423435006004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761481) (lf 1130514568150859812) (lf 1761481) (lf 1761481)) (node (lf 3195149) (lf 7453340372176197894166) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 1117010364661170262) (lf 10805715081) (lf 10805715081)) (node (lf 16644513972) (lf 116560715481146) (lf 16644513972) (lf 16644513972)) (node (lf 15772475619) (lf 1130534361910591562) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 6789194542823244169252) (lf 3506491) (lf 3506491))) (node (node (lf 1946378253) (lf 963882476215304216) (lf 1946378253) (lf 1946378253)) (node (lf 112713432342661) (lf 136354877866086) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676909) (lf 7231871349203642138632) (lf 15906676909) (lf 15906676909)) (node (lf 3506535) (lf 96762392526896) (lf 3506535) (lf 3506535))) (node (node (lf 8412526040113556504708) (lf 810742494550982700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495239061920104460) (lf 1130480481410842632) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986667575) (lf 738667309400621068) (lf 7986667575) (lf 7986667575)) (lf 139647037456408)))) (node (node (node (node (lf 1106053) (lf 1053936877918584843) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 7822320301741961707564) (lf 12416589961) (lf 12416589961)) (node (lf 7449731147) (lf 1130496974353940492) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 7231952416195958210572) (lf 2007277) (lf 2007277))) (node (node (lf 80999653353768227677749252) (lf 15704580202) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450157) (lf 8634112153373526245428) (lf 1450157) (lf 1450157)) (node (lf 9224371956933029675162) (lf 138000118366250) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 6272631660065350516762) (lf 3195163) (lf 3195163))) (node (node (lf 5704687645) (lf 954848888546885656) (lf 5704687645) (lf 5704687645)) (node (lf 12685107357) (lf 9371927876426256826426) (lf 12685107357) (lf 12685107357)) (node (lf 57731273482279) (lf 8781280757807751200776) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342667) (lf 90166933454884) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 1144039658134208536) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 8634112164368642523208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203773485231) (lf 828737102924939272) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375481) (lf 999900278654894136) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 1026919677798285323) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 8634112148975479734316) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704933443) (lf 137998776270870) (lf 5704933443) (lf 5704933443)) (node (lf 140204310257855) (lf 76972793839628) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 253969) (lf 1035937874786959432) (lf 253969) (lf 253969)) (node (lf 1482805) (lf 14630469686) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 1130514569493037112) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 84667764621338) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768329) (lf 1035926877187244056) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 125358016593996) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 6125012661583527231496) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 855775195645329446) (lf 3473749) (lf 3473749))) (node (node (lf 15235063971) (lf 1144000075715231772) (lf 15235063971) (lf 15235063971)) (node (lf 13490487432) (lf 8412679184486756958292) (lf 13490487432) (lf 13490487432)) (node (lf 2007267) (lf 74772159971336) (lf 2007267) (lf 2007267)) (node (lf 85771235328024) (lf 909834883848290372) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832804037) (lf 1130507970812559392) (lf 14832804037) (lf 14832804037)) (node (lf 3416479) (lf 738672809240461334) (lf 3416479) (lf 3416479))) (node (node (lf 2214731789) (lf 1053954470104891403) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 1053958868151468086) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810593) (lf 1130525565414785092) (lf 1810593) (lf 1810593)) (node (lf 3473717) (lf 87966299504672) (lf 3473717) (lf 3473717))) (node (node (lf 102814874558611) (lf 14630469656) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412128261) (lf 136353804124246) (lf 46734412128261) (lf 46734412128261)) (node (lf 9224444023324234498250) (lf 6125057697579801018376) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342687) (lf 882798990822244394) (lf 3342687) (lf 3342687))) (node (node (lf 15369281699) (lf 8043735265026314502172) (lf 15369281699) (lf 15369281699)) (node (lf 129207314768067) (lf 9150639020528540401750) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007253) (lf 693631313126834188) (lf 2007253) (lf 2007253)) (lf 116557561364504))) (node (node (node (lf 13490069641) (lf 13691347020) (lf 13490069641) (lf 13490069641)) (node (lf 11879702695) (lf 7896161325630509187124) (lf 11879702695) (lf 11879702695)) (node (lf 2040021) (lf 134701181108260) (lf 2040021) (lf 2040021)) (node (lf 3162383) (lf 882787995034877974) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 126456320278586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8634112179769926238370) (lf 1130534363252768862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 7010591500505180471332) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638235) (lf 963886874261880856) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377247941) (lf 139654620758136) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833871) (lf 8191102041038283653128) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359083) (lf 855785088968278072) (lf 3359083) (lf 3359083))) (node (node (lf 1324114368157466630) (lf 8633886968994110799916) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 121509793849485) (lf 1130494775062216712) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114783975) (lf 6789149493632830849036) (lf 17114783975) (lf 17114783975)) (lf 10469212171)))) (node (node (node (node (lf 1597573) (lf 1144008872681259052) (lf 1597573) (lf 1597573)) (node (lf 101166211170440) (lf 9150503889449974857772) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966972619) (lf 137998105182220) (lf 14966972619) (lf 14966972619)) (node (lf 1941693) (lf 828739304229896204) (lf 1941693) (lf 1941693))) (node (node (lf 86321394720901) (lf 16644137080) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691421747) (lf 9372062981116543303732) (lf 3691421747) (lf 3691421747)) (node (lf 1810651) (lf 134701583761450) (lf 1810651) (lf 1810651)) (node (lf 3473693) (lf 7231889373497756303386) (lf 3473693) (lf 3473693))) (node (node (lf 30238650343447) (lf 1035913683047514136) (lf 30238650343447) (lf 30238650343447)) (node (lf 851282596235411612) (lf 112163608428616) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 56631493189671) (lf 6272568599774962565128) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457357) (lf 6789194543922755797030) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 1144042956669141016) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 9150539935839179931724) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949932) (lf 855758700689211400) (lf 1949932) (lf 1949932)) (node (lf 3473785) (lf 1071957873766760504) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 1053941278180196404) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 954862082686631988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 1130494776270176282) (lf 14698586323) (lf 14698586323)) (node (lf 1148555360443547838) (lf 8781559983183671934988) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1187979) (lf 1117002667811340360) (lf 1187979) (lf 1187979)) (node (lf 103916265447589) (lf 16643981366) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658223678075989245982) (lf 134702523285560) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 6789149504627947126816) (lf 3244331) (lf 3244331))) (node (node (lf 3825475609) (lf 109955995058200) (lf 3825475609) (lf 3825475609)) (node (lf 15235326147) (lf 139651667968076) (lf 15235326147) (lf 15235326147)) (node (lf 1621361843598295112) (lf 693629114103578632) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3408215) (lf 8781559997477323096102) (lf 3408215) (lf 3408215))) (node (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 9150566961834990714964) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 909801896888844296) (lf 2023651) (lf 2023651)) (node (lf 98965375057944) (lf 111056043720774) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 319495) (lf 954865384912748602) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 128654940913716) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672326) (lf 1103473179177041956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3383707) (lf 7453250300183650320406) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 93696104703966975552176150) (lf 1144031961552699446) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7181475939) (lf 16844980294) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 87967910199328) (lf 3408183) (lf 3408183))) (node (node (lf 837755303000948874) (lf 16643981336) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 112713432342723) (lf 128657491050586) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941739) (lf 738665110377365512) (lf 1941739) (lf 1941739)) (node (lf 3424613) (lf 909820588586516522) (lf 3424613) (lf 3424613))) (node (node (lf 11611185285) (lf 9371900838335818137628) (lf 11611185285) (lf 11611185285)) (node (lf 8634058123378647646346) (lf 9150639022727563657306) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 7010483400919983849484) (lf 8121147495) (lf 8121147495)) (lf 119856096296984))) (node (node (node (lf 221195) (lf 14228217940) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 8634031088580233429044) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 1130504672680280102) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 909809593067552790) (lf 3293455) (lf 3293455))) (node (node (lf 5570224147) (lf 1053967664244621323) (lf 5570224147) (lf 5570224147)) (node (lf 105016045559979) (lf 7822320309438543102010) (lf 105016045559979) (lf 105016045559979)) (node (lf 1603338648727339076) (lf 5682227753418909384712) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342661) (lf 828752496758816804) (lf 3342661) (lf 3342661))) (node (node (lf 846764701413228684) (lf 1053958868151468056) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8412670172896167502018) (lf 9371864833728054919240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114718443) (lf 7010528434717234380808) (lf 17114718443) (lf 17114718443)) (node (lf 3506539) (lf 855785091249979448) (lf 3506539) (lf 3506539))) (node (node (lf 15503515811) (lf 1144008871808253996) (lf 15503515811) (lf 15503515811)) (node (lf 990904631520952460) (lf 1130507969201946632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 7231889365801174908940) (lf 2039929) (lf 2039929)) (lf 1116978478823964700))))))
set_option maxRecDepth 524288 in
private def p29573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c3d29066a0e3005405e90710c911b063aa86c0a1e709ec2cd50efa1de313a861c1b5218543c60328467025943be1798ca28dfb1e5437e470b8dea1c2a876c0850c16183c12d8240a06b40d409d50aba15602f2875c679017941ce17980bd20e60542874c0bd1fd310b47f48676a1cf09ec2cf50e581f603e461f90471851438e044879aa187182c307808904ae090a0d0d0c3034143868608670a1bf0bcc11650b3810208b284ac6150c22182c307827304e2329613a82448f37182c307879a8dd31ea437446758e5e1bd433a49dd810a03b413090b28f3706e413e82448e8f1d1c088811513b91d1e4bf811712411cce3d487468dcf1e743cd46858cfe02f2341cc45208e30c217cc7a90e650b5608c90d28553017c305860f209607d484a8c408233046430582971421046608c860b0c1e2be209dc2a10575046617c868305521bac3ce86e10dce1eb4368824705464384823905f1862058c649813b19021a1465882d502311a16103820b18ce0924652413ba0be091c0b18c930102411c61882d3196204ec124824d194a306410b8bff01da411c61880870c1a182c307816720fe008c0188c57031a420420480d107c209ec6638417199d058e043860b0c1e437a09dccb118ce0aec10a821117fe329406f803b208e30c407c813302c642e208cd04720be30c402e85b50b7a182c64082db05c2438c6338209040a2ffc3038ca5007604ec06f806d0cc61e9c34280f902320b945b950e38b9218542da82e1038a0b0430582b914bd438634186090c1e0cac62250df84864376017903e85531a0c15450d984ea429e14085a28d6f08442d346838c12182c17c832316e90be63058abc85530bdc17c82a905460a8486c905f0d051a3607284268d07091c6228bff208e30c486d8c1901d2429c0ba8c570262411c61880e9214e05d462b818d00ba0494343868d0f4a1e0c34186b70232412c0238c810412319a86dc24d0496319c1098ca4a1b3417c62290471862436c62b907f1832035409990d8a1b7411c61880dd026e436601d805b00da058e33187a70d0a0466043860d0c1e04640b48162a1af0a1c13c9068a1ab31042a18c489fcf3f9c5f950d38c22169a868c52f0b35433e19c8014a19b40ec83450cb81d2429a864c0650255431e629818b031a31048238c2a8d771e9435d5087817a421c82550c58f2a1ad2861c6a721831e5433250b980be42e285fc05d017a42240944647817a19dc32386cb051d42f63d686e6a1772dcc3218b74a17300ec03650b79912148466d50b58f4e19ba829c5b120a61d6a859c053015542c63d386bca10f421c35a50af80be424a856c0bd013242ae33b87a50cd942a602a80aea14f021402680aaa14b019403c86150c26421602681868d63105c20d8cda8ca71ac435c86470ca619843849084a14719ec05e464d817a19dc33d86470c9a19843829085a10a01c2850c0bd072a19ec84fc7950e09427612f8240a1371ae43aa8708a133017c0308c86a12f107c268509583560912849c1b103ed424619c845d0731423e0178244a08f021c823400380da000c092508da11202f2845c7950d15422634590878f2a19ea842c00707291b9603f808118810bae02e82b9026a0bac09286e521071e94343508180ba00f406e8137208701b405e90430cc11a663c18698a0af415c358507f82ea418a83ec7a70d2d41ee3d28700a0f31034030819720ef02f433b90758c8e1c9421350738d2e41c63d38678a0df41a4836c60f0c1241ae13c832ca0d318442d050678d46068a832c1a1017a410c35150638c1e1834830c08702c5417e307860906554176307905b8c120cb282cc12500da1a1c82bc7a50cc141563d38684a0a71eb43c4504d811241327ffc08b1ffd414632986b88ef31ea43bc504f8d7202f4329867ea08f183c3069046a09b09fc120504b836207d2824c46709a1411e0808166a08b0a2c05e86cb20871e9433b504181860cb281fc60f0c1a40f60438166a077183c3049039850e0cb2371c5850c79197632e86e2a06740cc37341bd837606f42e850378146101a81ac7990da71ea436946dd8f5a1b72819c7ad0da140c609182dc8f1b1e342d847358f3a1cd2817c6090be218f232bc123090a1d1c32b873f08c11d3630485f10b1618f23a2c5f10d27174c303465b8cb61a4a32fc65f0e8a120a377c74d0eb21bba816c453090640ae39890298f5a1d1232cc741090619643a450278b621d243ce878ca04b117c398873d8f5a1cf2811c60f06160c34158823e8dab1e7436a502188e2134280fc02f006213da80ec4b10146069c0c2501b83820a0411f50198246118280bc27f0479405613e823ea027158c25183d307f940462198452a01f006c0188380a01b0c2c8058089036a09fc11f430f8c1e0c54187500b8c1e0c3a804c06301de01e2803c707200b1e0c346500386260aac160485f81120c3c42f50018192033401a4fff883e0f827fec0ef03513fee2cf85a704f63fe621180d09fef12a42014ff581de3fce03183b500f13fc625484069fdf15c43114fed884e3fae3808fe98f4a1c927f3cc05090230227f2c5d903ca144a7f1c5710b8e16e47f0c4b1063a188a7efc4b10c453f760dc823c9fb71e643aec7a90eb93f6625486229faf0ef424447ab8f5a1eaa7eac441088600d27e9c1b904fa080a1d8c38f0761) (q (ReplayFast.packedGroup 6 0x148464141f98c1a107c045860b07c20cec19983dd07c6325c64a81f907421c043d28725084e326a0a4c14f224e1ac40ca807f00b602f433b87a50e4a05248718c9721c643f464d41f980b6183430484d108b60e4c1d28c9a829331e40ca814f213a05240fc819500fe321c02d80bd0516032c1ddc0890cf61e5435a86770f4a1b2c02d860b0c1e329c1468247048600bc0d581f505b204ac619428b8112182c3078241048e19dc3d286cb0516329a0fcc08900fe065402d80bd0cf61e5435a87050c16183c1dd8c89216e07dc0fc81ab00260b641228399186a032c65443bb80fe016c05e867b0f2a1c14306860906720eec60980cf09a2116c1c983a51915304e04486790f4e192403f805b0c16183c12281ab036a318401e80fb00290eee19c808900b602f433d87950e0a1834304860b0c1e14841cc845b09a2033c12281ab209d0526044807f00b602f4305860f04ea430c83a8241048a091c0d5814919b619e43d386490cee1e94336807f00b631b460d803d0775052603f805b017a19e43d386490cee1e943368c13007a31bc6448c1506720522637c05b2211304e33c87a70c9219dc3d2866d00fe016c6378c13067200e40a4c149012d427603f819500b602f433d87950e0a326463d8c970a4242a464d4c79829e449c6778c79081633d263ccca3032a01fc02d80bd0cee19ec3d287950cc21c14673833918f20e9467a4c798112016c30686090c16183c1c9807108b600e401e84d1184a31e4067909ca0b319ec3ca86b5194602243cd8c9100b6182c307905904ea06b412281f5004a00bc16c812b1875449e0ca807f2256438c64b9131224e328438083a70f4a1c942168c9a80070b640015131a25a336c897c40b19bd44b6209840d19d144ae89290d2a24f1834304842309a2116c02d860b22420ce41cc83930a2a0e94893859aa24b182421185c50b7a448e30590d184f6434288dc0fd05b242fa884c521209d441e6468cf70b8a16f4305860f19c214cc876c521163541d613a90ec877732b404b83bb0293052400a4feb865a332267dd10707c1336628e8cfa999f41bc6674cd780b6339c8848cd8995b00e404d464d8a421932654c45b025d15ee05e867f0eaa1e142bd46478a3233b20a7d11d0c1a182c654814f011610841ee83e119c20f8c199833b19ae00fc1d0864719e11afe86086be8c8f01fc02d80e1081a191c1438ccb032a446a323c40d01c21824305859b0a2a10a47f5910c829f32a4675807f00b633c4070840b029e09ec1438cad19960654323414f995233c4304860f029e41d40ca9122a0eb1824305859b0a2a32a4675907519c242a6205805b067242a288cc6090c16166c28a840b01c201fc02d80bd0cf219ec3d387950d2e1af4382910119c2443602d90a9874a0e520a7cca919d633c4304860f029e448a83acceb0816038403f805b0e0a1e54851414f995233841d280c50192102c070814f00fe016c0ca9075193a02f433b86790f4a1e9c39286bd08520f8c1de83e507ce08c466b8c21048e42a283ac05b0c16183c12281b5223231d2366c6650f2a1b341474ca9a25609ec06780c70902065c03f805b0c1a182c65483dd07c20f8c19d90751956337c66a80df0832443283ac19700fe016c070840f224a02f46698677075641d2654c05b19d232a4070840f0c8d44ae309860d0c22182c896808b084244ac1ee512d8902065c03f805b19d2038420780bd0cee1e943928cdb219f103c07090fca0f3116c096414f829a053c83c912d050e433c665512d8c12183c8679123865a332a883c02701a141e6883807f0c1a182c891808b08420f741f1912d050e332483c8cc4a25b184430591230116183421083dd0c2644ae1f0833b080e009c06880ed21a5448e88384812255441e240860d0c16183c1799123004a008401380cb019a091488350cf80fe182c30782f3193a02241409129048a33ac0d581b518ea00f4678805b01c2102c05e86790f4e19248678ce0a25718243079039198d448e24082f32246325c66d91298c1e02243058281048a00cc306842107c1448e179814d22461064240807f0c261834308860b2242022c21083dd07c20f8c19d840701d6449406891278502326a890c05b0c16183c64c8ce901120a040709120a2471064240807f0c1a182c3079123011610841ee83e107c600cc8928c9b05020912892c07f20f303841d29078a247016c305860f18b2326467480dd01120a04890c245074a06d46379119817a00f488c46818d0202f2881c2f30c12182c3079102a23f30e42408c348c971e54325510b87c2442c19d8cc2864b18bc192511d8c22167a88dc0bd223319dc3d2866100e1445e0b58c52a22b0f8c21351138266049a888c05b006e01c286ac2d521aa313a887c5430791443605e910b8cee1e94330805b221300fc1d08070a20f0f8464c5105a1821ca2881c5430c562c72880c2f30022004c0aa83c10465193602d864c8d631ac4673841319dd43fe33b80bca1fb0e94216504fa09e07da87dc40b01791e2e3d4878b0b6143e614b8240845b06c4179824704592bce30686090c1e2adc5b1832315e543d602d90f4a1ef0374039c05b00e543d601e806ca0cf04dc06e8002a0b3328c8618c788cd3184c26c400380b6000c3aa86b903ea003c00290588007016c334868f00051bce3c186f28d0f) (ReplayFast.packedGroup 6 0x108c1458cdf191614cc2908b5c83a307e4645819500fe016c0e88c13017a052430685c50b7a1824307853311f21c0429088f116262f74179862f211232720e8c19503f2052403f805b0c1a1824305860f0192033c1dd80bd0cee1e9433686610d5633c467a862f162e0bcc64d823121860914120803918e206ac12390f503a2044404b470182921834304860f19ee416435ec2f30c5a2c5a1ddc19503f201fc02d842119d2322c66f8339017a19ec3ca8705045a0e541d38cf2845b147467941f9877607e46408cd30c1a182435e84d11826116c66283a50e0208b235ec14900fe108c20f8cc5199e331c2908339215241ac358c7030c9b1e9c38941f983f20eee204840d0822304c67341f999a607e41dd43c7811209d406843bb8c1a1824268845b182601fc0ca805b017a19ec3ca8705045a1e6c643433381160f72116c05b074a0cca0fcc19519a6052403f805b0846107c05e86770cf21e943d387250e2608b46438c8919220ce460a81f8845b01fc0ca805b017a19e43d387130d7a19dc3d2866d083e033c06481490c16183c1dd83a50d62336c11683c70786150c0038c1a877701fc0ca805b017a19e43d387130d7a19dc3d286610b7a108c2e28533083e03340a4864d19b608b41dd83c28c9b01fc0ca805b017a19ec3ca87050cf21e9c34b81490c1a183c32682f302aa2c4c07b801101fa14841c990791875193603f819500b602f4326905899a73fac6628cd31fd6052460988f8a13b03cc06848f98c1a18243078ce119ce18bc58b88f905e6325c844c27520df182c307808904820a6614c80d099a73fac6698cc4a0d7443c1e18c9307ce41d460c4cd39fd6052402d8cd3019e03240a4860d0c12182c3078ce119ce18bc58b82f321f2325a669c1950812033c064807f0c16183c2108cdb190e02f433b86790f4a1e9c33686970d7a1c4c11683c3000e440460dcc9720ea090460d8247013508b606280c900fe0f8c1f283e719a6306c83a8055192e08b40574c15a21e0f9c63d9075182941a666c8c9086670e4c1cb83330672335485b8cee9fd70e94206807f00b63fac665819721d1333628e8ccca073306483a8c929fd706542068fe980fe016c05e83a5081a3fa2641c0cd025a065406780c900fe182c307802f01ee09140aa815305e6445a0a7c195029201fc008833902aa0bcc89041498c12183c0a4814f01be0384664906b1955053e641906f029d335e05e9089024d320e81d814f829e05246624c25817a19dc33d87a50f2a1984382806f000e0e4a0a7cc2520d2053c30481490c1e40e46644c7986660ce466a8ce8846702f433b867b0f4a1e54330870504660e4a337c28518f1053e612860d029e182433784d108b6052483483a5081a016c63c82870e020e4c199833919aa331a612c1491906309466b4ce38c12183c0c5833118ad335e13b86090c1e3faa612cc830cde31b40a48c2520da331a612c05b0cde053c306860909a2116c1d2840d184931e620686090c16166c28a8c78990705246418c95a0da3322323c41b0c1a1824268845b00b63254199833919aa42dc323839699ab18343058ca781160f8264ac41b0c1a1824268845b00b60e642908c8a990705243378c13199e320c290906d1901320e02d866f029e183430484d108b605246098ccf074a106c63cc701072d309619c83930e031c043d28725085919be0a784232239199601c83e7013219bc3d3872703f105260a7814901ba038426a8c5a885f019c13b80d08463307c83a8c9a829308c40a4808b0c1a182c0a7841f07c20cec66983dd07c6337c01f805b075601c433287950e5210ba0a4cc25029e08c420f81490c22103463c8c6d0b4d31e6045860d0c16107c1f0833b066600c4013807f00b6322c66a81b1007e0e8403886610f4a191400a80fd025630da612c60d029e1824118841f09a2116c045860b07c20cec19983dd07c6065403f805b017a19dc33d87a50f2a1c943828c2519a6337c637c3ab084d31b6045860d0c160f8419d802707ba184413b80d101da3fc23cdc79b08ce30ca612c05b03f20e4c1d08cd4846308c48968cdb046244b48974c138b8a16f43049122846308c403f819500b6219e05e86770f4a1c9466f842d075e338a3cdc19500fe446a358c42319cd191e1d28ce884630524118910319d20e9403f819500b602f433d87950e0a19dc3d286610776191c88643bb80b608ce0038070846318442d3807f032a016c05e86770f4a1c941198277046243f46744231829201fc0ca805b017a19ec3ca87050cf21e9c35e86970cee1e94392866105e6053c30686090c16183c88083bb074a07e41c983e3077a0f9c22d911110ce08c42688247018a108c0578c248467053c2e285bd0c12182c1198cef08464342119c14900fe065402d80bd0cf61e5438286790f4e1af434b86770f4a1c94179814f220208cc1dd827b19e908ce02d860d0c120e940fc8393077a116c11984d10362108c64843bb80b61834304860b0516134422d83990a2a166c67a428b884633d20fcc3a5084d05260ca814f00fe05240fc828b22520eec673841119bd0eee20d840d19e90a2e64b840d193507e63068609083e134422d808b0c160f8419d8333004e00cc02d860f03f21e6c894824504ea02f433b867b0f4a1e54330870519ae0a2c1dd8c868517016c1c983990742))) (q (q (ReplayFast.packedGroup 6 0x171c2de912508d2183c179866915e6447c1ee8c8919b633ac16c845d15490f8661482cf185d0f7630986110c16183c88f8481191a0b6455583bd1546100c35e83fc8777051c306860f17ee2fc45ff8fe70cc90aa66498c9918f630ac16c8c2b0c1a16f42e39125192e11a464e845d09022b6a145c3dd0552435434583bb01e2183430483e1198e331414584812092332a1f0c5bd0b8a14cc07880650c1e0bcc1f08c8919b633bc29088650cdd0f86306860920920bcc304860b0c1e0f842a18b1d0c5e441a1f0c5bd0b8a14cc6738cf709020f82345c2a9025e131c21243e18c1a183c17983e120d22c4a1ddc1470b8a16f4305860f17ee2ffc6028c0d05e6150c29990ed18050aa660982a901e6051c1dd868b17e50eee21182a901e6051c38983bb0d163022389c0f3028e3014345c12f1ffa11bc85243bb85520f7437283bb0f4e1d3c345412f80ca04ba345c4810812019465484b887771204204871307761a2c6648cc506720f0c1f383e51832330c35ec04d1fe90eee24081470c1a182430786bd17fd0aa61dd8c4b187a03941548c128777304c1ee842305521a5c430868b18ba03941dd486199d2039462c46979992039462b468b89021834304860f0d7919e60a38bf501ca301a1eed11d182632646208c930846191c64e42a9a132108c20486e5028e02f41ee82a90cf231145f98c3f059e085c62146798812426405e867b0f2a1ad421186791902331466690928cf3051c5798fe7042e19dc2408c8d059e32f233bcc89059e32da154c409213202f433d87950d6a032413d8677055230fa33bc409213202f433d87950d6a108c8258c8119123234323c48115e50f7633e87830ea619e43d386970812324c64c8c41193a120425c845b1905051e0a390d70c1e416c0a3423180b6410a116c22d1875051e8698147223908b62a18c2a829f328c2908c7a828f051c30a86130c1a183c13d8231029e3114664808720c6059c01183dd028e1a0c099803b00b610242108423198e332c662833911f1053e579823104f6051c30a86130c1a183c0a78c451992021c831816700460f740a38683026600ec16a805b081210842118cc7199623ec662414f846209ec0a386150c261834307822d029e312c043906302ce008c1eec8f301a1053e118822d028e1854309814f07ba311c043894920c50f76118822d1825053e3058231045a053c040814700b6183420683a51826191c43380bd10c219dc3d28725219e10a46268ceb07c6021c1ee4231828e037406a80e118b6307c83f8c4a845b051c211886708421024064814f0102016c306860f017a19dc33d87a50f2a198434588f10462312c1dd904702ce08b461b48f1828e016c6239047186600ec099806c8463051c02d860d0c1e21846248ceb208e059c61a822d81ee1174889414f84f6051c30a8613046208b48718c9b1882053c043906311e2252621788f381da03cc0c448f1828e31048238c2b010e04cc01d82d500b6108421188f3193a23c447dc3c111f30e9422e806f07261c1683d8660845b304c118827b028e0324210842311f223c44798867045908c606a80e1046108b60418409028e016c05e867b0f2a1c144308c4b077608b48239091186d23c60a3860d0c16183c62388f1192d23e60a3860d0c16183c61f88f118f523ce0a3860d0c16183c6248c9911e3423c0b34861828e0b541de886090cf06640ce8c39208e3132430c083074a016c83b4147828e433483681468f373204667860d0b8a16f43058533198a14845ed470199223364673466f852603420a4d07d0e05051e0a380e101aa037c0a486150b6a18342e485bd0c1e32ac664823105e619bc102820b058232ec30386ab949a2c5417489488cdf337c30685c50b7a183c645822d0a5e2c4a332c2f305b22a9a0e8c5230f161da20a3d0d303a2051c0a78cdf029e10242098c6d19d1053e204840d081631b466d4147828e053c0ca8c94829f053c0a38cde87c31834304860f05e618bc58b414f83a209dc82e814703a209dc03f814f223a016c304860b0b36145463c8cf3074e42820a7c14f028e44741ddc42319e1053e0a381d121c6052430686090c1e332435e8c9a828f074413b8067029201fc306860f0776053c0ca8ce320da03cc0688085011621846628c19198e051c332414f829e0744307827720b5053e03f805b10ce0eec0a7911d074a074413b90e30c8e0f846654647874a016c306860909a2116c33743e1829201a4306860b0c1e327488c82f307c233aa0a7c3bb03a2438c0a4807f00b61834305814f017a19e43d387130d56324c6678647198e022c88546ab8776074413b90e300ce05240a2860d0c12183c33680f301a2218447d862f21dd053e0e8827707761824305859b0a2a019c03f805b0cda03cc068808b029e02f2336c4b30cd10f864308b0307ba0f841af83b68777074413b86090c1e0cb41dd46478672443a1ddd11d03a2438c0a4860d0c12183c21181f91fd2331464b86bd19c107e60ca81971995053e33d87950e0a19e43d38697215244340a78cc683a341b40fc81d119910a2e6678c810c1a17142de860b0c1e148429988f111e62f6c58980d104ea324c1488229145907460fc81d10812304c66f841b19e907460e881f90516065403f805b182602f433d87950e0a33d43238cde8517052430685c50b7a) (ReplayFast.packedGroup 6 0x22412146418c12190231ec6090c790c2e307830a8c77182431d463f8c1218fa24bc60d092d1576305855c8933183424c449b8c1a126a24ac60d092901e60318078815b021405640ab810a02aa058c085016104b6032812c8a17175428545138baa144a287c5d50a1d14462ea851088b3175c22c455b8c16156a2abc60b0aad0b0e2ec82c28593176416442c18bb20b02188c60f06210c36307830c8613183c1844161810e05820afc08702bd05960438164893b183424e411987720462175c08905d51a2e2ec90028d0701447fa467f80ce3f4a33ec147181119ee0a38c048cf3051c6014677828e2ff2334c14717e119960a38bfe8c97051c6054647834201b2303c07f01f605ac0a845c789e600d22dac5630c450f8636b83c18f0e1b121dfc0df217106062af85a682ff0604310817e8777187c2d342d582d605bc6f142a9895215c41fe428b8e4a10aa116c57f0c8107ee0fd8e5d05a23c9a0fdc2d9059e398a0b3c6f50e2d04ae3d28694823341b405ed0d30256411c0a28147017a438c08c820b041a2ffc6028bf117f22ff40b3854305a241fc079828b1819059e05e812b028e059c60241c380620e1a0b3c14717ea063c041827700ce021c306860f0b8e1454101802f02cd02f60958145010e051c30a85b50c1a172430780bd20fe059c01782eb03861a0c5ff8c811832324c10b821321b632c41618c67212a0b4c1dd41c3810e18343078167005e0bac07b80f320fe051416a9047045a0aa414582a90c26184420181fb038632dc09a8c3487770ae44f7422d842e08b2175c60b0c1e32920fdc1fb0c26184420181c3193233bc61a8ce9183a02040cc81250822036c846428b8c1a183c043816701ee008c0a282d5208e184c308827b01a2100c204842310ce0bac64c8c3519d230746758cdb01020a2a175c3bb15e50aa615483e0845b2bcc0a386130c222fdc6028bf105b20ef42018ab0817b04ac82381fb028a051c05e868317fe331c6408c57031a085c65882d3045a020c6408c9320961ae43aa867f19921a5c87d422d852e058a0e1caf3045a0ef455882d918f6150c64840bd825602f4078821704260a5c0b1812b028a0b5430781c3193219dc32341c38b8a17240e18af300c6411c0fd814505aa021c309861101060efc1e083bd0c0e192c0cc82a91562100c1fe804d05d606c482586b90eaa1944396866500f20e6c1af803501ee0054334804718a119a6346813919750bae154819918fe318487282ea8ccb1a3c07c81248c97183c6148c2f059e191e550822913f5181e2e285b50c2214342de860703f631ec62990c71856326c6318ca105b203940d6904f157e10be29a8ab887770ef455842a985a20b6463f41fb80ba017c61440bd828a0b548238087028e182c3078bf7180a2fd45f8818f05b202f4606854317f209d486e8244817b020c02f81470c16183c13d8c070cf2102c05e867b0f2a1ad415481fb035606c41228bf88553051c605851d180504ae86982a90256051c1068bf2855304ac15490d3028e0eea154d0d302560aa4325820d028e30148818c0c855304ac0a382a90256191c325820d05e603cc0a386150b6a17242de8665010a08141058bfd0c0e0b04217860d0c1e1aaa332c147180e03cc309860d0c22183c5f7840307ce2174586842f9fce108c217464b8256438c0a3820d17f1191e869812b028e0eec09581470552191c095820d21c6051c606910317f1191e0958147077604ac87186e5032a191c674886119b633b4030840d074643a2323c195025609dc304860b0cd2108c2cd851521c61b9410685c7828e19e46038c031816102c030833907bb0e8c85043bb841a2ffa154c20d180907e6140859a83ef017c0fb414d80c605320a7c67d017904ae09590d2829b11bc03c412ba23a183c0a6860b011209d412290750c2616f430885c7080607e4211814f189a311c6228c49187e312c608812b07ce309c23482d908ba2b320a7c14d03f2108c308861320ea100c307860b011209d412282250c1a16f42e3814f198e332481c8ccb198a04ac1f38481186211a422e8ba283f3183c305808904ea0914012906e829f01fc0fc860b029a022413a860f048a41d489291310256053c6448c3519b633a460e8ceb05b203f4145c45d01b642fa0a7d125213201fc83a860f0c16022413a82450356090412390c3029e03f43238cf119c231d4610833900860f9c06d809b002a192c338414f8c22184c201860d0c12183c88f8c37181e0f9c5868ba706462b3a095c02f004a04aa0a6c5c50b7a182c307814f03f243540ca8cc71902324c66785430a6633143cd8521029a2c6a0fcc1f9188a449443341f9a24a07e20a7c14f055216f414581470b8a182c29983bb17fe331c6408cc5199e30c429085430cca2b8a1ddc5bd05521714299814f21aa0a2c30782f30776322461a8cef216e0b6455443bb829e0aa486a828b05e60eec2de85c50a66182c30783dd1922150c57c43dd8c16183c16c8c33187608b487643bb8b7a1714299860b0c1e2aac55485430e01053e154828b192631ec61582d9194617142de8609192e14cc0a7862b15c90aa614582a9188a30fc61382d90b7a18242e39125188e11a4626845d0c5a2b7a154c28b055216f430685c7224a11a41dd83dd198e32046628ccb186211742408adb0ccb0b4c10b8cb087bb)) (q (ReplayFast.packedGroup 6 0x6a423587910956217c3c6846f0ed91e362228cac8edb0a1c197885f08e20bbc3c681a90636417c3c882f1095623343b6887b1935233682f831b095617643118287065e17e442f87910b1615fc2c285670ad615a42ce8fdd004a018c0328067116208fc10e84692016071421881451106114c39b87310e5e40a447e8fd7119a241626f850491fb23f448288b90a6e141a7eecf3501a2021c80548b1916222a41a988cc91630d541a788b08f1b170c155878c95c313742718ae098af315c1c94151832603f40a84fd3a20a10a23d3c7a70ce13cd6044827f01a13ab62b185589ce712940c34e6f9a62150c6944cd780ba335a35fc6bf216539760d890b29c93015c01a4e45835e0934859478d86520cac143878c9bc702941374cf7835e09241174cf5883614641ca4cf3820204b2678c30704fe0ca2677c46b08de0e02132c26519db03b40574ceb8c3e18740c184d5092d33a626e850099cf1c5c3ad4ce3894e188a670c445092d337e13f832e99b7130c1ed4cd989fe1d5c3bd4cb18ace169a1c4ccb107e10dfe1bf801f0711334e02a83f5199f0cec1c04ccd8db60aea665c2ab2015332617c875d09fe16ac2294cc7887e1162662c1e9058d330e39a8452867b172c286850b00ae0cf41c046c38e5a1b0a65ec4e90aad32ee25183d3092932de2528cac99631cb438c4cad82b6125a655c4ed006932a627684eb0069329621f849485330a4414c4ca3862a188a650c641193716342c58c9789b232560d380d0992731e426c4c918e461b241294c8d8b6e155a645c23b0ab11c7e38f874a99130a8417d4c87836a08fa641c08301023202622c6e70ef530f631b830a83f731140fd8c3d1e69320626f854898f710d4244433184fe0c1c1984c79810a03ac0684c758946126a638c055015931be1998ca706763fc2636cc6f032631b2637cc6f1c8a066c7564c6f833206540ce8e4898db065c0ca8e7298cf42d43814c6386720e9c382c3950e0a01c2630c05d08ba1dd4803812898bb00fc06f83ad00e1316e277855698b312ac0c44c578e0a01ba629ce3f0a4238ca628cc511a9e03546f14c5181ba035c6874c4d893e12a40b0801b0159312e02680ac988b07ec7374c438202432261ec2d905a63de261dc10102bd30e62b88404963b025c58e81a2986f0414155815e824b066416c8124986b111424f84c109292c5e2b08b168b8f13d42e347ad8f5a118a619c61f0b3d30c625786228f0f065c3c34c2f810241ca615c4a907f91abe35786509853415c0fb4c27867e0e02610cd0f01b636fa60fc75f0e92120a60dc4cb182930662648c158b1618ea609c661081e1bda608c5f9099218fa607c03907560fac03790e10131303633587010859302e2b1855c8343068487a4c098b2a18ea603c55f0c453016274850a980709e41944bff8abe2ff62bf855a97f301940684bf789ba14125fac0d5007201b25f9c0f303512fc618e856b04e12fbe277855c97bb0cd41c94bdb8b0203423c3c4190f0d2e8e01490c8963b42d43524b1b850e3fe258bc4e90ab92c562af855c96270a8417a4b0d870a15b47fb464f824e40143274af38b1a0342571c03307052b6e2e98622959f030c19448fb91f60ca2566c467025d2a962568622949b43040384a2d8bb2174c17749ef8caa1b424a4c789215d23ee143863a85171bdc14548f9866a0e52479c5f90c7509b628e8e3284d309b430f826891e30dac1fe486780a603ac133886182f602aa42fc639050e0cba081c02f02060b0c0f7485d850e03423d6c7430d891ea686080728f4f430403647a5826e1ae23cec639065d1e6e0bd817d0c450cfe19f833d0ba11e560cb86f68f2715a4057479186520cac143878f8bf21e36264863a8f13426c1ca478780be413a329c0610ca51e160c690808f07020486f477d81c231ba3bbc40f08591dd620a90908edb021c42f476b8c1e40323b3c18d20cd1d8603e8cac828f051c7f3407180b601c2036c05b00d901be02d806e82a301fc0a841f580be07d204dc07d0135027603e809c845f0204117415380fe054a0aac07f02a90e560308394812f01f404b43c581060f121c9c06107250e660308398872f01841cb412980ba04a2093c05d024d049602e81248787020c1e1409980fa02621e4c083079108b6304822c8ebf1e743c647598f3a1daa3a0c79d0e811b863ce86e08eaf1e743af471b8f521c6a356c7950d591bde3d290fe8c8b1e9432246f18dee1bc236dc6f70db51b2637b86c88d431bdc35047438eb21d0a39cc7590e711c863ac87208e231d6438847558f0e1df23a9c7870ed91c7e3c3871e8e1f1e1c387472f8f0e1d8232ac7ad0ca91cb63d687768e2f1eb43b346f58dea1dd2389c6f50ead1c0637a872e8dff1bd437f46fb8eaa1e12357c7550d5d1b963c187528d531e0c35446498f4e1922371c7a70df516c63c985b08d8b1e442d846bd8f1e16c232ac7890b61005632a80148ca3194400a464f8c9e0052324c6490029191632280148d730374323c05b0c8d1ad602f904a8c0f062c30346ab8c121b8a34bc08920351a5604490148d1f022480b43d981160f62059c085016502be04280ae8a1b175428642c58bb20b12163c5d9058d0f6e04583da87bf022c1ef45598c161562101c067040509160448244847b022411e423f811208fa120c08904811a360448fdc8487) (ReplayFast.packedGroup 6 0x18c0328d270336103c0338d710196016407390bf0d020b643898d9f097a1894197460780c6019469384d51b72066c352854b073611ac8a38063180219e40138017070244742a6c7e505dd152e06081a8864b009c00b84a7225d04860318db700ca349c07c8c010cf2181c09181310242353426b84d51b72103c3e886230ad6103c3c987d500ce018c6b880cb00b200940a790a30d321bcc86286b51b0608f411f82f10a9a152c6da8dbd02aa0c9469f83071b3d1f560658063004a02040418d831b6a153411f47938182018c00b80db0f2634323e8c06700c635c406580c100b200940d4817b062e0c74686823d00fa036c8438d828d4b018c6db84d51b72103c26b8c010cf20e6c0608059004e005c23b9147223a0e0431183e3035205a40bd8d0d00fa010406d90ac8c0f018c6db80651a4e030402c87af0d4a135c26a8db90336103c3e884770faa181c1f181a902f6343406d828a8fa3018c6cb8c010cf203043e8862303520c6c17747d18736018c8a491111b511a960318db71a9a03940928607094e018c6a68db701ca049460086790736188c2b487d12222443c6d483e51b69181e0318c010cf20e6c3ea84a9228e4474311412580c60194693818d01f2019c6b880cb225a068c35386a5211641f40928d9f06520bc418086071a7d44b603181711a1a03040318023002e05a40b5912d01551f563ea839b00c6009c00b87d107020d3c6d45149868e451e03191451b5236dc1d48dbaa28b018c8a28dad1b6145161cf839d11b5450e1d48db6a283019c89fc5fb0a5d36b61d18dac918b0e6c462476785b21d9a09bc1370c8d44f6127809aa2773ebc1d78fb2a273159c846513782ee06a20fac1ad03e9447e1d2911ea26b018c33c8622a0bb0334065802719aa417405e4cdd99ba0eac6685133a062141a898c199000544be2548380a25b34fc895c31502bd449e2b58622a2470ca46cf5121804e005c2eb85d5070919ee2af823e8233046433d48db80c6371a462c8b1118a0d4446d511f874e3e6288ec027002e0e142b68380a237180c32a879680131c1c84f9005214600240934dad873e36b288cc4e70a191fbe2ec87e48fd71fac32187ee8a6314c42df852c9ecb3d241258f648f4f00e43d380989d274464749816f1bc144660b8816b1bad411e2ea9046a22f0f4c2ab51138ae202a42035111804e005c2b485670705437e2fb90dea21f03340139106a21b0ce41e14d33a21a34040b78d32a21b05c40b58cfea2171d74884c1cb0a0d441e2b4855f07b51c160318d970746366a002c013000a1c12881c06500c634bc1d18d26a203018c6a983a31a99438618b90e0a1ff159c28550fd89ba13fa725c1351a4d047e0328e4a823b047c08e907098cf319c04c50fb80c643e47e483af1b7143e61d283a31b9143be2b78622a1db27bc15d50e5999a33a2725c8391c960194031813f1a4704c46914e4b80ca20e40318d19026a352a41cc13d0266050472547fd90721f943fe50e1894a056c0c150df80ce16142984fdf8626188a3f2c31b1fbd1f6625286228f9b1f943e6838f0fb1436e03390d789ce14ba86ac6670e0e0e941c9800700dd194e32981f6949b109c5268728a1a701340748078a1a316442778528a19f031406186390b35433619d83d8891f123c81e50c7815602bc861c3171fbd05562408154864b06741924129832603f4094468580ba066c34250b981d605d405550b78842153c1a183daa167325484a50a98eaa1d2a852cc6f1fed276639686d0935b051417b47a38772151227dc6d10db619543d184fb0c0524d649a89ad123a04544ec49ad8222045c4bd4935926a26b40898a7aa14316142fb863aa1370d4c84cc4df09fd425625584d8a1271114234509186a214ec27f508f8c3e18740c1508d89ce142a844c7210ec5333e286850b00ae333a66cc4df19b21512840c2af058d41e626f90758eb641ce3968544a0df0c742b880a904dd0dd61b183750069070e00d81c2a0d701540594bef811602245f750699e363c9c2a18f2ea0cf137c2808ccd999a1d920f4c085011215bc0f48270961b022c042802d00322c341ff46ab8bee1aaa831c53709fd417e2fa8692a0b717cc34950598ae619025fec55f17f9415e1de8f4aa09f0d54825c6c520931ce422950478ace188a821c4b10805318e24f8c62a02b12a42b49014a0631cbc36b457b882e15ea80ac08b010a100a6eec4df0a01318e0458087098a1262418cc6302de318c042808902d637723fdc2290a8d1fce1de84828faf022c04384a120291efe3f987fb0f7e045c3eb47fb8226044441847f38f6e1fcc08a87fa9ea717bc8184e5f84520ef472f8f52a07308a41de8eea9cbf397c16c8f1ca037137c1149017877a1522801c0850112400a80ac43f0935403621c8fd6a00715ac1374e9184520bec2a38e8f8eaa1bb26efc72f09fd318e0428089010e374c0b88e8e899b104c631449d8116021c22284cd09392ff6045808917f937566ea816b02de377a6eacdd51d213fe632e87a29feb15fc2d14dd582e237527f5c055015d16a62d485ab08bd06fe0df81c10ba11ac62e881c120150f26209833907321ac41e4464580be06b43224fe981da096c05748fd860e057a479c27504ae06d411e48cd809e01e23b6c76d11fa23cc4664fe78c862dc247ec4c9119b0cbc13c85a48edb)))) (q (q (q (ReplayFast.packedGroup 6 0x8fc28d81c10a5a224a415c07b043a018c2d288298846205e14080d08fd71fac40448118d2a1f441f180af003a0134029880f847e09d410e46cd8f721f442b583e30c3e02d4000807f00fa020420f83db066600cc00f833b068612444078dd31d3e3a84057826501d23a9474e8d39073a1b34038480f80fe01f434a8243047e030c13f8281015e0c2c6ed8dd71ba2170c299c5210a66224a402c56b102d20061aa88108ffb01f404088090fba22323f5c1cb11191f9603e808110c620143eec1cb04a51f560ad86b48fa3159c3e88569119d1f462b4856b00fa0204407855f0396235c12986c319051ee62af883d0ace20dc641877f0e42020c03e856910560fc42b5880101021e0436487b909fa094a3dcc567106e157c41e8c830ef61d5c26f8569105613fc1a8882906aa11d441747b386260c223d7cc250002003462b47a786160c4418a86968f4b03ac43047938b9a14ba329c4e90ac21432002c0050ca51e161aa89048e0b10cc23146f3874a1a9235fca5105d2253a247cbc906aa2eba083c107091d1aee0748c4a8d6b10fc24b469583721a52356c04b075213f41ad468189560c7489341b38366080a325c23b04d5153602a80aa8a0f01fc07e819320e112d629081f6824312c40c4400380ca018c0908003220634aa15fc6710d5a074a001c003024201941d283a71d15048600182bf07420e941d381211f75115e2568458864b05d405642bf82424514001428b8992428212dc43508a5048612d839b0242000c031828b0f8e04cc46d8325057e354403380631aea147423584d511d211746e242bf87364444099839b064a11dc22b905d2242009c00b8623096a0e0c27382bf0a1912d61cd8133064a11dc82e9121018215340318d50864b41748908027002e0e141c0911d064a139c86d91410c0a11f2192c06700c6236c192851d1ae90c9646f811502261ff2145c1310f8d096e1cd91210242000c0318027002e0e8c12d8131064a0a2c1c0838319de11dc3e684e72222192c2868623057f0afc177428b84b604c43d7800307c60a2a1f9c1c50a0d096e1f9800307460e941cd912100c612d482e86811a2a0fec12d46818736000c1d183a52242018c01380170706345482e80c1002e02bc2b7825a896b0e9488043f380060e9407c8041096a0fcc235910109aa1a041d183a500c6370c87c83e708ba231a340c4d501b6023403e83a3081a0e94065806700c601640128ff70ae2158c11f8d791b86362487c83390d02066c87543f38006048425a80db00fa10341d2839b224203340318059004e11dc88084d521f2066c22e83f307b211fc25c86e5029d0fce1f986b4896b010425a46b5804e033466a80c10a9b15340d444b587360e94013801707020f8c06d807d081a030403180592202135487c819b035205a4856428b81ca0634206805905150efe82881f6826f12440b0412b80fa020c6fc412587423eea090c06302421c146cc4121a23e000a06fc19b08ba049a001c12100063e341d78f8a800704840018125019603040338059026e04cc07c87af0d6a06a426a81690d760ebc79d8f6f1f8a037c1df819b0cc2420c09586f7024e12d419481530fba056c75b46bb8266019c02c8f3d1f8e3dc47e480e1077e066c60946b5826e019c35a8f3d1f8e3ea407091308d6b019c1d78f3b1ede3e9c06f9130826f019474083af1d09049635a813702491ad61cd91110d4b44ec1d583ad1f8d099e108850c824b135c09280630cf2032c0608065004a06a43118317063a08f410886a5075e3a047898e3504ce3d6a352c0651d0a3c547ae8e3704cf04cc12687b8824b018c33c81250ad204dc12dc0c10f3606a209bc39b22423372092c39b0182005c0568265015e05f418e91350bae175489088c519a1000e09080031dae0ebc76d4003824a04841d7800301ba00ec37980651d090496001812100ca3a040c680dd007604da001c121027a0374060806700ca008c00b816902e205ac0928f3b1d0238d475b818d0156057c12382f10006277412d8f131eb643d40d686be8007008c0af82f100ca3a040338f3b1ede0efc00186611f4e1aec47e8e5d1eb504960b48121075e099c0b881251c6d199e2518402824b049409086670182005c05680ab0ae2008c0b084a300c619e41fa8cdd0c45199e0608017015a02ac2b8802302c2128c031867907360ff4890862284cf05ac75c41258242030403280170d4a199c0b4816b024a0eac1d786b51d263abc05680ab07ea099c75a8e990106102c3c28e46824b38d40928eb68ccf048406e803b00ca199c74086f3831a04da333c121027a1a9406e803b00ca0ebc35a806d0cce1aa40d1818d0316391a35ac1251c6d1a9631084d90c3e048409e839b004e008c00b808d02e21ed418b817f207a13142488ff70d4a0eac35a838108ee1faa35ac171027a03747d683e70f4d1a960328e8100ce3cec0c6813d01ba032c18b800306523e9a25ec18d0f4904960608023002e05e489580aa8243018c6cb8121097a35346db806300ca349c0c680f90262049c84586a7180219e4060801701ca068c092816902e205ac6868d3f015a02ac6268fee8c0f05c43034681810206c4324460781ae026225ec06300ca349c07c839b09aa36dc6dc819b0d4a181c3d988ed228e12f46c68dbb0a7614e447388e90422139c888850c897b) (ReplayFast.packedGroup 6 0xd041a1833b0ba23f7430c80a5080d315e3078c5709522b6c62ec82b14c1315e3078c4b0952136446f8c7918dd314e0178031048a033c6534c4f85ca2ae2625c027189531362108ca706761a32625c0cd194d312614c85a2987f30fc2cf4c478e721d8a61fc421050230fa620c3430676142a61fc2450066329a617c10102c130a614f84e3204d30962738c0e982707842894bc9896e2f22607c5f30a512f261c78fca975f045c08a8924963b0d0401885f5161b43242344a4d8be2305249ac43518f640ac22948df91be3052481c643139923f608b88ed822a2442474c63f11bf16cc31143d18842168a11cc3d10471218613f90b287a30f4425188e887a3022c1e883cd11da02a418e815911fa091446f827510c123fe6449033027523f601281b5053209ca476c4a302b623a67f1849691cf0e3c29148e38ebe1dec2a448dd86a6404211cc2390946125c251860d0b72237431148df848a032c01a48dd84b2169a459c4970b721834651429586da0eda11cc3cd1166128c18a823902ba0f4404584d903520304052829491b71d7c3bd48d783521362459c8b302be00bc0118245078e429a467c2970eed1bc637882fa918f0b9455e48c58c862d2a45dc64316d509f60dc827d048922ce0618245005e057a431c5f10c7d0a5614a803490c3077c1394295880e015c14a8272907b0b9400148378866330c3bd482f8baa188a415c64314c520760708a4c902f183c863481181ae2c72406c195185d1f9607090d48fab066c63047a78b9a1e9a382c5e10e09192e2b2864a8fa3010c89e47b9874e36b23d9c4a9161905560cb81548f1b09e484e47778ad2169a3bac0db181d1d860728776851f038c14746c780c21dd235cc4a50fc91a5e25087d48c0f0104303468d8962444a2a8c4a50f1914ce06a87608a5b01fc0418c49188e020462090e3187e44a462785c50b7a14ca249c2ab0f6509b62b08cbc83d30c640f4412b8aa21a5a05dc27d0d1902e62b5855f0ad2002c05c80c5016202bc402801f07bd02e62b5855f0ad2002c19983db100a007c059400b8a5a1ae405740018abe0002002c05303dd000605c807f00fa020c0008dd90102380c0058e3b0f7215ac2b3869502560014067823f048206d41838df11c4a09b471f8641017509b6041807d0b0e38f41368892817718bc48181cb1039001605c8001000a01f405c808101060004701856b0ace1ee4061823f036a2042002c07d010638e40028e32816b08fc14082750b49001603e80810106380c2b586950256020c03e80051a1e018c05a8c530a62224a05ac07d01060204701807b102d001605a80bb010601f41d280050a3a38f215cc33307b610fc03bc33b08b100063dc856b01721f441f1807d0102159c00080c50a5a0f6c019801f067607bc6ff8e011bce38141ce880d00ee0eda000c7b9001615ac05c87d107c6187405a800d000201f404084930d8e20bc2108e051c16380415c8de7105620dc68342b980fa02047058e05107a0ae4683483d816a0034000807d010220de1d280710cc241ec67a8e08905f02e4040807d0c3a1ee43e883e3001615ac24986c71c0e443c2b3807b07b600cc00f833b01a207bc6ff8de7052601f40408e090b4a13f4143858d120618b46fe46c780fe01f434a8647019e108411f8241006607041ef815b092e37446ed8dd70b8214ca323c33307b600cc1a08cad0485124e32387b9017201f404087d107c63814249801f07b6108470086c71a0e013c4174493817201f40408e050f7215ac3e883e30926108470086c71a0e20ac417cde70573203c15c8dfa9057084c2d2480f842e1692363c0b500020e943638070892701f4040807f1ba6159c30e833307b6124c019833b03de37fc6f38e0909fa116449a480d9166072c40646c7816a02ec60646b9803a007c11f80cf07b5191e3dc856b0d2a1b1c35c82810c8d1ae634a87d107c608fc01983db0842191e2b38083010214c444986b90c8d1ff630e863b0c8217043c0c307092d1ae63c086c90ff9191e271854881731ee400586b90172187407584d8817315ac3e883e3015e01340588169016a000405c807f010602044078ea31b0a05d4760813d0c8d203e1f180af00a6013400e8695101d1f960ad84988d731ee400587d107c6187435c80c501d20ccc1ed8033003e0cec1a0856b0a5a11643dc87d107c602cc2b381ef0fc91ae63e883e30c3a15ac7f580b1015e007400f804d00a61ae41ef83db019e08fc3f248058c3e1874400c15b0fd7125c2e7900a8fcb1f4430e807f0102159c3f287eb1d2e05d426c47eb876e1fac459834f11b91fae0e588008fcb01fc041807d01020fc474f87190e46056c85e86c90d9a1f92363c7d1010601f404088050ace23fc0e582530d8e1c841f8835506a2238c23a88ba8d9b01fc0408c888d73007c66383de8a5b030c062823f00660f6a005c7b90fa20f8c00080b900fe020c03e80810ad61b340058ea31c061ae402980af016642e407481690a591ae604080831dd6159c2b587ea8a5b3b046c2813d0d71002e36687b90ad61a5400580c3047e06d414d8567010601f429688118fd637c2296c0e90439002e3dc856b0d2a1b342b3800b010601f4408812b0a5a384441581b503de08fc71e804f00ae0a046878e2b1c7e317428d8c288a5b01f404186950256167413a8e3d1c7e)) (q (ReplayFast.packedGroup 6 0x39746ff800b10c227dc2548c4d89b2122c40b49f787be00cc00f833b03de3174626860f1396284c59e89f716d13136321860f1bae285459f8b6b13ef0c5c2558355039631a431148619bfe002c1dc8cad086a375c6268861167a27dc5b448618c862dac4fb8b3e902f312c0458ca718de007c07587a5102e42e405585bb201621841854a95952a2a3c539843513ed3a661aa8cc893ef0d544fb873708a508e62a5823920dd3a5e019823e8d43122c35083329cbb31042458ca69c8f0ccc71fc29707a137fe08b8dfe9ba717fc0b48dd29c7708fc1844e3982c2402a6ffc1690016183c4d4854b1bfd382e089893a9bff3174350c48b0d4126a6005848b066520162d985b70a511ff66f58cc28d43329c63784a909b22b6c00f87a485230584197830c80170a4430b861d0ad6159c2b486a1001637fc8508a5516961d1e5038b45168e2acc0e58535053e0b94872400b852215a42b5800b0ffa1d1c148856b0ad2002c35089bf0ffa0a4435083b9100a137c4d481cb1c1602545e383511c5f2314715c47b1641382e2b48b30935315ac50348058ace2d123fec2910ad615a400586a10ace02e41dc89f514d629fc4d48a8314f6025426f8643150211ec1bf8a6706a20fc471787190c5241ca323c61d100a191c21087fc9bff183c2f88863149a18ec1ed90b70682125c18285d09bc7089464046a1852215a42b5800b0d421fae6ff89c88d430a442b58569001623f4350475988f62c7a391c4df0ad6283c5098de308f61dec501875720c51a86148856b0ad2002c4d383b90522187430f85670eb2296c7058355012a0fc438c87230e5a1a8464082250fd605140b9819f0c3a1362705c56914a51d66148856b13e1002e30e800b1009149e2e0863e85af297451d8a5714a2138c2f68433071e15143bd87410eb21d7c23182d70a4d0a4670582909c4b138c708c29f0bda1952705c4a31346324a703c29b0b4d239e271857511cd32ae289850d06f632aa6f9c29f057537ae87385a69bcf43cc2d34c9389b2324c46b4dad84ce1a4a649c0f30b4d26f614d80d09347183c18b815b192519be14d866e900336b4531462d8a76426a17ec5f10c750a46148862d1bce0bf44008b4907722d145038ab303960a7c4fb86d705760b841728745169520066f38a5505fb0a44316880105fa37ac4e48801077237cc4e289cb134626f426f85f1039618ec3c2857320e937ce4e289a3137a381c4d94deb934e200630784a5062e200446f8646978f0fc4844850485fb0a44316811705f927de26f87551bd5278e170874485fb42841dc82fd14e227dc5498a9706aa025426e83f10e3a1d5c39a84ff0a6a14dc54d8a6908e6404454342fda1420ee445989e309be2f1c1aa82fd012a0fc438c872d1bd723a42a242fd8c1e0bf44fc4bc78c1e0bf453949e38c1e2a5417ec5d3091617c443183db093e0d041a18adb05fa1742459ca5314b627c452e809506aa14d41f89089213118b6459880113c626fc6f389e314aa18b45e34ddb80a602ca316c8b310020a4430788c5140e122c5988b45093e0f6c04a81cb15b600cc00f8341016607bc24b8df3060218b46f54bc793c60a4445989ed14aa20045d08bd1144a2f1c04a81cb178e2e8424583db0066007c19d80b303de37b45c5c35108f62e2a4f6c5ff1189278e45988011bb627246f38291116620046ed89a71c16268c1dc89bd13c6271426f81cb06aa122c3c283db0eb600cc00f833b0e5a07bc78686290a89278e4de89ed13ce072c1aa87850ec611c439c901113c5382e40089029c0f072c14f8e0585ca333666687849c070a7c17282ba9003129418b88009bb7376c6ffc11714bd37f688c8531040a16926edc1171bb537e63218a149bb7376c6f3cc4109160f6a6f1c4e30aea15126edc49f0522183c1dc8c5d15b6296c26f8a5306aa27c404a83f10e321cb42a285731865345604a83f08017002c18b815b030d324e24b8c618b72188a459c29109160f6c0198781a1b208fa245c4210b3d0a4618a860f01163454459878118c22b6c245830d052229341ed80270532169a148c291065d318618a8d1511661e04148860f18c2324c4624c619a2a1e0418a88b30522183c6498c609baf240c4e54c938116127c46f83db004e0a64649826e8523030c067829107b609bc00f80ac9b5b15d452e48e98ae6167a3c0c8e91b5a1e0446248e991d236b62e98dac91d3375c3c0c3150c1e127c6d688e90b721e026ebc8b318c331746308dd38c862ebc62e4dd18ae60c843204db78d7609ca6d6c49f19453626226815d092d35e61aa9010916712940ad88b29a2b0c5425182391002152a661c4210b35152e11c83151a2a08e42a58ca30b7613641878cc3035134561fb8d148a9708e404583cd0946152a6a8c3531269345614b826e8a970c5426c8ca30b760c242a582991a2a0a1c2d14d158532378c0684ca38c1e328a67ac6090bf21742677c2970b45337612c85a2979315d45e44cd1896e120a03bc08b00ee00d2661c161018a00c46534cbd8ef61d5c84c46199136212441e886c847308e430c8c4d989a167a656cb6318af190c5b04c3f8dde0bea30ccc3f18ae0c54307861909522b6c462c8c51699315e18a82350c1e315c30c84a915b62ebc3218c61822e272a30cc3150c1e18642d98fd88c330c5411a860f1896305431f8ca70606) (ReplayFast.packedGroup 6 0x320286ac5ef053e1b123c2c1cb06aa1e148628762a18f40c448250c58e72096a861c1cb13c70a7c26f84330bde16c436d89e2988f311c48243ed8e3e0fb24f7cab11666294c2f78439053e27bc81350638c1e418a32fc65f0eb53c462f78f10916722cc3c249e393c60aea0abc317005e055a85fc31719bd33ee0458cfaa14f0a6c2d2508b853e17bc3af508999e604b401782b30efd421e2589062a0eb07141635073868e1412520c5e70bd22902831c56915b5414626f85468d63183c358877ea0931b243b24fcb8396419a181c2b106063f2a81bc4df09c62d92267c4cf079a126263dcc7b206742a42a2444f8066113a815c53719d1409e4a88a0515620b8c811c1cb1be51c4e389801494cb0d4c5324de385da1d1249ac3bd06aa096c49a8737028a1d546f1900a9fc7183c3bf900b005e3f8a7f7c5a704260eda7f1c033089e06fa7edc35515193f2e8178281047d3ec600e8e389bdb2adc5ae8a59169e37b414f8f3b8bd63c46219904a9e1b159c760c6b70a19215630788549d7315cc25982fc888f111c67a4eb7883e0cca5f5c3170556324c01a8beb01960cbc2494eb59c7201540c34eaf896615142b982fc9173000c45c4cdfa016337c18543f1849a0fc2752c32f20453a8e20f83da9d430d3c8084e9f8ae618ea74ec58b0b3d39760da8bc89cab159c88c4e478ace144a71fc7990c0538e60c1818701d602ba717c01d00660e026f6cb25069e2cd26c4c1e70a251afe35f8b2c9aa3262c49748278006209a668c087004230a2620cbe306112fae6208bea9927021c015877e93172f544c5400b80160ff2572c5dd0bc6177c5724c4d8666107c21082fc9897048c4994c41819608fa614c30b061a02245f14beb862e2f8c01a815782ae1dfa5f1c2b1056600d25ecc087010a061a5ebc5e30bc22ad24c5cbd7157d25be4c583bd12dd2f5e171895e97ab0b94174893c979309d411f4855861204ac2e8483d90aa20f44614bb1886211625d5c56715b52dfe21c8cd096fb432c1db481786760f7a391d10b0f311a862b58ca280ef002c3918c4b094e1a841ef80330062007c1a080768eff402c185827f047d1a8625685690bae27dc65186a08e43173418446a1895a15a426c86a1102d152e3bf87210a952c767ed860295cf13b40eb850c94432cfc04a8a1491af17742ef8bb08e47002c34b843f09423624391856919251c8e35083db0066009c00f80768d43031446b454b812a0fc41a384588473128421f805708b102e62b38c408017002c05c8b488017152c3918239001615a430786a08a971c8c2b482390ba6152c65148618ace167a391c00b066608e452683df0686108460780b9163a38bc5a18b4d168e2f245a0448b8872288211cc0b90016122c4308b4b0e4602e4559829f21422d1c27182e500162d1429a8ae704721d1a573c5e316860ccc60a85f916822a7621c911a91bf1e5c3014861817223123f5c32f06111c2614b82728917295405cc00b0e4602e40058c4b0116122c4318a4d064e1c24199448b891602e4005860f10c215a411c84a909b2205c46f83170fd5218624580b92142002c1998c150bb617e44308a5f153a231c5088b6716da2d7c55e81cb09ba10d414f90ec953b2f5c5f58ae717d22ecc21984dd15270a7c827448b8172002c549872309152a4e005860f149a0ccc2b482390d41122e00580b9091615a4254823918992a36459909893270d4c84d88b3a0921d8a245c00b017242841dc833307be033c60a8033003e0cec2e185db132607bc11f88b30916187c8058145151a2a745498b60953b24d41aa8a95822a2542549cb5d14162cd429a81cb06aa3c3a546cb6516b62ae421a8c2918f529a631084ab1c71265e2198bd2916730542e188b30c3e402c0a28a68916742843078997152a22cc4d34a6994b629640878a52932f0c5c25588de9327002c430c3330ad638fa391c5671cb91c2606885691c0d0b5e3108406852312c481b42398ad2002c625860f01160c542a5823911be0a62087c355126902e600588610c3a187c2b580010172159c2b4833307be102421080330062007c1a1833b03de1c2423d8c0f08e204b416b829113261c8c4d4810f1253072c08a8928821f3c347848ded1caa3c2c087811501b6066c22e8cd68e472f645d58bd517c62e4c1a7872293272a345498a97150e29a44d48723896e0e3c7d8429185222a7216bc00b10c215a41ef801f06661c2430e847b08e20d0c2108c0f0ad600cc2b381ef067602e430f82d70522264c39181cb16fa2cd45998b3917922c7a391c56907be0d0c1998421181e17fc2b583b9140a0d5439149938016218430e861f0ad602e42b3856907be0ccc384847b08e20b5c14883430842303c5a88b2716ca2f245ad429187be0ccc0678033047e00c41dc8997132605140c3829093272dfc1aa8935022a264a5bfcba71aa22dfa4cbc115132d0b5e2b4833307be11c41a18421181e11ec1dc880105ad1c26430800b0ad218742b585670172187c3848c5d0c8637fe08a895e8e130ccc06783df006608fc01883b916d60a446568187028a24d41aa8b3e8df71bec3844b7d86aa3c443148f0c90c3002c430860f0d42002c43085d31946152c72349a986aa0d4c5be4861a176002c30788610ba626a42548ca30d4131a621a835308a527de30790c28a9712c42a548618016))) (q (q (ReplayFast.packedGroup 6 0x11ec14e8657013e03d45af89a904b61cec36d869305c224a415d40f58aa20c0c03a8657055622cc04f8435062e12ac1558bd901ea0fc40a2882687e3285450489fb11a6249a07ac4df039611841aa89ee813f027c0a2831709562f64413409f8cae2d0c1558a91168101d624385510b9e028c62685c3062e12ac3078adb05220c0c23d837f0556173414e83f117b2060c0a283050d5640bc431874d0ae6167425983450e8a0b8424588b901a22f8c04f807501e9122e23d848b086a10cc5bc8a6f144d122e26f847b091631ec1de89e31665122e26f847b1bd9121e2e780a3060615445a183f1090e2ee421c883e890f0c0c18b84ab0aa211ec1f88183060a218c25983170956060c0a285cf01462d0c41f843909162e6c5c081cb090d20fe2e780a3168612ac18b8183028a22c21f8c31709562f642e184d51152218c00b83051c710c0e1558a5f0aa211ec1bf83030cae0aac14e84df07e222cc21a883f1482412c1aa8a64907f29d45458a4910770d5487348279d4a0a4c2d2828705020c3232bc5cf09560c5c0ad8cb70936130c1ed801f1c710fc61558a5486070aac2e1829d0b9e12ac18b8303014631341f88a71150e20fc53f883b148a0d5421985ef2096137454b86ab11520c140c143f18b9e028c23d82ab053a137c1f886570e8a2384170882691c310d415584df0b8611ec18b84ab17b222a40c18145060a40bc4318573096631ec1de89e314d922a626a8bba8caf2a145218b791e210fc626f8a6b14ee28fc4fa8a7914ce17bc1de843906a219547aa875b0e320fc22a8c5bb21c5028e2628cb680170c5c649800b08e2028c48684ab11c242ea051c8e50016028c238846f0aa20c5c32b8551062e324c264878f0bf223d421a8935115123d625588f51935195e32b8cac91cb002c23883171926239446243f187e22412472c8e5144b12ac470c4c919361e3a2a8c4c10aa1028e0058471014642ec50980a319be23142b4860f0fde32b462e81cb08de11841a98b2c88c3311c12d40a3862e324c26485f908e2226c5dd400b8016028c2308317118a337c656865721751d6618b84ab02b61cd67d8877e890f0d44243446188c242fc0ad814508f62d7c39a89a904b61cc48148b550872121425b8b748e6b23845e74461a17e056c18b8a2511662b0c85f8145062e10e423084b7152224d424287490e6a096c1a98758952310e44588a5488c310e485f8145062e1184518c935167d22ce5a784df11662d0c21985e7166a2adc5498a5891672e9c5188bc115220d5421981cb11652b0e5a089351665289618b82ed058511865128ba108c23f5c3a4875717162412051c00b20c6028a4d1c43321b605140c140a3862e324c255860f134615a487187ef12fe2b0c0518cad18ba226c5098b57096e2e940e58c930ed63fec639497f8ad20c5c0ad897f004a1dfa4d1c5690c1e1fbc4d14ba582ea3fec26c4ac38ad23fdc03b841f18dd268e54f8bd1022a26824bfc4ab062e056c4d1830b201640742618f3491c32ee456b86d512fd234e25b90da8dab12dc21c90da88c307140e58a8305da0b02229c0c509a1002e18b800b0be2114c36a85f12279114e2d990e280170c5c005846108a61b565a58b730caf24d459e4453899e0c5c5ef8bbf145e2f4c5d284df08660d5422987370e5e14140e281cb058e2a3a230c4cf062e324c2e98fe3028a118432b88e11162430c5dd84b3090a1d2436a873504b60d5481348b196622d245598b411fae137c87948a9a1422eec46988a9116244d24f1c4850e921cd412d83531586436c4b146578cae238621a84391681195e18b847b06fe133c2e98fe3028a33cc6268c9311c2278c44b8abd16aa2eec2f7865712b9278e18b89352261238623d8b3111c22acc5a08b21077a0d448978e7888c3133c4f1846094df072c86349e396be2d0c50581cb13c5118618b84cf1926378c5378a8514f220d452183550bde10cc5dd845309661cc439e8c4b08c12de61aa8b788017418c00548419776132c06880a321490a46193858d0c79002e18b8c93227a1ae487185d90c2e0a442558b4b16e62d5c26f8abf0bde0a7c845904b0e920d1c00542919502210489d8145177612cc24287490e6a096c1a382911ff544f62678b60a2770c5c185900b203a3cd42658bbaa0c70c5c2559062a187201c44b88492186220289ac5371519278e55b89e3169d18ce18b8c9309560b0c16382110b4a18cc64d46578966195a470cbb911c22b5c5dd85ef0966195c4bf51319bc6294a897c12312a52de61a98b78977712ac64d863a891710d424546b9886a10e45dd4647800621b2267c317192612ac0ad84c506161dfc35c89a3064e0094323901d099e0342880d0a91fad124e34a8492a18f431c15d48f18ad223c2278c5e3220107fe27881ff0a5d44b60ad830aa25712cc320512786ca116266fc31702b6337a74fc4b31d3d41ce3ab86d5057616b4839845897d707540f18bea890f24141de875b2052121a890c1d503c600d2005c56900160ff488fc4b30772120a88ec32f050e0a0c2985113853e17a43af51118ad2101a33ac675084d443e2c2859ea217438c59c4cbd997a4142881c2e712a5440614f82e50caa412c27d8797057613f430150ed853e0b9487650f3a1161d22873c5ef209541d63ae90751bb9438e2b489f6a1b717bc32b50d98772) (ReplayFast.packedGroup 6 0x13a42b3826d0aba06d445f4935894a11340ac81571253129439a849707b6056480046b98d72265c5df490d8c1e0c5c32b48f581da169a0fdcae917da2ed45f083bd03f5239657e822916e9238652782291535234e7e490f91fa1231e1d183af1b2d22fe2ae8583047922e628685cd058d05e60bc862291670ab41578034907b0c6c1b4883c9163168c454c0c3018a166a43fcd2f08ba36ea420c6570b4240ec05e483f95f60c8c55f483da1020b1c156803490772af42ba8aba9003200452f48278152410a3d7c96116ee0ba4531478595de0c8c559477589562b6a3b3c5650c16188a3acc961022a2d3239dc4b118711cd625284948e47113424b46d994b212dc52b46598aca0c7430586578956188a319c3170585133e22583da87e33fdc63783cb1ffd03d641e882080eb44cc15d400b8bde10e41de84b70cb201d2002c00501ea002c2eb84ab062e183c23a846b2112438c311873b0e6a2f542678bd707e22cac5088b3b0a760d44391860287e32f5c18b90890bfe0bbc26f86d907e2195c4f78e630c661d365918aaf0246253a1f8c88707e11cee0ad869709aa423a39ac41d0bfe0bbc52f8a59147624bc52b86570db2048c73146d99d6e01da36acabd12ba048c5aa465789be0ef44f746338a762c7484844cf8bfe2f5432190bb15822854597829f0a763f2a1f8c3f11415109626f9090883b17fc6a882e714750c3611284248433056c24d415799b6126a002c60f0956002c2eb83170c46438c002847701ea11ac23a855102ae173c14e865708b20d1c10c8a61061a051420e90c7217510760e58a2b145e28e44fe86d512550c362558317061a1b640c3421982b633aa0abc0f5001611dc2a882ef062e11ac84485d721c6001423a84ab0432056c15890bb0c660c2434a841d0312133c8698156883b0c5c07a8005001611d423584770bae438c10c82b1217618cc184855105de42240d384d502ea107400e80b4883b05a403c8735047e07bc1408de91e02394c77f8ef71aba3bec78180db033a107402e813308ba0e943d74735806606d41c18de91ca63bfc77c8d5d02661dd2319c15b0aa20bbc1828307065e033c13c828705060ccc31988cd0441195e00580f508ee0bbc23a80050c6b0c1419782790506122a212c3b90a910c16061832e856329840e58a12843312ac18b8734800b183c255800b0bae0c5c31180f508ea11dc17784250b860ac414883050d5618fc31e820309aa16740c490d3000a0862182c4250b86002c23b84ab11360c5c1828bd91152060a212c00b0bae438c07a847709560bbc23a889b062e183c3118c93084a0c2431a84d50312434c36c84590cae06d400246d980aa3fac1c180c31d2d195e2e0863d0b3a088a31ac4ab1941109600580f5084918ce7738f030a863bf2212c31708ee226c1938425212a132c42f90a71fb910961938317192622a426a8c950c6a01dc21245519316298227dc4df0a8913c62108cfa89170884466821a82af35747298ee31dee1d9c75e40f58016122c18b82ab05860b1c0ea81e30bae0b840ab8c930956183c23a864701e9133e255818900a612ac0c480af08a61362245c60f0956175c18b82ab058e1dac0ad82c302ae324c23582ed040e2fac013844108b20cfc2fe85310b0e16242688c9681eb44847ea84590c660cfa051c003117d01d625b80748017002c2ff80f50b9e0aac24590bb1692028c27d448b81ea0aac2dd829d0016137c24590e3099e154432b843509e227ec3c28ab08caf282c55b8b35039638122a8ca591476294c21a85e3209d133e2dd90e30cad122e26f80f50556173c00585ff118a21fc051848a81eb002c2ff80f5217603d40058df901ea002c2a8873b099e17fc25583170c8632b462e86d9039615a4230834706a60ff4597807708de425a39dc5d921c60c5c66f86d98bfe190c5188cac8aa303d44f6800a899f25fc3ac40f58016133c07a873b0aa213ee52f8b5f14222af40e588c7053e10d42f182bb0db213ec862455181ea133c2a889f1141627ec21a84f08aa3133c18b8c9307e210d449a874d09e221242a88ab089e3137c278474d94a620842a843f194b22adc1f882e5053e3f2a39dcb4900160c5c64984cf01ea137c2454551a1c615a42d982911081122e52a8b43140e21ec0e58a251682178421c90ed156503d62ec90e3099e0c5c64984ab01ea122c5af889716762af41aa85e304b61ce43d086db0c0614d429d8b6d16564284355846f0966132c1938b550aa2257236dc2e712b9122e18b85d921c6133c649848b126a2ac42f186db20ea1e6430182e712a11b6e2ec90e310e612ac18b85350a76442c58f90a10d5611bc25984cb064e2ccc4a88551992a268a245d0e311062cd41aa83f1151a289404f44878bf22eea1f8c8830a6a0c0c5ae40f58bb2438c5a18b4910f62cc455985e3220603d43cc86030a6a2d1c181d0a10b0a1aac26585a5064e26f207ac3bd09be0c5c3ae87330ef242446408b21044a11bc8058b41028a403204fc43508662d3a03ac4392031002e00580750b76438c15582b30b860a742e7809f0cae2d2c62e8b73195a03d4509409f81462d2c04f8b7306061324586430389be2d8421a80f51456287c41d89fc81eb072c23083551679027e5398a9b148e2a3c1aa84df086a412c2f785ed15120a2c54c407588e201d418185c30aa2)) (q (ReplayFast.packedGroup 6 0x3cce3048622962f02240458b169e630c640ee826a9e23095482485049e0f084c3bb4ef9877213ea540cef915013c0607788cc9dff021c0684efd8c2e169a77cc35514e53bde2d682ba9de7190c4924eeba0a613fa773d07b0df1319e06d8ba107ce319a772c19913dd2a460708a909d7b0f9c40e4a6f8b6e185c5374ea58b1a16824bbc4c70b3d24c64988919022e25da74bcf2d1cce0b647bf4c318bae0c746184e798b1e14a2571c01d15c5398e0f0856f0a19131e21184c69cbf0bbc10d4e53941e2db41148af69c0b0e1c23a83829bf7064c0c58d189be3175c30684a10c4537b624f84ab02c113c602684f09bcf268c19d80bc8cbf10d426f835509fe0ef432f4db9a02210cc8124d5d86460a8c17a47f388721fca39dc4ef0e75354e2b685129aa312bc22c4c5b8afa316a6a5cf770a3a3c82691c95f12b614d487f895899f72dc457b8323157533ae06a807099bf0a041224cdb86a213fa668c5af08c5330e6618f390a323cfa661c51d0a363f0a65bc9011036072c42142bf8086093c15f87d0948b0ef45224ca1805a0e0a64bc0fd024d324e20f84912199322e6dc84811b6931ee20f90cc8d1f06fc3474c75807201ba639c15f188f006c6234c4b85460bda3dac11f0f69311e0188382856b00cc01882b5067d30f661e8f2505b23dda61ec2d305a23cca61cc0511fe52fb65f6851d1e0e13f47d04c13863a15943ba4bed9dca13f479846fb86763a8a2bcc51907321bec2bc4b8b8ac22e2a5f5c05d00be0b7a5f0c3d318e92f7e24f84c5092d2f4e2058428979f21041944bc186260b1a5dfc1e51ca92ee620f83d8897312e40a9907d0e9d2ed6277852a9533137c397875515321402377c0570e4512163778484974f08941268a44974b148428d8f8c8d9f039c214428d81ce0a3421487010d9d2e8620983390725090607d818b02a50706120823d0382155a5cdc101026d2e2e274855896f315fc2ac46b589421ad25afc7c705c621225a7c6fd06b5056e2e185c102b632dc18b8c3c896b056c185c3170615106e20d81ad09692bce2a983da95d30dc487f4ac3826604c46a94ab786e20eda0a1c0e101ca050a54dc29d0ca92a6682881c5044a09aa54bc56519152a4e2b3837121191f9620687e493c704c4549473b8abe278a252c0a90e750866252821891e312b44784a6b8c12411a508c56f1825192e18a864a8fa303643e84789893e29aa0acc4a502b107662b781d88af70c4c508411d80ba0472200c0830af5068606e81a08013017400443ff880218741ff44b58a421e2425a4a93831a27ba548c3ab007e01ba547c29703ba088a1eac49f07a92a2e2f8863b050e218a160c31903ba0b024fcc567221d24ee2858ae706e924e618c8622925b0abc16146198b162bca263c27b21390f5626284d88233379c2cf40f580aa05fa051c5d50ace028c18d81e50c31028e05184b107aa03d41bb811887ab159c6f5859f2272142c1fe84e9198504662b380a3202a169c14d8deb0b3e17541bd8ae708fa03442c383d50b4e0a6c6f5859f202a03442638421212a3fdc0bd8118880b021404584049253021c045849a87ab0bbc1ea80c3052601e411143d585de080c1ea829b043520be4178a5890830a4c2c485a4905f0b9455b437b8ace0dec6c447fb862e031c1978cd08147159c2ea80a3063a078430cc50d0b8a195a2a8c29b1ff513c607480ae86d313ac1b4850a8233210432b82130231028e0fd80a288ab144c28684eb070107ee2a8898b083903d630c88208147028c65840b98ace0df46c440a3905e159c3fd91190422081410981d7038a0a6c89c8feb12720df41b484e701720a4c545845508d614bc2e1832b125a05dc26a812f021230cc494900109e2028c0fd80f5114e3252051c6430146325449d87ec905f159c3fd91190426084433b8939095e20ba4cfc643114d1fee49c84af0ace1fec4bfc50b0b96116249dc8ef11b223dc429800b121d1fee49d850912720da410982110cee159c2ea86570536079c10281d7038a2a2c05c8a39052602bc33b832b08d624b42fe812f08aa13542e88c3312520a7427887fb129b285485d8cad15fa2b0472f8b3e8ff7190c53082bb0dae1d543fd90ba92770a4c14d89390ace144c286837d09da080c1eac2ef00f2087a05cc293053624e4545856709d2143405c897f07aa191c3eb80d0925b05fc621892c927324e43acc75918b924e63218b4b1bfe3172496c17f149e051449c8643129a267c49689f912752a2e2ea8567121920f61be883c83b313b40ec850c950f09f4295857d0b120912542c5c50c4529fe211859a94ef13b452047fb96de284c57d857509c61fea53ac31b031129c62c18a310b4529be2c1855894db08a41284a6b89823382532c64312c1293e41c8d231a95278e2be85588173278c47980b8948f02ec2984a459be23bcc1258eea9483159c2864a3f9e863b9c1278dfa93eb22a42d24723811627d20acc1590e4528e613a8240946309d413d8558945f138c2ba8e90944f3d8c70a824f1ded289602b850a93fb06d412140b992fe27f405c4a1185560b0a4fec5670b020f4413649399296267449c892b13f308a447f49f5867600d24f7c0f9024d278e27485670ab215742c080b981720f62458c0ed116126a613f824491c323844fc49a399aa02f21a0c34107b1265e143859a92ff) (ReplayFast.packedGroup 6 0x24208ec4e70be614bc88c82070d25003e007811d113d05460638328824f170c3c9411d803202fc23d80788043022c0448f590a3a3c72007c00f0042049c048851d11290246063802b0406032404480871ad234dc048859b012617341978d6d06220bcc42c4091818e00ac101808b1ae6104c0428d05010e34dc0448d6900c204746bd8519120e156c2b28563102a23541978151012a02444068d6c824f031c01582030116022409381551ae604746bd851917fe241a0aac0290a3a2424428815508b604b4045808917fa1f9c48381231cde347a0aac51d011600b400c808911d611cc23688b7070a0e7c6c08dab1b66104c19c85430af1049e0168019024e1474484815511d611cc23688b7070a1ee20aac51d10a2022c014808908b604b40aa87e70246347c6948413067225220aac3a30fce048c6954151810e34dc01480fd02a1049e063802b040600a40938151a1923472093c0c70056080c0458d730826021468280871a6e02246b4862500c203f40938d770c7235b426a8d751a92036c0b6880c824f021c69b8193011635cc19c8413005a006422e8481097e1d443a7909f0c9a0e4c1e1839b073e0f8c1c18d6e8127022c0448b14811f2e8c063802b0406032404485410b36023c049811d0a3a2144485832310c904766b485431af5024e6bf85431b4d023e063802b0406022c6d08d291ae6330c16c885080f705b40d1400f80f6003c88e407b801e1454010808b010a01ec043889f1746024c636808f19fa34b46948419067234ac03080db07b9024e08e81270fae05440aa8089011636140428d07005a006423d8385012636020aac1270fae022c042802d0032021c1798cff1a8211ec1c28d3d01270ffc3dc809282a3049c3eb808b005a0064044808708f6127c1c2849b0b9e1ee4188885a824f0324810408fa0b62e8c08e8515010a0224043808f1a2635146c382f3024e1c0c83e816f02a1049e0458dc10672104c0168019072a0e6c1cf81291b5d023e0cc8515011600b400c8089010e106422e808f1a823614179812707320e5c19a839b1b5604a623b8384824f022c0448d85010a343c20c806100f61c0c84f90b12146391406c8d610422363a047c515010a021c363870320fa049c0478cff05e603f40aa41278d8e1c1c372900508ba10640cc8089010e34e407e84810252141c19184be811f1454363909f08320664030807b010e023c85180db1a8504760458da1010a342c016801908f611dc1c287b91b3a0ffc049c3e91155023e0c980fd0672104c22e84810faa1b1c1e487030e0e41f4326900502aa054c1e181270456023c049811c801f1aac00781498e8a227a021c089010e0c4c665400f80420c3c0d885d305a217dc312851500c2031c05f808500520224043849d00860ca433c82f1040e082c13490c9001e18e460785cb0b9a1ac418b81a9080234e40a48d8a880306bc69a8d67029337ec200400f801e021c28381af1a6a35940a48d1a8a0f02240438d391a3e361c0a4c6c70292055224ec6790416021424e8d0901ce344224ec0d901b63642021c1b10672104c030808500520224043849d1a72341c85086390a62081c6ac80432192141c68f449d83620ce4209849d0cf31614298449d80c202140148089010e081c10590c904d2127469d8d091ab634840218506893b0214405824b0492340a0d8c08b010a02246878d85093a06c41038d6104160934134880a836302240458d85010e350428a807b1ae614c40d886390f0e370224ec08b010a3082187c2d1121e161404280890a62081c105826910360c3c24e85431a0e35641278d7c893b345c6c9824f1acd0c3e04580850112343c5d38d8485a317dc2778e788043213c18780211b2e0b4430e87bc85a30b442fb858509390b4642982d11252021c69f80891b06032426885fb0cf221a446482f31b3d19e604280890cf21734155852f040e082c6af8269196d19e660086790ba213bc3c142d1818e17042e7849d0f3a021c69f80891b06367c18888128043213c18788030c3a187c01082d1223a0082464c0c70659214e0438d3f01163ec2168c0871a7e022c2fb82d1093a23dc31c8c8a8043021c69f80891b06008401680191b3e30a4409c2f310d112760448d83011636d46de85290a8613bc48742d18bee022c043849d0932126c16885cb0c7214a2401c84f061e1ef65f787838f06243a168c0291b3e214c09682d11a4d1e0e0458db5120240547e188d91fc623041a88da8861f17cc34985f30112360c04282ed061e082c10388031b1a09a46af82490f790c3e28a80871a7e02246c180c7003200ac6b8852f036242bc2e686b32162204c6af81ef048e0c3c3c19122902702246c181b1010e34fc0428d0d018e0934722878305e2448a401c0292192349c0448d83010a082c1038d8d04d2357c1248803024611c4409484f805a00646558ff3109e40547e18382909f022c0428d0d1b6a36a41f483ff0052234429b88ab08e643243e9884f1192048c6934ff3920214dc7e188c09fc700b400c88d9070e0ef43eb88f69f8700b400c90151c0a0eda7d8c499191623da7b1cdbd0a3635c2655c909005221443f390c91a4e048c23888ea984b2c5c0448d83011636d46de8543121e3094483456d8ada32aa7a1c9dd0eed337630f857f19ba2de279fc56d0a153ce614b856b0b4d))))) (q (q (q (ReplayFast.packedGroup 6 0x171e2e38b1491f3044408a89be80eb0a8403a45998bee132c2cc863a91e30db46a948eb8a6a439242fc41f10bd2356046824b147d234e141832891a3030c0d4456d805e00cc717856d0709141e28388d10226045c49b48d192fa044453e48c991f618fa461c323165d0bd62a38e8f05e907e60fc8997061122fe6228602916f158c88b44f589ea1a6a083c307020d22be654850e8e1315a47ec41df8ad6077c38448ad8afe18f2455c60b180d229e1498ea4912b24ec5738ca906ea3622443c58317b521de1aa84fe88af0de422b48718afa0c3a432c31d0305140e818850290bf0cec653485b84523d3242cc85913ae044453c4859822604544d548538116107c06848339066384c6fa82491c1121462ea90ee87db0ef41f687f2909f0c641578cc4908b1834251883f8bb224e241cc31b058d20d61148d5c904f0514644455d8aca08ec2ae423984721ef234dc3d3181519ce2b88826878715bc0f0911882cf103c0ce86f682a724f44b08323128d001e20780db07ce12040a9869b0d32059c33983c3000e0262419c8331e8e093477a4833849e092c77647bd85562f0201fc03f07561ef2418c40d073a23e2288c4e90a21204e14282029017153c401cca707b6128c24b47df83221f7a004c00907251fc61ce8bdc8fd306fc12247e78cd61c04070842c8fc7102c19b83c48fbf103c87440cd80c603323ebc18f0ded1f5604090a28fa70cfc72447cf820243c23e6c03d0f791f0600d90088f7b038403847b581ce10b23cecc0d00e11e4e26a84688f0f15ac14b8f308f072ae41918af48ea327ec500832314291d3e0d982228deb20fc5bb46e59696272c08b8a608d8f10144c146b188720f22352c4b107f919e62478be48c030f7413845818b02146c28e8ce48b03323c28c8c848af317cc2be8bb48aaf335c004855180220e4a283c91f13b604544d7449d874e0552202cbaf1c1626c2180c1cb14b104a610585a0804f072c50a40038abe009c2cf85811bd6169c00188711379047e1809040818320e4527813f026a3462013c0c10252009a060c0c1023e1ee412c8fbb0742371a12cc3a5073a36c2060c0c10006157c2cf85811bd6169c08f8dbb0d4a26f4094c019005a2c5c094411f8abe167c2c08deb0b4e000c078807900320342066c0f101a1030600780278abe169c0018550802f007401983848007157c031806500ce11c400b859f0afa21b400182e1004e135442f811f0f9a1f0461e8e851a4e0ebc740402780c643ec4698dc5074e3f1200bc0170d260b843234017896611c406084010abe182c2e08017095232ec56d84d9093a06a40018b5f063620d441984b71089005e259855f0b7e0334013840507b2157423880170b4e3fa412c449d918622b425b88ae84b317cc2df80c10046009430282591bda135c255811f0f6a1f3474942598abe155c2ae860b0ba62b6c26c82590352243445f44058b82157c305849f15b6125c26c80c1226d10062af82d58afe167a134c57310c105b618d84af17b1008604280871ce5003e0078021010a05b42558a7482db09a4412400f84d2209401087f91062010c42c800f162e07a444c82291015003e0218859011205b4007880b0e760b520b6c085011205b2007c00f111e14d444a42d584522262134c021001e022c20087d7093a0b5428384050ad209a447887e30a761f3a283c111093912fe4cf8bfd1131101600780890fbe1f4c1de87e9162e101216ac08b010a021c16a8e9502e2376224ec021010a021c0bf87f8880b1f8c39d85350fcd100615b8021065b0214043817f0f7d09a62568377080900861968401001e02fc0449015004206a413483dd093a12fc18b8825111e21dc29a88950e76022c0448887111e202c42c8899039640e2174c82505d21f2a25fc0bf035212ac5ec449d810a02245f843dd803200ac1ee4269817e06a4010832d003200ac13481ef063a400a134c021202a0cb4200800f133e2ff4044808504d2022c443888f10ee2264405882503962912010c567162e175480a8401001e02fc0458089035212ac486849d1e660c74300888710b221dc44c880b077a08a47a584d5196242841058021112912764cf800e865b032406380bf005a176402181a9063612ac24e8a6b0ace0cb44d18656893b003c321888f114e14d444a84d521411006043808b093e135424c43dd852e07ba1e4c3bd2066120a187c5690b3d0bce2b88fe085e30bb482d422b8b861734294416d83ba0a5c1344155807214fc67581498dea19aa007c00f0292227a0a8c4391c210526016801908ee11ec3d9838110e202461d386a4811f3c6c28e8f48801f003c047811d113d023e0aa800f018e0214044802b040608ac178808f0292084444a816d01220544126880a82a3357c28e8d568123360c28e8d68811f0bcc0a8800f02aa08ac58b80c9018e166c048808f18490bce00781550ace022404382f3113e0c442e185cd1b590bce00785d5017e031c17881550ace2434115802b04060cbc0a48211035222540428089010e05b4187851d1b060bcc6af430f810a02240438d691aae0bce1268d330fe10bc614b81548457084c10b85670a1a16fc349889e83630ef470d41999eca38620b6cd0d0a3a34120aaccb1001d0246063800f162e03242cd802b040602447b1411d8ace0472047c00f162e023c48380918a3a) (q (ReplayFast.packedGroup 6 0xef466c4731960a2bfc5818b0b06aa10d43988b09077a21b458390a1096640b2436c355134614d458085f910d91cc657f84350afe096c39890290f1e2c044d18b072142447c5384873877a0d5421a825b0e6e1cc43aa902909f63ae4241486d877a0d5432f8e9f19b112362b9878e889f00bc22743418b820d042468c0890af3ef47db84811d6521260118be102ba32ec1e9855f060e171c2ad8b1b0142199a390c23b0e4215723ecc3170fb120fe24f84c50b9616fc24a854f1073131431d4821894616d2403c35516411fd62798bb88f8f157c7fa47b188fa17e46708c4321251bce01188ae8c8f15a47f8459d898a2cba2c0c8390b9e3542274c35309ba237214ac4a1198d0956206839284a3173c22c4233816e01ba065c1910345019e26a90e080cb0c6c6a880638b9e0b0a02cc0591df5008e011886d112101662908f02804b15ac41f402390920164012802300ce018c10f822105120a5c03286f300ce313a032c807038a0164323802500ce018c29a85811116159c14a81e510e62084172829f05761b5c1e0825504a2025411287f51716243444b8a6d10ad016601284e901960194011806700b20c8442480250de63a5a065c0590642304444086470afe225c271802300ce212401280630a6a032c10f83b7111621ec67e81e508661cc470888208197191c01280630a6a2adc44540599092191c01280230196019c03180590a6a087c110888b0b3a17540f283b710420dc4172887b1a96045c194890d0fe90166323839b00461ec4065806500c601643e3832f0c72220c7cd8f991f1a399c6cd819b08ba1064070823291071bcc01247c78046019c0328e9718b63cda323c0250f8e191a436c02521be13a23e3c8490de70b9c3e344e98c86228a012c0230196019c032889b004a191c4368471110213a42f885f3065e2244424838f187a39b41678e5a89d3008c349889a804b11ec44d402385c2191c37988a321be224467f8881004617ac672847511361f1c43d86030f320be467581130fe9008e37988a321be224467f888105c2191c06580630046009467283b7113614d444582951e1a21846588cfd10e6172c26d85cd09d242dc2b982970e6e225c403823f0eaa151c2a28229077a215c441889f098a125267fc2e108de191a67ec34706e2404443d4ceb85c2191c23a87c710f633ac08a882099d712ac82e85d906361c2482388731af2222a379c2e10de6339623d864699c70c4c38446f38c86226a12cc4210c75049612c8dc7024a3f1a12cc6f304b236ea287c5bf0a1d048609084b10c3e101a66ac6170b3d0aa635d82a92195269632189a4999709246f4455787d601141ce833510623b9c1ad400d9c6a3efc1f48fae8013155c0068008891b123420f8340998b0c541844adf8bc22b7a661cfd508b132ae38186e306b9329e2b585a0994b10e45a14ca3889a112c01a4ca18c7a134264dc411085931166228b6890ff21fc6e44c97826604d46ca4c8f9cc205046924071807601c2645c89f09b12bce2108af297530574226810890530224414479580fe1e525cecb7b173a0d4c5d44c89a06a180a546c53515192a962eb8aa4990b01dc5da4c758322066c7284c5b85a639d2627cf9f174a3cb2622cc4f14b530ee8038ba680db00ec06e813d00d930c618c81dd059115be06e80d51bc107ae25485a7080603b41fe41d98ade07ac0ec83749857173c2208443224220e2614c41f207e00c466a43fd880615341fe4c25818a06a2610c53709ba336a541c5ed2095277e00c8ca08ff31fe408887ca92f326ec088894e8d8f0a5c65841eb83d6142a202c4050d8e277c0888a8283d732a40f58512890b052c21a8485189524ce4dc89cd064626ca42cc85912f2045c4994c1388d60c7418c8c1311db26fc47689a6982711ac6098c1994aa044c4974c1388d6045c0888952981f2b0c7284c0b9d8604c47304c07a16e1252600cc01212530160af87889803119c61d8ce08f071e0c5b547e98b8616ec2e485cf0fd12a1e2e685c30b92173c0df8a8682cb057c24d4105820a05925f8c439096e117a56fc5e30bba2b7a03dc18b00f509661d182588d9f10443674935805e24d2002c4f900092fbe209910c8f9b0ebc3e647f1881a1fc2422c57110892f96256912697b715a46154bd58c16304a5e0c0d518e92de601c8cea848305ac12047fb8abe2de2016c02d0ff52ed62508ca48ac315846024baf8bf23062538c55f18b522e618d88b894d312ac64d4935803624d23b6c1a70ed918ce1558632913f127c53441038036040a3fdc0190ff520be2af8a7085d30ba444f441d97aa1072192c82f16c1035e075832480f7035c03d4ba78326325a1c1c05506760fd41c14b5f89223ffa53ec2810aa6321a53cc5670b0e37f24d1c4dd0a6a268a53ac8d30d55293e2b58c30948b0ddc87f8a018b963542103c5f321ae081c88c49a3934640424fbc2a31ea523764d188dc93b715c465149d790c62a2c19449bd8a6a13741aa89a31af122be0eb88ae9363175c67149af895213624d5c3772271268e6ef8736933f02941f84997898a0bf24c1c9390cfe0c224becf4f1c42092c7b34977975e2d324a4c9770b4d24ee09182de92730a0c1014937877a44042a2490b8ac627da288c5610a21241e151878a9203103421448fb83961d743698ef70a011a6e34d85cb17c1) (ReplayFast.packedGroup 6 0x2d145c4c9c5022625625c3c53512b62e1c23a8b46970f044c4e34b85877a2d723d1c30f0ad21e8c0f54b838a762c225c0c5351fcd2cb63078880963741ac27883b69617183c44d4b0996ca14e459347fd861e15a43fe81ea8f4715cc3d14b078cde0872325c2970c952c1624f86229607190c58245939606164a582cb950a722f9a581c5350a762c063218b9893cf0a5463986b4889b157c2be859e8897112c22683db02be1262471c56903d5124e2ec86a10925230e2b4877701da0fc245fc61d0b3d21ae321886a90df161c298486b965e14ec5b546978c86279a033c0670d2d1fce38d8b2c8e67190c59747319ff2180a38dc64304722cba378c5690fdd164e3218b948b2316442c980d08b5316a45574625807a12f22d4c8c315d50bf6151822905f5008e6238022838315fc2af81c1115908e617e84770471167670888de891308a447143ef829610e439843d1853e23aa17dc3bd0872052c61f8488854f132c1e842398472253a152c83f098a321211cc2390b5204445284239964e0bf425385a90c12009417d8b2d160611ac2538609004a05a444d8a030bae0c4c45580430c4a2c7c04a82a5087e16745ef8239214233cc0598b290e9a14d46e742a594062cac5928b1f164621ac4378aaf0e9a0a941818b28854b10e41de84df0bc214d430187990f421d7438d87330ef21e2c32d8ddd21fa0fbc7eb87f309f60a9415381cd069a050c208819720e10bee5968b0105fa11ac5938a030c4a2c8c57585e105f620fc2ce8b2b21422ed426f822916520ee429a88bf0a910bee17e846b0b522c9c59185e115d62c940a586f105f62aba398d10120351bc617e846b16462c9421c8aeb0bae15fc2af873105a216fc5948559155e137411282a30de216c22d4caaf0b5226ec17e846b0bae2c9c3048681160e22045758b2314a2280c81181cb0da21b744fb8b2d06421aac58245a9955e26ec17e84a70c12009458385d7063605b443989db164e1c246a88eb5028a22042d44b0785ce2cb22d4c2fd08d62c8c5758b2705f7280c15186251656137c2d482291d2210e417d8573164a1bac2ce86e10c820c844fb4b05854223ac59447318afe157c41f8731115a18ec0e0c1c10fe92c0e4a78b0185ce2aba57fc2291901133607084cc95932b2457f83e707ca385a57fcf8307d6386a564ce1d1f220fa47c24ac5a07a061a1a0c31d06812a3610f8a8d04352ade10f821b00a22a36078807895071a0c8698c5894d303b405842fd85fa2c8217fc2ff0fe9008e0118cc29053008c4144a1980463bfa50bc0231945276e0118c2a83b3008c0ec494980462522337c0230cdd171e01185c690a7008c429456d804615b24ebc0232165221e01188868fa7008c3e946ef80461bba42ec02310b927460118ca8937b008c620461980461862263c023098d225601188948e47008c391430380460c0a459c023116520f6011883c935b008c890499f80462f8a1bac02306e90f1e01183c691bb008c79a48bd80463f723c6c0230f190a660118298916b008c63c48af80463252451c02314d1227e0118b1a912f008c7fd40d18046034201ac0230069222e0118fd490f715fc11d888a85fb0bf4593887b112e26ea44dc5d919c5225e089894e90f721ec5288891822a253a445c7f50c75220625583170d0222ac002415b804613140ad8bba90f7176430484ab0d0221cc00246c386aa258a243c9db1216001217ec2fd0d86121a267c4c517be133c24c448785fa21ec24384a3098a2202243c2fd090e11f243dc87b1641220e151904a90f721ec17e84c5093e220623e85f9180121ee17e84c521422c9c43d84878046318c262848690f72c7c5968b23137a2ca23c8c791182121ce2ec831b115520fe2bf84c5107220fc11685c10ff633c45ef47a585461dce26f822905e91d2e21885af135a2f7a3a0ce991c7d1b0e26289d687a3008c80a85690532168c2bf899f0c310bf617e8b2084ff091466f827f0c790bf657582fd07a21cc43a08b270d1e2c942b48a511656280c0e5822908c20d1c7f886a5011a0ee43ee86c319011d063988b27164a10d430485690fde26ec0a58b2b140616a45574731804640542b4857f0b4621ec601822c87a30bf42548609004a0f44347ca51022e26ea1e8c569015219cc14b83d11fea31ba2d4c2a309be08a474882fb0ae61bac3c7875f0bde2c8a2ccc4df1d2114f602a87a4868315c4054827085fb0bf458f41c184fe18240e083410d1d0bf639882fd17062e142008b8915fe14f421c8471170114f61de853d170e443c850856b0966285c24190a9203514f626f83bd158a0a8c2f6875f183e1dec75742fd8e620dfc17e84010a7a2c94011835510e622f42d48b970b0a166433785a4830b03b40c245a9886a2b2426e82a3150514f6581887316110bf62ff8b8f160a10d417e8515221e428435582d10ad612cc75b8b93143241341de822909063d847aa87490e9614f414587410eaa1dcc5c68f5f0a9241ec41885a885fb008c5828b8f086a22d42f88b9108022e4c1de84e311020bf425984830e961d5460d8549045228642b58c489103008c45a8573079224dc259814b14d227423facbff0fea1fea398cb1f164a1cc45938401164210d444090a109662cac1de84830e96443c3aa856b2036280a440c43506aa2cb45958a8d165121ee265866e90db))) (q (q (ReplayFast.packedGroup 6 0x336c3d18b3e8cab0a8c54e45df90be11a22d8c5cf17ca115e22b88b28b030c8c4fb44e5824633447a943c7994a2d020fbc3c7061107b608686dd02460b7c0d681f70d661924272843b0ca9076e2c08d5103da076a130c26119d90f7e01883da86bb13145da4015802a1bfc1ae437186e2391a1bec297194d00ce79c8032869714d467d40079ef63de47be8ea7000e38520efce5f0cfe09aa053c31d014e077a148c2970ad60c643c3867f03ba307a11ac3150062006c4de823501a100ce34b803282b71d3c110408f89c63a42019c37d0066159c74e800f114e2f8a019c291011e177c1be846f192a0d2c0028b65001e25645a28b5115722d9c08a812309c6296c155812f006615cc2d287bd042215ea019cb3702b62d6c5b383bd168a027c18b8b8f126e12cc0a288a30efe3a2401983de869722a42178593011e0e6c4ac8b65168a31245a88ab9166e2bd45b38a0d024610cc15184e320961af42d886c509120d2c1e087550cba1d0c1f482530a8e0b7c20d8704915314d459c85350b262d4c55d8af716da24fc5a345df9716023c1488b86885f253421788e48b27177c2c9437d811e22a44d28567136a0df45c949b595d20dc450043758b9a0ab4157837521fd25364728535188122a6148808f0bfe1ff44d285670b3e37ac08c88a90846108432189b515ce02d445e820303520cbc26c849f08de04bc4a649b5811e11d45c949a58522190c45d853516e123960d88aba917b07943de437385662ea2148c08f08ea0a421b0c31b00ca0b0c1b98361116521065608b5915fa27dc4b0475991ca285215cc89103c60ae2249c44502b22c32148c00f14ea0a4425585ff001e124c2ea856714f23954658859f1bd6275c10291250c460c6c321875889270a44255808f17260c6c420846f117a0aac4d2832f225a124c43784d0934b12ac00789d710de0cbc24948bd811e0a445c988bd08de2b7c3218ac1169a2dd45ac8afd16d62cfc49fc43309be0a8c82748bd908217640078569061e1ddc3f790e30b0e0cac4eb8de7224a08341db489186360b2215cc31b11660b0a148c2b9112224fc49a86ab0b0a429c887861f0bee0aac14888bd0b4a082c437493f8af624d65e786aa91730b9c4d948918bfe22446eb486b90d6281a448c08f0c8611d44b08113169921ae577883516911ee6576883516751afe15682c68573023c15c89f91526101234bc475011d0ae60478475001e29d44f6800f14ea20ac0078a75022e0ae43dc86bf0d2e0a7c172864313aa33344f547b9822e1a5c0e589a48d7f190c4db42b9811e11d42b4910f0bfe23142b4910f0bfe375c2b4910f1ba50a963218ac0811f0a9404782b903ca29042df8c090e651226151848885730ae4152c86b011e0bec1528b090bc3159c1bec1e511710bee18c856b0f0e077414b867f0f7209ca152c2a506fa14e4047886b094e2c240f28a410f7a11ac59c86431576271c5b68b2f15ee394c5a98c0705460bec5ae45938bc2178c56e437d8a7221ac5a389c70226256a152c86b001e32143fe41b185ce256a047c08f126a2942047c9350362330c49a85ff0362224415280a30d7e175c2b3890d10d60bbc5018b2b16522bac57388a70452090c101808e857321ac11c8592836306c436382a5926a1c6a0d8c935165624d415281b114050a9649a89ba83630a944e9893f112224d425389b50ace0df405982e506d217fc04a82b907be0bbc0d88b248573003c2b384a706fa2b9c1b4803505720c7c6f849b5926a2c7a49fc935136a044449f49d3854a331c44842a5854a14d449a8c5a854b24d443589d3143629ac5bd8095172e29145638643054a2e62535c86b112224d46638a4584722c0249ac86b126a14e452e49358a7622442eb886b0bfe2e0c25789350ad60c745358f33160524d64488b83095e175c2ff8b090ace0da41be8a45121a107417785670a7221ac0078ae7048600d449a83df16da2ce4729905716b92e0e5c1886b161231cc29c8b6d10d6271c4488cc710d63f9c59c82a5012a283a152c891094e159c2eb8f3306fa0da41728cc7016621ac2ff831f05de0a945c88b851c35331e2b383770eee3fc44ee8e4699870c742ff84ab14d61c6a654c49f180d2e0e43586c71705316e435823916052e761a78b9c9123316c5288c5b11222c82603c5bf180d316e62d853910d6297262dc53918b614e44358ca3822a256a64ac00f190b0c3c63cc7770b1619ba584c53b10d62c22535ca6b014531ce29c8aba98b721ac5a34bbb914e080a0edc1db111521ae5dd886b13f21cca552c571154930ae0128787225202f23dcd0d30439024604887b9228636a2463c8c71b320e9c7c54bbb9856159c2cf8587001e2eea15cc15d057131265068b6704522bd2620c2e712b130ae0078a7518550ae6253843f0d6a126c26182b8987f40f426288c892ef25dc62e4c3d893e0592435c86b001e29d62c28531060629d2615c53b1175301e2e584c5180e20e2428c31d10a1307e6db821c9813003c60d8bba980302942014be780a606225f1c0d117c30a6c6584bbb8cde32c25cac4c909b12e4e3218b4d14c604544b044058c861012510c31b0cad25fe510890286fb0df44bf4b919d4601da289c00f0a2614341be89d086cf00d44e8836721fd2cbe5b88539165d2e3e5b28b4516a22d9c59b8b5b08662e3627183c89717) (ReplayFast.packedGroup 6 0x6c601985ff05de06c421987f912b6389449741b185de1fe44a9419d8636226a0b6c5d91441042e3bc895312b6256474c84e312a202ce2b487ef0f4501ae0f4884f03b1017e01985ff0166164c02f90bb157a1b545b6895d16aa0b9c301879f0f2e1d4c36e873d08ea2cac1c784e508c6119419085ab09664164291405f816600cc02f82e1083a01ac1528475107a042c0b68ab882172aec55a8aaf071e24f42c9803302160d1c84c87630e2206c2085cab5155e0e3c20e82e10066019449b810b0ed21d743bc9099084a067455885731df22f6a085c9fb156a2abc1c784e3127a14942918573033a042c38681b182820eca0cec9fb155e0d4455885690c8e2c2c2d190d3154228e41148f5b0756360a085c84b108e1d746ee90990692012c0e381f50d66042c324406b883a0b84321859305ce06c44b0847500d605b60f2894c80d7138c32182e712c2255420e82e118821c6c1c7806b068e42643ad90bd0e2e149416782cb1dd610e44ab874b0af6251a035c2e712aa0e3c271841d05c205b43b4876f00d61d0c2d782cd08c505b620e82e105ce25541c784a709c6149416582d300d61cfc5d8846280d71f2c3ae878b084a10c41f9895080bf02cc2c980330c061e7c3a9805f00d62aec55a84e308ea09a4557406b80be00cc05985930c061e7c3a984750ace2b9c0358377033a05b40f282fb20d6290426d85c513620c4c121830d076209a459c8a0f138e394c04a8e088763282459989c103da2bc2134c38f04d2148a186ca03163e26ec57581ed812a08a4704419d806602cc02f806b0b26180c3cc86d308ea17fc3cb856715ce175c1778f8d0d8e0674186838f112629744ad81ed1be50c365048577121a2bc4121885a833b17fc177873314a2229c6f9820312ed01ae2c9860308ea159c7f287990da617fc1778e47038a380c7c68a5114ba0e3c52b405f806602cc2c986030f3e1d4c3cc875d00be2aec55a8ab915c211d4557838f084a148c5588573061d017e01980b30b26180c3cc875d08ea01ac38d819d21320d1c02f419d8c061e5c39e86dd0f3e1d4c45d895916a22d94091838f09c6119429184e50966374202fc0330166164c30187970e7a1b743cf87530f321de43ae86431bba426421283490096017c41e88d480bf320c26f8441107a017c5048b3317b62c2c1dc8aff15e1017e1c8838f0a4a017c0f981430f4625420a1c12309ca118c232843d0872067438984ba80d700cc2c986030f42196c3cb873d0dba1e7c3a9870f0f321d74186834721322c9c4ac8b5116ca22344448a5b071e0ec409184e3072238442728525076611940a1843d087607cc035819d20e10c3601985930c06129c40084df061a15dc3a78a5d138e04444ad474f8f3e1d4c3cb88e50e9e2942400cb6512f2296a186c0330b26180c25387990da617fc26f830d0fe6200452e9023141d20063cf87530f2e239452b874f871e2004291430d80661d746ee81c509be1de41868a4f0c121d3a4bcc4e311c911062208d508aef255452b811113810e4627185770722148a4bbc1c5156d20062b9873d0dba24bc400812309ca1194190912a929b29042b380b909da2eec546416d83ca05b249fc609149d24de45c891091cb1e5c5d88e1091b70e3c7ae48d596722c2c5ed8e5321b120f62b582970632175c25386a11e660cac61585a288af173c22b4235805208d23ecc60f0fb1121e25884869043183441042a7898a0a9a405c0e719351f5e2f38bf08adb16ec54344e1805615b20edc5cb09c105b641e816d03b50d860b683608e430c54390444182da276a175c44117c909c630a861104e60bac13844b9832e12e2144c28911a915b600e856c81c7038c3eb44e18686202a25fcb49094b04544ae40b381660a944268a74816702cc256841d00662f5c301879909c21b4c2ff82ef198220946f981c51caa12b420e803317ae180c3cc86d30bfe20946f987970c86175c0598515097e129444088fb126a2852270c4ad0bfe0bbc20e80331982293a252c88d12b22d440f6c0470dba0a7c5f581ec861b0d0418684a486930d2427084fe816712b42ff80b30f7e29d4454c64312ed02ce23a80b28ff3048c0978e66816712b479c85ff05de107401987f9135602e42b380b30b3e387c2c2864312fd1fe625f84ad1e72107401988a917ae180c3cc87f912f2236c53a88ba91b71de43ae84df11f610943d18a04915312b42ff882598ba209453a44bf8bfe42ec25f8a7491371e643cb84df113520f60b6883c913710cc54d907490bf15ac4d847b99f5236941d08fa4895b3ce4256469799be14c2256cbbf0d2d110e2e78443088226b416243f3895a11645f28457068e0fcc162469790be183c44d804306061a5c3dc485f8d2e217c49a88a9061e15cc56f85ff0c86231445d90bb054a2d643ac8afd0866137c82882a311b522a601985ff0c86231445d90bb16b22cfc2198fda90bf0a2c3dc830f202a1ddc2c3866e8f7300cc3bfc5ff0c86231445d82a512c22cfc2f182e70e811a5e34b860f0086226c181846b08ea0a943a7c64300662b7c2ff8733117642ec59f896109be1af4848469788d624d434b46c58f72281234bcadf006617fc34b816d13b635441a38643117642ec152896121321af61738b1c8d2f2b7c01985ff08ea1c6c32188bb21760a944b084df05ce180c3cc875d0ef2)) (q (ReplayFast.packedGroup 6 0x41616185c30d260b0c157806308fa432416185c30b92173c164832b0bb203040a98577020a0d163848ddb1baa0d122bbc4c108d1139630585b487df18345824063907a018a0ecc05f07dd018e253832b0bb211ac23b82c90586018c0ea81e503c6173c157872303b204b461e88ab00be1bd41f7848d992e323a232cba3010a021c06081531baa1eda09cc465091a04e41d183a91f4104e673881391d9512fe67d85370f0512ee39d857d148d12b64ca8c41128112367bb83a31ef5121645c89ca88cb39d476681391efd0fbe4ce8923131a26444a5899512ea0fbc495437792460ddc4c88945130212144a5408f946a023c58c4457854608a42ba82f488832334164443d9cfa0e74742443b86a20d4c50e433d8c261834308860b017a379c19e4431925a4322212c4811b85106e09e8c0e874327940898bc48723106c1c883a107563e9a20dcfa31b3a0e947d043f380620e121e3cf0105910f0e1998eb718290ec65618d2e8723367c1ce8da2869b0d346b54377931a264425b89a080c7018c22c4375841a049a1b2c3650a3614747c743659e4a1464797434d9e4a0e9479443459de6248a19ec4070665095e12b8e5c824b41e46ee4091812204920e8c43903a10be646382f883b30d940ec430d88ba3e3a17ccd9b1f320e947c642e78b9a0d120e8c38f03a1055e21f81570676126a167c2850c790b3661b82c2859715ac04480850c0209ba134c351100d096e070806e83a71abc0e941f58cde168a0f6c4210cdd027e04f83c683c3230c44b41df8922425a0ecc4570585055e21f81570d69071e1aa886c816723f447c895280bf071c059805f127a26cc23581131565071e059805f109a0a943c784c91145067680f8cf4816706744ae81c7139202cc0898b48838f071c0ce805f08d62d242f080330bc61b6c2ff8b670e822cec0f690ba838f067402f8a5f12ba04542358b48833b07640e3819d03ca391c52084ad0d8e178c059856715ce017c019864303be2d34481811312c1077e1a3878f182215cc49c81df0f32180c170846f156d077e26d82f90ef21e8c2a28ca903be096c4e1811312ad077e59883bd1685071e01985e3083a180c3cc86d3033a17fc0e38e55038a37cc4fc8c5c838f17fc019819d03b2071c02f81df08d622a20efc567083a178c30187990ef217e45d788a708d61efc28384e308de13243d1833d08d22f845fc41c7833a017c2ff81e10786071a0ecc5ff00be06742b385d5121a1e4423780a2838f304c0e3419d833a07645c481d91e72067402f80330bc6077c13484df0c061d043cc87790f4606c20efc5e303be0b9c3c7857308de08e41a9899319b210d41dc8c3512ad07a6337877683b33ce40ce805f03b207a445d805f033a3ce40ec81e903ea09a61738a6483eb001425685e30066180c3a087990eba1ba43bc9099068e07d42b486a5077213ec64087590aea394a0fac6c5167d07a60f681e9175e223c608878f09920a1c4eb41e9806600140f482e7124e251c4a8822906aa123465e41ed8c121bc20ecc19d00be10740ec88bb0066178c30187990eba18b4237871a83b310740ce805f03b207a601985e303bf180c3cc875d0c5a11bc11c41d992b2045452d41c7852e15ac0ef41b18c862cfa0cec05f033a02cc0d885e3006617fc5a28a0712a60b9c30187990eba1de46ee81c5118a1e3c2b9905104521ef457740258c1200920d8c0b3033a12b42f18033168a254c17386030f3e077418c82970f0e15ac33f8a99043608742b9880e833b178c019841d0c061e643698f3901662d14503902314a902ce235805f81662af40598b55033a06c401984ad0b2602cc36d86030f2e1cf402f8b4903ca12b436a8b6d12ba22643828113071e2724595831b06ea0b1a0d8c19d095a164c05986db00be06c45a480330db6180c3cc8b6d12ba2d545b384dd022610cc4e48907000a2be20d8c19d03ba12b42c980b300be00cc30187990b262d245b68b5516ce137421989070f7a2be20cec0b300be12fc52f414391a222d2085c277040502ce02f85ff08fa2f5c02f803301662acc152893d109a2ad43048a751e7227ec085860305c210740a18ab90ace07940e6816d15ce23c4345906b126e02d455881ed1541050e55d8ab513460d541a38ab10ad2191c0b68b7c82171e6417c9011022604541a389b3147607340ce8ab881672f5c02f80b305c2107417384ad12a6256c4aa84331e72138c493810b188207940e6868b068e220c4a3410b89c610cc4d18355068e25445858bdb128e0ee424440b38c86017c01985ff016612b4177810b104a1fe408a8b4082171f2c53a8960816700cc5eb86030f321de43ae864300be042c5a08b5312aa2d642718f390c12045452b80b3166621dc5a88be10ace07940e68a771fd605b405a88bd0761042e0198bd70c061e5c39e86dd0f3e1d4c3cc87790eba190c02f85ff0362050c3cc82f920220d1c32181cd038e258479c8609021507362b38fe4838f40dc3cc82f9022640441a384330f16241c14e81c705860b1c10a83b6838f0c6c18989b8828723145a3860909c60e4479c8a0702862d144308573117a151c1148aee82873ce45038b4709c6254c091839b1bba42640a189bf0f462cc458d8095025e373a0a1c1cd038e048c43e88790bb20c6c440870915de2cc41518229069a0b7c2a3841b0285) (ReplayFast.packedGroup 6 0x6de64387ea82cb080434a87ea817713bc75680bb0a5504fe21184d08217033c2808e3a8207106c1d8406380c60c6418d86210c3e059408181cd027e042c3bb836f06be0a6c1fe808b11660b14109847b1866187c210811907a60dac189832b0636088c237812f091a29941bb410b8206059403183190636187c0db8361070a042a0dbc4770206073409f837905d6059403183190636185430f85d908d640542fe84431166174416281b709ee167c2a781ea839b079452085cd058904fe09f847b0206073409f816500c60c4c195831b0bb2088c1da810b08de078c15e85fd067d042e16282ad0215073623a813f82060594031861f06c204fc1bf8e2f03ca042a09fc4770206018c30f8165027e277c1b08ae30216176430a8c47057a1f4c23585fc827f079405c8208820704fc031862106360c640b281cd08f6040a0e6c77722220a6c86589dd01560074085410380c60c6c189832b063205940e6813f0206088c30f829d0b4e11bc09783b71fde083416285cd0572348c1e5832b059219e45f683a0859310bc3218d4b06950ae67bf85771e6e39d41698ab0853b381c05842239266088c0898152820704fc23c8102827f07340b2806306360c4c310861f027e1a4c2fa85c10b861164162829d04a20ae47a18ff085730cac16482e705723dd46ce8141129d0ae615c812f09190b9e1738d9d074e3e82173c3ad073e367a164cfa51efe1ee46d28141057325943618968853b0ae42d4413f80c60c4c18d831902ca040c3f9861f027e3fc48658090827f1fcc14e832b05ce432c16482f11ffa04fa178c3c708ca14e45ce42c98fe60a7419582c91f490b9e3f9829d06560e42164c7f30efe0f1a09fce231eea3b2409f82c8853b12fc111878306a608aa081c06306260cac18d862105ce040c02f8087010a02fc37a87ff03523752115ccfb0dea054c3c190fd15ca1af4152420995ce381c03c810a82cb018c189832b05e20594226805f08de1bd40978209076a08aa104c16500c6187c2d3846f025e0bc4189844d00be1bd41958209042608aa104c2c506ea0eda0b2c06306260c6418d861f02ca08241c2829c88a7014403c438583ca078c1bf8385067607aa14ec4bb05e24464162837f0b9e170c157829d03d50826031831306360c6417884bb02ca017c37a832b0c3e07343f983912196191c10482518426169a104c05f0dea0cac1e38f75058a15b44628453022612120b2c06305e20c4c18c84bb00be1bd4195861f04120d8418c831309760bc418d86210c3e05940f2859f0fe615cc235805f025e0be424684ad133a251449587a51295059623584bb2232094416281eb0b9e0abc0968165091a0762104c06305e20c4c18c84bb00be1bd41958621039a1fcc0818209017e003c46687b888a724ac4ca897506a213021b0c0511c0e01e219ecc0b027e04d472642e7841211640ea81e306790b260b8891085731e0c67d84bf044613a4247429d88fa301486485de84a3022c16285b100c9082612882c48207110c22c40fd8f060d4c111408f95620c8c5764065902e1bec4f3406380c618cc03184ab0bb222ac02f832b0592019438485bd0d261bd4783866480cb0b240f281dd00c603f408184ab0bb222ac0f1832b00be019423d83610dea08241618bd91c720ae40a2895f091a084c2d2857306561bd4246829d076a0b9c1dc83cb0cf2114c0478be888a71bd4266845106aa13745d98b0f143e2b44229848887973dd409a8e6a867f19941db833f1c09082603184ab0bb222ac02f806508f61bd416481e503ba03f4081832b0586049c104822b891a257a032c0630956176445582c903ca077407e810303c608ac03286930b860b0a032c32b00be12ac37a847d00ca0b0c71c8a83053a0514246894b133a26844958a2f133508ae16481e503ba018c07e81030956176445581e30656017c17886f508fa01941618e39150608ac14e8145091a15cc4a5899d132a166449540fd88de018c25585d91156017c23886f5065603f42b48709202a0fbc05e866505720f2c8698c6e81fb0b2403182c303c6077425585c3055e124c81e8e38800f31b47308ea701fa001a260cf511e0a093471144938982124a280c0cf065d10c626e852319ce1402173c5cf05cd0d1621883451f420ea47d344319f5210c47d545779c4e3eac1f58fa4899b2f345888773144500f601e84cc891f2d6455a832315e1119629c853b178511066d28fab074a3ea21e3c3c708822f12229c8d7091e17b456842238f0a2d32085c2230216087a220c34f06a62eb21e3c35106a62e7a09cc81b045221a2031c06308f604e44af8a65027304e446281131bad040e081812c869727a40898bca867b172c049888a82af1e0c1a586f4827311d4031c2c903ba018c220815705920794062830521a60cf407883c702720bc41664431873a3e921a2c3a3073e3e8a166c18113e904e62bd82cd0592176409c8153068904e62bd87f3059210c42ec870903020dfc02f86f5027110c608190c882af018c220830501861764253815705561a2c18482c103aa22ac11f415780c61104166846b025e11dc25380c5060a434c19e80f1078e17646588709115613643f9805f08a61bd40ab813912bd018e2bd8062820b129c26c40638656018c05f81a908c9018e5478063020a0b0c2e186930862173c2e1879308f9)))) (q (q (q (ReplayFast.packedGroup 6 0xaf602f82af8c86113415742a58ae2128c1e988210b6e22dc6008886853b0f4c2ae87210b962122013c021004d07c62f18602804f1074321829d004e07c402f81c5054a0a7c475844d16e10a76321805f0802298a013c021055a009c4e28a5b0222256213fc57f0f1d076625b86b08163072c64440278bfe00840fd802700be1134321853500be157c2cf857f16e1009e02f855f004e02c432181d9221e2cfa0ecc05f0042294c59f857f107e1e3c0ec40b180be1134321805f0c96157c010859f0afe02c4531827f05390abe2ff82a518ba09fe5b8827f1429009e02f80210c86009c59f857f107e1e3c1688a5303b3164c5588b3903b213742ce41d9966a10e4599402780be157c01382971fea00840ec402780be157c010860b055a113418f89b1004e15fc3c785930e8207d63a38a54804f017c2af860b00420c7c4d882af15fa009c0fa42af804220aa155c095077a38f214ec9ff136e072c04a8df48057007401541db8842076a14ac0e50fbd00ae01586f2852305a442c427f83960f42130c4e30d6107d6150807511d60d542268bca83cb40c488441e3810e022c24c40b194d20b3405841dd8266393a0ecca6312c204444e641d5803219ba0e6c5d5150a14320dfc48f0b520e3c67d41bd893e125a0cec44f0379056611d82e710f5055e2cb859501a1014e029826080d702541de8bc6808718240df827e8043055c010806b00860c0a0abc06b126a0086010806a825715a42bf8bfd03e9042e2b482d480c727742d340258536168a010c02100470c3c80a8c78804300842bd802100c600840118024817f02fc03c40b9876e0a72012c025004202e40f184ab06360b0c71c82af02b240f205cc02111220092011c02305810096010857b0042018c3c8802480cb0ca4456402585d6378c0ab8065004a008461881d8804b055c253802508ee02e2032c1cd00433ce403580210bb20194155810b088a32a467a410b80ca0aac189804300d600842ec87bd03ca042c3b5819d02c226b43c78c1109921db4223812b1915042e03287bd021601aa0cec4490339019603587910041008e14b856b0f0e1f1c45387e880433ce40118065063601ac01087bd02b20b1a010c065004601ac262831b0042084445185a482b313140ac85cf0b860af2011c065063601ac2558bd900460aac3de81d5042221cc05a85a50612228c86786188047019418d84ab17b20bb40ee81d503ca078c10a8e39207a00c4011838705290776032831b095601ac16385c3055e40f4162818280cb0a4403241c3840624e416740b988020b4a032c0b905da01ac032804306260aac3de812f03aa078c10a810b03ba070c1b98a17093e131424a87b10dde0eda0e1c76b02c2070c14ac3b708f9077618982ab0f7a1dac0ea81e300860774097804300d60a54164833b06b907760b08023894e11d4011406582ae0bb405c806b00ca0bac0ecc40103ba0762175c83f07aa131424f8c250896133c24a83df02bd0b9e2df87fa836f34040998dca80cb055c17680b9036e01ac03282d39426272c55f8b3d16ae2bec5b082fd16e5087674983a71a6502e60f28a4109da01ac2b388a7040604bc17681570f7a02e44af8a411c8e159c2df85cd0b9632a48308109043a0b4c081800f112a11f2169c3b506c1087646481a9017e252205cca410b9a172c723856701720dc41b0821d19520a6c830810913a2144c3f681a9020507760ee89ca80cb0a54262847500c90b263de8373135901960328bb4858b135446442bd987e2f7a15cc5590ab613cc1ec42ad8ca6017a14ec091047108ae14d888683f308142d041eb83d6024a01ac03507ae171a0f8c40100bd07ae2e58928838317dc2c784ef0a56163c2fb88d30c7906de2af82d500d505962bf81c10c75055e02f806b0afe017c0a5c55f0b3d042e10887c680d7042c0a58bbf00d60bea085c06305da042c0a581e50ca6290426d8bbf00be1bd45098b6f16e62afc5bb845715f5052e031810b02960bb437a878300be157c305816d089a055c321893302a6059459f8113118a11d43f9835104550596560810b15fa088c0a5878300c60bb437a805f089a33ec26e815715ca0b840b28b6320260d1c11541658dea0594462846b0caa123a0b2c4352235052e79c81650c16157c0b6814a82cb018c17681b716d2284c55f810b15f60a8c5bb85e905c22dcc0f584df04521bac17a86e10ae615d416d8b6f03e214c20a5c1b700c60bb44e58b6902162bec55f895f05c211345b784dd029632b40b286eb0dc227dc5ab846b03bb044c5a5416593962bec5bb8abf16d2257c6ae8c4b044a05143c4869b16ae2cf44fb86df0eba308408987f308ea23120a5c2a316ee17a4170814b18961bac370875f13ee10d40b28b56836f042c03182ed05c2017c305855f02da190c5b58ac10bc6273457e805f089a2dc429a81b70dd6312c0a2814b195a1e243988840836f14d456085e30dce180a0b2c46b1189042e08581dd0f79042e0b2829d055a0aac18981f9019e042c0db86be855b157c03186b70f790a76031880f053a0ab410885a4855b0594155831300861afc4c1810b160d0a7618985d9117e22aa0b2cf3906260aac0b285890fd6113464387bc82cb0df422682ab06260594021886f04fb19bc2d2422395fa0a8c560420984fa1a5a0f5c05f16e62afc509883515f5) (ReplayFast.packedGroup 6 0x1ca4022c6ad1dc6084c78f80e705d900a64b7898480273ca402780131ad600ec1a68f2501c210343ce40138026067c75f81751d3603ec0bd817d02d23c94206803918fa31fc869804d073600a472c82411e461354795862308ba1fc425c909f09021ca479387b507f2099478f40298026013401c814d025d004e0098f230052396401c824100f500a60978df7033e3afc0208c431d3605bc02290c90052034c00d845b01b600e47928061012e3c9c633839b00f20d3204bc19f1d7e01046218e9b02de432407b802f007203a47908195101a3c6c13a8097044606a2074d0c9005209e43c685010bf208b204dc27b08422fe2027c19f00973afc01c81a8808b004c791819f1d7e1a0c110403f81b603a2009c01300330ea479640139bee0fac022834700260064025803f01163c9c1ff833706b2008408a882c807f35ac1f580db033e3afc0698fd3007d012e0098d6b1bee1bfc0a74019802635ac78f8df706ee0fac33887150e5214cc3e886cf048e092c7718f2f1e3606d453e8281047e3c9c2a087e2802737dc1f580450096006400d804f1dc63cb427e809b1e3e1f4415f867100262d3a04dcf2507d601140cf8ebf066a155c1ad83650df2131c83d8f2b0fe2117422d812d1cb1012e0cf8ebf1e5a003c04d80d31bee084c77183eb00961bf435683351e49012e1f580db0095034e208840f1e5e131c795409b9bee0fac02280db1e3e086c06984290e4e42d404d824704963c6c65881ee833f067c0988e5880971ca421340159e5a00e41f180af048e0b241098fe9002a3b8c78d835506ae06bc0e9401584263fa47718f1b009613f40d7801485d701fc164c2eb1e3d067e796819f027a35ac7948cf308b600e412087cf1e4a3c8c795839f0591067e09e8d6b00720904791819f003601e47948f25159a3cac17a812e833f00e41208f2321e23cac0cf8f291e4a04b417ac39b08b60b263f8909f0e521d820cfc0390482067c46690d3004205fc7968ee321e23c8c27e812d0092116c79282c9066a0e7c5ee868f195509061da8051151a084c245409780fa08f41238096829f19ac5bc40e98cea026204bd0ab012d034e2068f2480f704cc6b540399e52034c79280e91bee01ec0778ebf00723c8c1f582f505d900e603d80ef1d7e03a46fb807d1e523c9420680610072034c1b783e307ce3c9c19d8c7b06be11fc74d818b04821a640a7436f80f603a46fb8f2501de3afc794840d06e2034c21382f58e4e42d4303429588b61fc203dc03901d23c9403d822f89aa3afa03dcdf71ad63ca4206837101a6067c1c8836f0d4e1ca41178f23084e01ec1f183e71d36324c793422f881a0fac21440e986e203a40758d6b1d7e0dbc87b8f291e4a10341b880d3181904065e98f2680733cac79283791bee0a5475f80ef00720dd4793403981de35ac01c83871e52103c1b8881d01e63c7c0778d6b00fa0184794840f06e2034c06283e307d60e847918f1b06760f6c2a0810121621b048758685032e0e12080c24b00c208bc67b81ab1dc61bbc1bb82f5032e066c74d81011cb10a5603e806105290e861f183eb15e60cec791439180d2067c1b890c106de2f021c3cf2f070e3c7c07980611d7e01f414acf2906e20a521c3c07d00c23ca4207837101a6202c39286f70f2a066c1c2ce9b188639621bcc0ed01d208821bbd0c116f10dd66b580391e52103c1b88ebc86e705c434389e286e33ca479283a31e590dbe75f813d1ad50db60c38225104d0dae33783ba86cf17cc2fd847c86471a3c4b289cf0222299a0aec8dd1052328201ac15d00690a8e151883506461bac3708f5286c30374832430d9f3a0c34734435f89222ee2084c5cb0b9a04221aec24f00fa0184206904486970d2c1ae843d1d150d761cf83a31cf50d2e7428e81075239da0fec123025e3a120ddc1fd03761faa19fc02118b90c6e7c983e71c3d02fe00c80be8633267c18841ed8116159c65881ed0b3d056e177815a84c7113402f40b5836a12ac18c860f062e411c0f78be7034e02d4044855f1156098c4438c8c84c7157c1314319836a08f447989fd0b06157c2d041ef836a00840f7431386da028a185c32b01790c0e0e58bf685fb19f422e866885f7008417742f581b21f52178c40b07ca1df2176c39d12010bae073904520ee091c1f184f085cf420c83d845d0832154406f42d5875e0e8c6cf42d380360fca162c5f105890b3e13c902e830313640c08a7f0b490b3602d80611b2d0b2679284191e550b1e0078089121223bc46088db027304e448742c385420bd2160c56715ce0dec1b342bd849a3d12159c723080508ee2af823a855f17ac29b909b19ce239a153c77706fe0242152c35306a22cc212cc259004e017c14b906f0ac619cc131c5530b3d096602f856300420b54157423b910e167a116c85304b1088e62190c905660c2a0e8c46908f9009e013812b80421072085c5ff00421eba013c021025614d402f80270c86042c4388b708257009c02f82bd03a2088c11d8bff079e04aa111c02700be074415e82a7045a300c3e341d1857a009c02f85630c1617fc27c84a904c60a941608ae5080a2a9460984750e3633bc2b98cad0c862dc41118b5909ba0742160c5630afa33ba152c31504761a8453785bb0fd5098e80a84a90ac60f4c1528403014a098c44385a2857b0af4013810b00bd)) (q (ReplayFast.packedGroup 6 0x3afc1cd87c102c1016e18389a8809f00247938f251cb20054021833908260e6407c80130072037c5d38ee51e563a6c7908087113e0a02021c0f900123c9c19c8413002600e463e87030e0e193480283c501be2e9c77285411e563a6c7908087113e41a40838331060e18dc02140199cb23c940048f27002635ac01d804f069a00645d0404f9cb23c9422e8f2b009b004411740198e0e1c2c802866b046627ba00ace591e520f8c0048f2700223afc1f383e51bee3c8c02a80d71d36005407086831ad500560048f271e4a104c03080111d7e020c00986831ad60d3401d806f033e1982008c013007200540c88f29002203946fb80191e46016c1f18c7102d2068c353804d002237dc792804f21a60d32027c0091e4e0ce484f8f29009e095202dc0151e5203940048f27082a0644009842b0e561aa40d24019802237dc00a8f2900123c9c20a819100260f940d78d6b00320d1c07284270e561aa40d1816905510136792839b00b60134791405b80123c9c19c80151e52039420a83e5084e1ca4027909f04a901361cd80111bee005479480e50322004c01c83b501d21a9c394804d0345013e22d801508ba06d2026c169020231c2022c28f01c61b2a00ac0151e4a01140b38f22808b00e4111801580263cac00a8d6b0076037403786611e4a011472c818d0099011679580451e4a004c00a8d6b007603740378661009a062c116404d80123c9c209806101061bda00ac03904823c8c00a80091e4e3c9420980131e5203941f281af084e35ac39390b50c0e434c6fb40459e4a0024793845b08ce2e840398e58802b00547918049073600247938f250672104c009847b1e5203941f284270e52427c37e8f2d10620d6c28a84f917b601ea00ac39b00123c9c7928339082601840098039076a3ca46b58f2d01ca00ec037800f01d2198483d839506ca227c790818f0faa20a478d4009802a3afc0048df7002305c401f40099e4a005475f80091d36062c03f804d1e520f8c0088f23073a103403080e520ed002602683f907ee31f463f8179009e00e4045804501a2124479480111e460e7420680151d7e03940098b9b026e418472c801b031a0024055845b046a0c9c2684045809a3ca40088f23073a103400a8ebf01ca0f8c0098f2b008a06440d1842702d61ca474d909f04421fc2027c04d1e520044791839d081a005475f80e507c6004c20f83cd1e5601140c881a3084e05a40b587251d360b9c6178e58809b005475f80111e46004c79480e5009e107c026404f9e52005475f80111e46013c02d845b08ce3c9472c840d073a2f74039d00713c5016e792804f002a31f402d8d6b0d7613c418e84d310ca1d9c2488eb680b7004c794840d00c2013c00a8ebf011600e402d8e9b09220d7c26883330062007c1a18157207a2a5c057405b80fe062c0b58360809f005475f8f2901ca00447918013009b3cac0c88045034605a435d8d6b075603dc3b040459e4a1a8c073804500263cac17381b4808b004400c8f22802b3ca4792801300223c8c00a8d6b15224304070805b01b6011472c8cf31d3601fc026819704c9013620690a2808b036c11f801300223c8c00a8d6b1522198484180df04c900560398df700223c8c0458039009a01e41cd8f251e5a018419a840d002a013c0a7839506ca108442e80451e42420c04d8f1f051a091c85c8e9b032a0baa04dc08b002600e404d84c71cb2037c7954045866a1be43928044802b00e40398df7009a01e4792840d00223c8c19a806107360f8c06b8e9b00fe03ec00a819703263cac5668e58815b00e40268f230092004c3f8804f07c602b406b80af02d23a6c50880fb130e0d5408d40db80223c8c00980e70cc22a4406d8d6a81cf116c0088f2320f61fc479240db88b601cc6fb80111e46004c02690d307363c947968061066a1fc4206804f07c6035c74d807f01f6039c00a8e59032e119c795407380223c8c039845b1e4a3ca406d83eb0fe210341ce8fec80e701cc74d816f007d059e1cf8f2c80e733cc72c84d51e5603e40088f2300263ca4792839d081a037c22e86910e162f72008c01302ce37dc0088f251e5200fc06d817102de3afc74d86831ad60d34039866119e63964173826589aa3caa11fc0f901f63964116ccf31d35059e02a803907ea02b47f5833b18fe12ac4288e04829f03e407d8e591d3633cc14a8f24807f3c947948041081a053c79183eb073a00fa0a7c14f1e52036c0098d6b069a2f0433587011e4a103421640118676116c0458013007201f4116839b076a3c946b582cd1e523cb40708bc1081a03a4330872920f60e4c1cb801106ca09942108e5908ce059c795422d9e5208b411f8d6a845b116c19d8f25045a036c009804100de19ac380840d0cc241ec1c9801104ca39642338f2b00c201f40458039059210840b3c85d02ce3c82164cf25081a116c009804101b601bc330907b072e0a061b28f2c84cb004c3f29005081a2e9c06f8e9b1e5644541af423f8072114a116c039044709041a6422188b611746798e5883df0fec1bf41d39962084c52041b5825e39620d7ca91220a0bc2080c3e307ea04020cfc1930ded053e01c824081ef039400987a90e5103a66b580130f51039e61d87f081a7159c43080030e8a108c82d8118812f107c08c407b92e225d429a8972809f0cd4381909f0dc6) (ReplayFast.packedGroup 6 0x4400389af0072159c72a84a9012e100a008c007135e405425480390ace0044201864707e20cec5af801f112e410402f86f51baa272a008c56700c5001e2b385a700860814108801b00f2167c6f584d5000e00e42ea805f00f6243445788a31806161c008407b89ae159c2d380430422006c1098677208e079c01c82570d8e008403c80f30b3e37ac26a8007063e309450c885d17f21e9c18883190a16173c2e1836306d2074203cc5670b4e135c26a8007008640540f1802104220ba4007808b010a021c7cd8f991f263aac18d84811195013e007881b0ffe243c46c82ab11ed001e2b3804f0a1621842d3800720da02f42108de6800f006c2b3804f0a161a0c26b84d508f6169c0798deb10c211c402180390baa2eac43382670e8a416c0978119065e06a421082f902d224340bb85a9000d013e02185670b7e1adc34940438ace169c07981a9009e29042e2856709ae2eac238847b004213542ea86c7025e21842b98e470d060d1c72a84db0b9611dc01c890d02ee0b1408481bd009a0b0402180790bde01ec14f809b013e444c82586eb10d5026e14f85ef013e412c5a6407b94be298c04f8a5914a61b641e4407980f2297c5218a4903b228f2021c32b1646123c021407980f201ec5558aa3155a0764553407b8542045479d894280f32b5c5658ad903b22b4a020c60f008101ce72a80390ae6186480a82ad16de243c46c88f704c223ba027c5671962008443084d7039a00e472a80f3052606a40bb85d5121a391c14b853d0ae629042df84db0b9613540de81db08060ab4039858b0146257c23a846f009d01ce2b9859b115e18fc421890f10d204e419082c2809f013c5e88115153d013e5b98b6116ae076459e404d818e03242cd404b853608ea01cccb103da2c5c115826c806b0d94627401f8072007c2b484a307a607ac34d84f50ab600d444380a11fed007e00f84a30ad200e4306804100ee1244025861b0b76402a025c60d094615a41e6808b06d6188a020c5d91fbd00e600f83cd011207a200fc5690cce128c00f856900721f641fe85690072128c306862301da0eea01cc5690072199a01fc5690b4100e62dc8219003e128c2b488f507f9007e2b48315003e0a5c01c827304d6029441485a2807300e42b484a3062a18343119047108a007c01f825f0ccd00fe14b85bb062a0b2c2b4826f198a029444f85a280730f3404582990eed007e25181e3003e128c30683150ad2318424a401f853a211403b401b8256007c00d82e10072248c3a2847108f611dc34985f3124a246448989170b82176c48f838f007e010448e82af06a624846dc84b3096e32ec48d4041803e006c095803912460b8434985bf007e3cfc1a3804108f6244c2f9891f08e224641c785db08ee245c3a289251b7212dc47187fd07a6246a01fc01f003600e4170812b124611ec48986930be6247c2388919071e176c2df85c108ee245c3a28925122a3a841a787371b721cbc25984b71842246c01f891c80830b8434985bf1cc500fe24f8567199e125201cc06f003e11dc4a98021003e045c497401f803601bc23b8021003e28ec08a8ab2803f0b8c4d3811314a9006e037801b018a033c25582e100de1d1423d86930b7a170c2f9801f062e1fac56d867f007201e400e848b04ba19ea01cc06f05c21a4c2f98745019e170c00f83170fd619fc25585bd15b600e42af8257043d00e603782e10d2617cc3a280cf0b86007c18b87eb0cfe11ec062848a803f01bc17086930be616fc2de804d08e204bc23b847b0e8a174c255803f09b2007c3cd859f08423fdc020868303a600e2020c2e1008216a4246894e8083010c2478153009633ea00fc06f05c21a4c2de804d095611c4097847708f61d1430f8041003e187c255908717560dfa01fc06f05c20134238812f08f61d1425584d500e6187c016803f009d01ce06280c9112d01be01081fa809b0b843a28500805b434c0c4401b80360b8423d874505c218d200dc4ab05c21a4c2e1847b08ee0d9c2388745003600b418b84b5061219fc26884d913ae069c13a848a80370b8400d847b08e204bc3a2804d009f054c021894e809b0b8400d869308f611dc1b384710e8a12342478cfb0b52012e1c781411c9501068438bab06fe0102021c44105aa3e9c1d38da2807f0b84060401b85c211ec349847706ce12ac2e18745007e0cac00d86831872030c078818080370b8423d90d308e204bc3498477095616fc3a2801b0c3e142c20380398082007e00f803880832c7c2d4874d164e09a4735401f826a0d2a00dc2e108f6434c34984ab0b7a170456d8c5909aa402400d801f158a441c39a403fa1a602fc170831718b203bc8048f01003a260c10d878d03ed00e61958153068900662b38fee802b12c418e80a906da0d02009c1b3050a07e2008cb6f0dea352c7bf4009802a3c940048f2700263ca41b88ba10e1619ac0088d6b0076096a008c01902d200fc6fb80111d7e0dc40ba817d02f642140048f27002a3c945d0870320aa3ca401c814d0d0602b479640198022012a00ac45b025e3c940088ebf1cb2005422e8264802b006400a8e5901f200247938f250672104c03080111d7e020c0218ba1009e1a2432690b517de0f1423f8541009a3cac2408e9b00de05a40ba8df70082026406c809d0c923c7c12381ab044e2f2478d406f8022))) (q (q (ReplayFast.packedGroup 6 0x202dc021104500063e48021104604443fb80011139015607e85a88003000402a405380263132000c31d17aa014c010800080a7020c03e80810c1e1834296805b182e014c60e405b8a5a4374306860f015241fc038805b048a02f4067833280e314b40418081193219b46148c9c80ab020c03e808100aa14b40b18c17193241fc614909480ab008423b8001062e21f4411811500fa02043dd87c30d9a1bb41e087dd000e1f82029cc53207d0006000877480a3221400988a4809f008452540498c1e0c2a021c51d0a2e1eb201cc1e5204500de30c80d10c7a09e42d1403184f60b3a015cf39124d007e2be801e802317fc0084029805e00aa00fc5f30af2157c09486928033072c26f82a1045204ec47f90c70dae1b4402483c10eaa42f43ee8a6d0a8e152458980d902de0fa420b81952159004e26290a107aa318c2628007002611dc526847b132e218c42e878d047203bc1534013907e017c262849f00422dbc009801f107200642e0849500ee0ca4141806f05de2e94004401f80260084631858b050e18643c680ef02b50066010883f00be131424f860d0f1e20e42e085b3092a2f7c03b8cf319e22b3c6018329019e0bbc0d4801900de1a04186897d1455004e010883f18c6131424f863f0c82004c2e0858b0b1a12545ef88af00ee057c018877707b5004e07984c5093e18fc32085c104f612542108012803305d40a1401398c6131450c885d0a4e2f7a008c06f04b1001e008800719620f540098e5509ce00642e082050a5d00660038011093e32c426c84c3125219ba009c011093e001c01c856709b2130c08c401180a211dc0288567006e290408e8013003e0144029804308e2004401c881700e601e408e807100aa2c8c1d380190052262428e8d728033007c0288053000e00640218471002200e440b900f00e601e403d811d00e2015459183a71c5e013c28e8519012e04c46a4407b8c26185481f81470306008414889e080f30154021801905fa01c402a80110072014c40b834700a2010c08e8079074e0e8c1c7804f1332263c4b983ed077a1174694404f803e01440298567006e013c08e80110702010c00385d501820084302807b0a0d01e600f805100a6159c01b804f023a00441c0807100aa0d1c02180070072175403c80c100421814191807b921a0ad203cc09b12d625944b684e30a3220dc2a2407180aa004401c8053102e0d1c02884710086007c00c8007023a11dc039810300e221fc03d809b00f23f3a03dc38f074a26644c7897307da0ef403cc45d1d0d01c60388b2280e7403c03c4071820600a44c487db1f9e3b746e18e87071a064406e80f919ad01b61918507071e24c202ac56700aa00dc76040558086004401c8053102e006c00f80071f123b146cb813d05f2026a01bc01100a60144238801f08ee403c09685670072001c00880190086014423884ed09ce014c284801f0b7e11dc2ea85c50b9a309c01b805500e201cc80785ff09f201b403d809d1a9a04c4693409d827a077203dc4f90ace00e400380110032007c02180510bfe11c427684e700a6142423b900f0baa17142e685bf184e00dc02a807100e601b403d813d074e05540db407b80e213e42b38039000e004400c801f008601442ff847109da139c029850908ee403c2ea85c50b9a16fc613803700aa01cc036807b0a3a146404b81311a92204c6aa40979a62204c68e407b80a2007c2df802100a611dc00885d50b8a1734613900f09ce001c2b38507121a40f407a406d8052026c036807b071e26644c783bd12e501ee6868d4d1a4e357c0b8818d1022091c12687811b0501b604b807b074e01b404e8def02e212f204ec62502d2058410e406d9b9a05c403690c11d061a9c065409b92ce25b41de896280f7025c03d809d01361274727409d893a3b6204dc083082a066c118407b9bca01ec6f040978ade037406a8de500f711746e54073820600a443f80731dc2390c746807b1e3101ce63a807308ba38dc76d8f1500f705c431240739b9e394472b8171034101c6028801f0b7e00840298477002217542e285cd184e015401b900f0072205c2ff80430032001c27c8c5100f201c47e78edd1f8238f40818e8718ea01ca03cc471025901c6628807900e205a419183a71daa05c4719407180f60e9c03881490a7d01ee76a84bd1cfd01e66288d4f1b8236d46878d29032204c4039c45d06e5018e1c781fc80a7014400f802108ee010c00c8007212a024419140518042001c00c909500a2136425386e480a300e402f404f944a1432021c01f00320044003856704a2143472384eb00a204141c0401f8032001c23d909508ea008401c805f0dc9006601c85670b3e32c4211827b003e166c72a84e7040a44fc00c401f803e159c2cf8be1000e11d4010832d0c31007e00880391d6e159c2cf85a708460a5c027801f099219bc05180850085013e2b3859f0846169c008847701a608440ea8454803f159c2d382970536167c21184b3002200e400f89f900e619bc029804f00be0b1a027c5670b4e167c211866f052e004401c8eb70baa2434021c05f009d007e2b38019827e167a008c00700220f544d790150072159c0f04011800e26bc01c8567002211ec43080d31bd6108c103859a802300440518313003223c2008c039002239543638567003e22c41bd80aa803f) (ReplayFast.packedGroup 6 0x2c406583a31c62093c78740d781ae03641cf8f6b1e16093c71640d99ee63c5c1278e4081af38d47b7824f1e25034e0698ed71dbe0e7c76840d381a63b4c1d18ece81a70ea41ce8eda81a301f423d8477018b001c1bf407d8be201f205cc007151617c423b847b183601f41bf80c50172169c05f861d13ae3ff426c40cb9e12093c71440c99a7a12046d540c7863a062202bc37f00ae0b4c25485710565031606282170e89031623d847706fe024604880428107004c04140b19eda0e8c7b440a1814200cc23b800b022a2552056c0090c1a027a019c03316ad005609d81c5002900ce0038b510bfe00cc050c02114ad00ce5ab805f16ae00cc00d860b04c602b40428b530b2628245788535016100ce0038032805f00bc05040c1805e196205ec02f02c902d601783ee815f00bc27240ad805e1a02055c02f1215029601788aa814700bc15a409f805e0bca04bc02f0f350226017890c80f300bc32b4075805e2152033c02f0c45012e2f7893a808f001c008c079008614ec01385ff0112004c04f804b00de004403380210c86180c23588a115822cfc4b08afd14c61e643cb8b59053e0d4403a875d0dba048c1a490fd008e04340e482df077e025a025c0890026012c021807900160224009809f0a7609643a081b0813f17742f18ac08113010c03c853b0012022401b800b18d21ce43d08643021607c45604089804200bc0218079004e017c32c853b08d62f5c2ff806f0c061e64369875d0022022404f8c2104c63f9a044c02f08d62f5c013853b00be17fc32c806f0022180c3cc875d0da6027c1a88b2d0111027e5588a5320462812044d0fd038229745079023157501e655c802114b617fc622804d00be010c45d801308d600245a8895900f20b445b240798872178c29c809f11bd01662bf863a809b00dc45d4009804229644ab805b08ee00245b0826316b90026017804d18ae2d8c5b08037095e017c45583170afe24fc044851500f209640b285bf05f61fec33f80b5001201640268c5716c62d8401b893f00420c045054093805e121a044c021064902160178b2c80f70d44039c47500850136026895680e30d4c021404d809a2d840138078809b11dc026805b822a002a026c02114b100ce02f8401004e22ea017cefd006600bc038403380f600ca025c643021500f63728037080900ce51685d30bb207ec65f803d00e6012c02d820d001200cc0568b6e8067174c2ec81fb007a32fc025805b0b6e185c0198a31009a0332025c5d312be012c0194073807a174c2ec81fb197e16cc039805b12be00cc868866e80e716dc2d9820d0a5d016e62a813d17f500f62e985d903f616dc2d98a2d197e19bc02d8515196614bc4028205041a10846328bfb197200f465a405b945a174c2ec81fb197e016c019866f08120e6c5b780ad001208141068c6517f632e43f387cc80b703cc11d404d818a08ea017ca2d005e098c14b804d00b6319403985d30bb20ac202dc02f0b6e081489f404d8ba601ba017c5d50b6e175c2ec8297005e0224042800f01260f7402d8c77193e308c01b824d009a206440f88150aea33e2017c0a301e200bc2e985d9042e07ec65f8cb3001214745b7823b0065028e01785d3014a2dbc05185d300de02ac057821118be147463540af801202b628e8cb2814b029414d85d300de3354055800f110e00ca055cc77042232fa052c02f01470714516821e80f716dc049805f00b501ce2ea85d316d1016e14b85d50ba6176400783dd196e31da017c20b041a09dc2dd861b0ba6175c0378bfb040600bc8648c2d0266257c01b805b0656054c657404380422944021894f022a11dc0054043800e1fca00cc037178a11c40098bbd176e10e401b8bc508f608e44bd802114f6174c0408ad5025e0a7c09185ef00f62f0c00c8073071e010c72d401995aa08e44bd8bc300322eda050c9d7212a10843cd9042806f02840408c1b0956004c02f827f0afe22b45fe855f006e18ec15c8cf102ba069c56785a3062e061201fc5690952004c13f8b95116a429201bc5630afe00fc14d80368143001c0138b8a81031004040409f8e7a1b7414f815102460b7c28f84628103002c2f8805f1bfe017c0108a6080ff006c81140738c1206740e140638a42002200fca3f00e6332c706400b9e72006c0038b45140e008452a81cb003e2d2c0058b471566408c36b872f205638aa00fc02103ea002e00582631695002e82d85f3003e11ec010847105c22d2452a806300fe01ec0058b4c80ff2954559829f08f62c841708007168a233c3bb8a070102085c0e5807e8017254c5a08ab314aa0a7c59085d3000e2d1459882a500162d0c30690c70396281c34080b280c7254c2388b411566048c14f8b21000e2d147e58a07119e0dfc152812f1cf9006622d80628003000400c40458002011204ec0010c9d026e0008644812f0004328408389960572040c2110d2501fe86383ad0752358a03ecc1b202a07a203dc5f10d261614298820b0b4901e60038b5a80ef092c1278ee880e728fc144824d1ddd01c62eb85d308f9016e13b867f0fd5014609d89d92035000602d800100fe020c03b87f7000e2234010882300be212c12c860b10ea01cc4048a4f00e221f4087805080e701f404087dd07c2408a02dc07300b501de0b48001004e001c446407380020b9442540718c86)) (q (ReplayFast.packedGroup 6 0x44026809500d602f4030800f000a0384011803301d20124313862b08ea010404e80ed077229c402f84df008a3c42026c095017a003c00280e1004600cc0748049094e013402083b900a205140b9869d0d3e1d5c1e08505120a094c26d805f044a2c52008c01100d7003c0474049800a038403d800f01d20254035805f0092038c538873b077208946488d14802302f4007800501c2008c05280331bae03a4066807b002201ac02f804901c629c41dc8b7f0e3e3452024c0d901c1004604a85e701c201ec00880410772012402f8a7101c6036623a8058809324143ad87650f561b2406c404181c201ec68a871d0092009e01080ca80230384026809500f6129c25986290022009c0a283b90a9634545e384fb0e3a1c642d6805f009242f417b855f0196010406b40bd817a233c0708475001e001401180a5006603a402c80e3089a017c26f8ddd0eb61cb43d140bd919e038423a806301c211d405e800f000a0c3c471844d0ae60ee402f84fb09be1dec052875701d21412024c049009a41ca076c00501c602f407640f388ea0382013c04d004d03b602c8430806312c401840e7889a017a070c021001603b406540818102019c0418d98810302046cd40df9d763f442408fcc81bb36fc2408dc48047001c236802281a303447c840db9b9210946a340d98c62150c12940d39cca04c476340d19f2e1204754406b89be029407480cd00d6375a013c049004d03060108a5c817b038c0238004810302047cc40b588fa02c61b3869280870ecc021409d8716010a046c39d0085020e1d1804281030e9402140778756010a039c3af0085019e1d3804280cb0ea40214063873e010a02ec3ad008501661c7804280131264004405189360022024c4a1001100fe0dc81ba807b18240244037854e010a01ac05d0139006600c80351c020924707403580ee0af2012c3510085008e01f800480333ba46f7824b1de1003e011800f001a0332009c0850009003e006802500260024006805f077a00d401b80dd0102006431d84b309061d243ab8c1b000e0014010800f0cbe37740288a54801f003c13e4019801a004c004805f006a02041de803701ba006460d80210ae6163431c8059001e275c01e4059877a001c00284fb0ef61d5c1f190991bba071c06f805183963ce40584037801a017c003800508de0a2c3c7804301a2038c2b98537024900d60098009001a001c00280350ae616142bf80e300be0ef427d877b0eae3084039403588ea0084006859f0ad6001c002855f00be137c30f846b00260024021806f006a170c2fb80e3184214dc3ad90290e5a405c11280371fae0514805805101c100de2d7843901b23f2c0334035801a001c002804306a20f8c2af80130786002402f83bd00de00d401b89df1f0500de006806f000e001402183510c7a0f8c2af80130786002402f83bd006a3e547c18ae31f1229d449c806301c500d600682fa804b0f8c3048025006e16fc0408cdd10bd00962bf827f0abe0f8c0098035010201643fa8025010500d62bf855f07c6004c30489b1006a016431e82ff017900d62bf85bf0bee1fec071867f00de0bec01a4037802605640328c1b006d014605281cb00a2035a01fc08d08de010c27c80b5002609fc3c7828b08d600fc004805f0ae6038c06d853710da118406940b588d623140728115067d0236046827f01d2029423580c1118a375c08b833e811b017c0e2846f0086034407480a50ad6304c05a8009052e09ac1398225011a039c3bb80cc81a3017c02184f90042004c3c7828b08d600242b980e30a6e3ce401f80db10da03440e58a04807f1e3c2c68baf007d03b608a80e481d3072c19f40e789be0ef480b83510711005636986e9002900160028b688033001400c40e5800a257a071c00516dd038600288e081bf001454040dd800a1ae206dc005078d03660028a8881af001457d40d3800a2e7a068c00514e503360028b3c8197001453040b9800a2afa058c005144502960028a12811f00145bb407d800a272a033c0051455017e0028b72808f14dc0214005800a011a026c43f0011001623a8007000900de2b282370b060ae2002c04d1e720012013c4950011004635a8008800b009c03e800509f217fc008805f0c16157c226806f02da00dc41580671bf101f627c85ff0f32004402f844d00de00dc5728b810c0500de23a803680cf1b4c47d81cb204614d409d8aa8800b009c18b84ab014a0012029c08f167d00c62b4806680331aac31f863d16de12cc2b98b8c801b0034068847b0121003605c84cb08f602fc00680310199003623d8745042a434c068807d008611dc79c80cb0162034c21d800d1ee63c5c7208019057e083c0d68f408033034403e847b008611dc1a783e900323f342b08052801b01f423b8f3908f6010c21d80d1140a0e7c006834f00a6144400c40d3816211ec02180d121a61d1410a80cb00fa02e425984711e72004c0048fbb1f5e281406980070b4a1614514838f1465034e29b87c70b4a161451b83ed16a502c623884771e7211ec02180d121a61d1410a80cb01721354069807d01ae02c406c8a05074638a41f38fad0f8e014a06cc745042a434c0218e311e1e3ecc072812f069606341ae40d7875210ec1ce8e371e2a3dc41f582bf035a083c79e40cb81ae032c1d4839d1c6e3c541278f708197) (ReplayFast.packedGroup 6 0x10800700160034002844d0012003c049800300260044001892712ba251c3e28000802712c400a40118092016a004c009001d002e02480108013004c006844d0092000c005800909be1292006c049001600346518002801301240058041014210cc6bc873921aa0022009c04900162a54001400f80262562006c025002e01140238003001a01c400e800f0055005e009800712b1004e024800b001f0454001400d804a000c004c1151279000e024892f001601140048a3b001e298c2f48f3913e2001c52d80410142000c060844d14be006c02780850226269a001c4dd008e000c02c84ff19ce148a004c049000e296c005804500e1000e00185150ae6052c41d40038042000c2ba8a5f0abe23a2001c0030a42146c004862f05b23a145668fc88013000c290851b003e0a7c2f280190dbe1c3400680090142004c21980248027007c001851b0a42006438685e5053e1b7c006800901421cfc314845e8013137414f85e50046002c009904b0046002c0f984dd002e073c00440178a06005a00cc0030a36007c00c80258092002a00cc29f0bca13743c584511991004e011804d00e2002a004c0ff022a10cc21b80a1013600d433080b721ea01340214003804a15cc001800b056e0df40044003803e009c02384dd053e15d42f280230142016429287710cba004c00c862f1f92000c4ae4027803e009426e829f0bca15cc01384750015009e02680a108661e2c36f801906fa249a012c01f053e179403f81cb0dae1b4439786dd19d2146c3158012803f15d42b9800702962d9a00dc01b0545007600d80388033006c02540018036000200bc01b1be5004e00d82da801b006c16e400993e2045449340058092011400380090d0600dc0028bf2801300140228ffd0121001679c800d001e00741958009002e135c26a80450092001c00280910412434c10b821500320154009808d00ca3ea200cc00f0656006400f808300263d5c7858f6b04921d4200fc32b10661d447d24019865600643a88fa0803b003400b803b008a003c18b8091223a083c298852f024e009a004c04509aa135c00b8009034e0072004c087011602fc004401d89de00ec2c88528802f069c01d80450092001c1bf87b3002e00742c880ab0175005e00b837f013e02a402b8270803b0124003804506fe007c012801c803f00ec0248007008a0dfc01084d709aa00b4014801f030e02247fb80cf04021854051852f0b96200a016c1770092001c022837f05a640fc018401f8092001c022837f0f66135c26a801f0053187c0f78186803f007c03c8187004b0e0c01e401f8c2a00bc187401d81d601442a6400d80ba0032004c0250011005605480c6801b0084024800d002302cc60c88ec801b003400d8014801b006c022801121a602fc255800f003e00a400e83170312069c0068063007e14043c6848a805301140078453001a0c147bb80831efd007e02280410022434c2558049001e007c2298683018603c40c4831d062e1d440df8199005208f200fc04521a612ac00e83170312069c006801f011a01947c6401f80d2011402f80831f0d007602280490082003c195801d042602d4019800d00c606fc02a8f80803b0034007832b008a434c25580530d1a048401690091e0202bc00e8243003e1d440314053801a0114869806700c23c040294067801e0cac022815300c73dd40328f7e80a70114869806120120074053800d001e0cac02290d3009200840298f751c2a289c1f589f3022a2872029c00f008a434c3a88053003e2b2411e82430aaa20ba030c00f0656010484a817f067a077c5648052802b011400a403f865600fc49c405f9f02114c6cb4029802e075c0144005807607fa001c003000901362398004807717cc002402d8c3e0b5a009c4d91f4e3eac03180671f461a0c6d1400d8036001423d800500260084024800d08e201ac02f400d809a003402486831b3200ec016405187f6025a016c6831b3205a400984d5005a3874669817d02ea0142016c0d517ea198c85a809907c60312006c00500920034238806b00c212ac7c5804d0102434c229802d02fe047c18b81bf1ef501ae058800480c3001423880490026008482d805f80da3e2a028c0d10011004e00d804500a2004c6cc405180360144069805d800a417c0974051800a03bc00d847b08a601367c28f8b00c63e62024c4770009011623d8004808311c40024033800a143c349402989c200a200ac0810029009e2e58074804b009401380330082017406e8d4280833ed42408eb0806701cc03280c8804f009c03980651b5d009e6e2805d1f71009606d885700ee037a00acd97002702047c680731f15004682d8005800e3ce400a801300220334002806f0042032c0798025004d005601080cb00fa044407240118042032c0728011001e04446eb4011801e0cfc00980e10022003c01180a1011e035c4c58033002a1cfc3eb80ac8067262c00980d70542003c04780e10046028400280a50396039415d86d10dba160405c402781ae0a8405281cb05761b5c39783030066038a008cf390022004c06b80a501e6009c00281cb00de0a84008801301c2008c050805901c600cc031906701cd00ce15090c70976017a008c06f1e7202940078dd7017a033400280e100f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29573 : (runProg 6 (evenMask 217) (s29573,get4 s29573 0) p29573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h10 h23 h32 h64 h76 h79 h84 h91 h96 h99 h104 h108 h112 h116 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s29573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4191,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R (R Z5222 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1973 u104 104),(R Z6002 u99 99),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u64 Z3089 64),(R Z6975 u99 99),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4434 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5380,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨Z3390,(R (R Z7273 u99 99) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),Z4688,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,Z5523,Z1476,Z1476⟩,⟨(R (R Z2582 u54 54) u58 58),Z6716,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3642,Z7528,Z3642,Z3642⟩⟩,⟨⟨(R Z700 u74 74),(R Z4866 u76 76),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1760,Z5663,Z1760,Z1760⟩,⟨(R u120 Z2854 120),Z6821,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3809,(R Z7741 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4262 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5268,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6092,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),Z7000,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z286,(R (R Z4465 u32 32) u96 96),Z286,Z286⟩,⟨(R u57 Z1242 57),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),(R Z6488 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,(R Z7336 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z500,(R Z4747 u76 76),Z500,Z500⟩,⟨Z1553,(R (R Z5588 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2632,Z6753,Z2632,Z2632⟩,⟨Z3677,Z7588,Z3677,Z3677⟩⟩,⟨⟨(R Z779 u32 32),(R Z4903 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1822,Z5716,Z1822,Z1822⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6850,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3863,(R Z7769 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4306,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1073,(R Z5318 u91 91),Z1073,Z1073⟩,⟨(R u121 Z2117 121),Z6248,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3261 u128 128),(R (R Z7029 u104 104) u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4508,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1336,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1336,Z1336⟩,⟨(R u112 Z2428 112),(R Z6564 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3524,Z7428,Z3524,Z3524⟩⟩,⟨⟨(R u10 Z560 10),(R (R Z4807 u76 76) u91 91),(R u10 Z560 10),(R u10 Z560 10)⟩,⟨(R u65 Z1703 65),(R (R Z5608 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z6773,Z2719,Z2719⟩,⟨Z3719,(R (R Z7625 u104 104) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4982 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5767,Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z6871,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3990 u76 76) u91 91),(R (R Z7821 u99 99) u116 116),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4392,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5350 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z2212 u44 44),Z6352,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,Z7248,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),Z4574,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1394,(R Z5495 u91 91),Z1394,Z1394⟩,⟨(R u57 Z2515 57),(R Z6644 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,(R Z7486 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4837 u32 32) u76 76) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1740,(R (R Z5630 u32 32) u96 96),Z1740,Z1740⟩,⟨(R u126 Z2803 126),Z6800,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3780,(R Z7676 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u84 Z903 84),Z5021,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1923,Z5837,Z1923,Z1923⟩,⟨(R u57 Z3021 57),(R Z6939 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4203 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z999 84),(R (R Z5238 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z6020,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4445 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),Z6428,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z7282,Z3424,Z3424⟩⟩,⟨⟨(R Z436 u74 74),Z4704,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1495,Z5528,Z1495,Z1495⟩,⟨Z2596,Z6720,Z2596,Z2596⟩,⟨Z3649,(R Z7539 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R Z704 u74 74),(R Z4871 u76 76),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1764,Z5668,Z1764,Z1764⟩,⟨(R u120 Z2858 120),(R Z6827 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3833,(R Z7748 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4267,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,Z5279,Z1032,Z1032⟩,⟨(R Z2053 u56 56),Z6184,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u64 Z3219 64),(R Z7009 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z293,Z4470,Z293,Z293⟩,⟨(R u57 Z1254 57),(R Z5426 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6512,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3472,(R Z7357 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z519,(R Z4780 u76 76),Z519,Z519⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5593 u32 32) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6758,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3691,(R Z7592 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4942,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨(R u57 Z2939 57),(R Z6856 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,(R (R Z7780 u99 99) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1077,(R Z5326 u91 91),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z6272,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z7185,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),Z4520,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1340 u74 74),(R Z5450 u91 91),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u112 Z2433 112),(R Z6584 u104 104),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3534,Z7453,Z3534,Z3534⟩⟩,⟨⟨Z606,(R Z4818 u76 76),Z606,Z606⟩,⟨Z1715,(R (R Z5613 u32 32) u96 96),Z1715,Z1715⟩,⟨(R (R Z2744 u54 54) u61 61),Z6780,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3737,(R Z7645 u99 99),Z3737,Z3737⟩⟩,⟨⟨Z873,(R (R Z4987 u32 32) u96 96),Z873,Z873⟩,⟨Z1897,Z5781,Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R Z6881 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z3999 u32 32) u76 76) u96 96),(R (R Z7830 u99 99) u116 116),(R (R (R Z3999 u32 32) u76 76) u96 96),(R (R (R Z3999 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨Z1123,Z5359,Z1123,Z1123⟩,⟨(R Z2241 u99 99),Z6370,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3357,Z7256,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),Z4602,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1410,(R Z5508 u91 91),Z1410,Z1410⟩,⟨(R u121 Z2538 121),(R Z6656 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,(R Z7505 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z652,(R Z4843 u76 76),Z652,Z652⟩,⟨Z1746,(R (R Z5641 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6806,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3786,(R Z7705 u99 99),Z3786,Z3786⟩⟩,⟨⟨Z908,Z5050,Z908,Z908⟩,⟨Z1931,Z5858,Z1931,Z1931⟩,⟨(R u57 Z3031 57),Z6949,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4215,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1007 84),(R (R Z5243 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1987 7),Z6040,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3197 126),Z6986,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z263,(R (R Z4450 u32 32) u96 96),Z263,Z263⟩,⟨(R u120 Z1212 120),Z5396,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,Z6448,Z2336,Z2336⟩,⟨Z3430,Z7298,Z3430,Z3430⟩⟩,⟨⟨(R u10 Z452 10),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u10 Z452 10),(R u10 Z452 10)⟩,⟨Z1499,Z5549,Z1499,Z1499⟩,⟨Z2611,(R Z6726 u104 104),Z2611,Z2611⟩,⟨Z3658,Z7545,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z714 7),(R Z4881 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨Z2863,(R Z6834 u104 104),Z2863,Z2863⟩,⟨Z3840,(R Z7754 u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4276,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1047 u23 23),Z5291,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨(R Z3237 u61 61),(R Z7014 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z297,Z4490,Z297,Z297⟩,⟨(R u121 Z1279 121),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2394 126),Z6536,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R Z7372 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u10 Z547 10),(R Z4790 u76 76),(R u10 Z547 10),(R u10 Z547 10)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5598 u32 32) u96 96),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6763,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3707,Z7597,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),Z4951,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u44 44),Z5746,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6861 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z3923 u32 32) u96 96),(R Z7800 u99 99),(R (R Z3923 u32 32) u96 96),(R (R Z3923 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4352 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5340 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u10 Z2145 10),Z6296,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3325,(R Z7200 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4532,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1347,(R Z5462 u91 91),Z1347,Z1347⟩,⟨(R Z2453 u79 79),(R Z6602 u99 99),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3563,(R Z7463 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z620,(R (R (R Z4827 u32 32) u76 76) u96 96),Z620,Z620⟩,⟨Z1724,(R (R Z5619 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2758,(R Z6788 u104 104),Z2758,Z2758⟩,⟨Z3753,Z7652,Z3753,Z3753⟩⟩,⟨⟨(R Z885 u20 20),Z4996,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1902,Z5788,Z1902,Z1902⟩,⟨(R u121 Z2964 121),Z6919,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4006 u76 76),(R (R Z7846 u104 104) u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4424 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1127,Z5369,Z1127,Z1127⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6384 u104 104),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3375,(R Z7260 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),Z4630,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R (R Z5512 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u121 Z2548 121),(R Z6680 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7515 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u10 Z663 10),(R Z4853 u76 76),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨Z1752,(R (R Z5646 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u126 Z2818 126),(R Z6811 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3792,(R (R Z7716 u99 99) u116 116),Z3792,Z3792⟩⟩,⟨⟨Z917,(R (R Z5195 u32 32) u96 96),Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),Z5964,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),Z6953,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4240,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z5252,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1995 7),Z6068,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),(R Z6994 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z269,(R (R Z4456 u32 32) u96 96),Z269,Z269⟩,⟨(R u120 Z1224 120),Z5410,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨Z3446,(R Z7313 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u10 Z461 10),(R Z4742 u76 76),(R u10 Z461 10),(R u10 Z461 10)⟩,⟨(R u126 Z1544 126),Z5575,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2619,Z6749,Z2619,Z2619⟩,⟨Z3671,(R Z7564 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z722 7),(R Z4894 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z5701,Z1791,Z1791⟩,⟨Z2868,(R Z6843 u104 104),Z2868,Z2868⟩,⟨Z3859,(R (R Z7761 u104 104) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4294,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z5312,Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z6224,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3257,(R Z7022 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z308 7),Z4498,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u10 Z1302 10),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R Z2423 u48 48),(R Z6550 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3505,(R (R Z7381 u99 99) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z552,(R Z4797 u76 76),Z552,Z552⟩,⟨(R u1 Z1672 1),(R (R Z5603 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z6767,Z2674,Z2674⟩,⟨Z3713,(R Z7612 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4966 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z6866 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3982 u76 76),(R Z7809 u104 104),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4372 u32 32) u96 96),Z88,Z88⟩,⟨Z1104,(R (R Z5344 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z2187 u74 74),Z6328,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3333,Z7217,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5472 u91 91),Z1358,Z1358⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z6628,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3569,(R Z7471 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z632,(R (R (R Z4832 u32 32) u76 76) u96 96),Z632,Z632⟩,⟨Z1734,(R (R Z5624 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2767,Z6794,Z2767,Z2767⟩,⟨Z3763,(R Z7667 u99 99),Z3763,Z3763⟩⟩,⟨⟨Z897,Z5015,Z897,Z897⟩,⟨Z1919,Z5824,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6926,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4429 u32 32) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1163 71),Z5374,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2282 108),Z6400,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3384,Z7266,Z3384,Z3384⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4646,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5517 u32 32) u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,(R Z6710 u116 116),Z2560,Z2560⟩,⟨Z3632,Z7523,Z3632,Z3632⟩⟩,⟨⟨Z686,(R Z4860 u76 76),Z686,Z686⟩,⟨Z1756,Z5655,Z1756,Z1756⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6816 u116 116),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3803,Z7735,Z3803,Z3803⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z5206,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1960,Z5984,Z1960,Z1960⟩,⟨(R u121 Z3056 121),Z6965,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4072 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4196 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R (R Z5235 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u104 104),(R Z6004 u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6976,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4438 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5381,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6420,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R Z7275 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),Z4691,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,Z5524,Z1484,Z1484⟩,⟨(R Z2584 u58 58),Z6717,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3644,Z7530,Z3644,Z3644⟩⟩,⟨⟨(R Z701 u74 74),(R Z4867 u76 76),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1761,Z5664,Z1761,Z1761⟩,⟨(R u120 Z2855 120),(R Z6822 u99 99),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3823,Z7742,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4263 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5275,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2023 71),(R Z6094 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7001,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z288,(R (R Z4466 u32 32) u96 96),Z288,Z288⟩,⟨(R u57 Z1248 57),(R Z5420 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2382 126),Z6492,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z7337,Z3469,Z3469⟩⟩,⟨⟨Z503,(R Z4749 u76 76),Z503,Z503⟩,⟨Z1566,(R (R Z5589 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2634,Z6754,Z2634,Z2634⟩,⟨Z3679,Z7589,Z3679,Z3679⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4924 u32 32) u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1824,Z5717,Z1824,Z1824⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6851 u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3864,(R Z7771 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R Z5319 u91 91),Z1074,Z1074⟩,⟨(R u121 Z2119 121),Z6256,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7034 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4510,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1337 u74 74),(R Z5443 u91 91),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u112 Z2429 112),Z6572,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3527,Z7444,Z3527,Z3527⟩⟩,⟨⟨(R Z571 u44 44),(R (R Z4808 u76 76) u91 91),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R u65 Z1704 65),(R (R Z5609 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6774 u104 104),Z2735,Z2735⟩,⟨Z3722,Z7633,Z3722,Z3722⟩⟩,⟨⟨Z859,(R (R Z4983 u32 32) u96 96),Z859,Z859⟩,⟨Z1893,Z5774,Z1893,Z1893⟩,⟨(R u121 Z2957 121),(R Z6872 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3995 u76 76),(R Z7822 u99 99),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4399,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R (R Z5351 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2213 u44 44),Z6356,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3352,Z7251,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),Z4575,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1397,(R Z5499 u91 91),Z1397,Z1397⟩,⟨(R u57 Z2518 57),(R (R Z6648 u99 99) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7491,Z3579,Z3579⟩⟩,⟨⟨(R Z649 u79 79),(R Z4838 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1741,(R (R Z5631 u32 32) u96 96),Z1741,Z1741⟩,⟨(R u126 Z2806 126),(R Z6801 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3782,Z7688,Z3782,Z3782⟩⟩,⟨⟨(R u84 Z904 84),Z5028,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,Z5853,Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z6940,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4204 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1001 84),(R (R Z5239 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1981 7),(R Z6024 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6981,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4446 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z5389,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2330,(R Z6432 u104 104),Z2330,Z2330⟩,⟨Z3425,(R (R Z7285 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u10 Z441 10),Z4708,(R u10 Z441 10),(R u10 Z441 10)⟩,⟨Z1496,Z5530,Z1496,Z1496⟩,⟨(R Z2607 u116 116),Z6722,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,(R Z7541 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z707 7),(R Z4872 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨(R u120 Z2859 120),Z6828,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3835,(R (R Z7749 u99 99) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4271,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,Z5283,Z1041,Z1041⟩,⟨(R (R Z2054 u48 48) u56 56),Z6188,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u64 Z3220 64),Z7010,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z294,Z4472,Z294,Z294⟩,⟨(R u121 Z1268 121),(R Z5427 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6516 u104 104),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3488,(R Z7360 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4782 u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5594 u32 32) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R Z2661 u116 116),(R Z6759 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3692,Z7594,Z3692,Z3692⟩⟩,⟨⟨Z811,Z4944,Z811,Z811⟩,⟨Z1831,Z5739,Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,(R (R Z7789 u104 104) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R Z5327 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z6276 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7192,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z328 71),Z4524,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1343,(R Z5454 u91 91),Z1343,Z1343⟩,⟨(R u112 Z2435 112),Z6592,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3545,(R Z7456 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z609,(R Z4824 u76 76),Z609,Z609⟩,⟨Z1717,(R (R Z5615 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2749,Z6783,Z2749,Z2749⟩,⟨Z3738,Z7646,Z3738,Z3738⟩⟩,⟨⟨Z882,(R (R Z4989 u32 32) u96 96),Z882,Z882⟩,⟨Z1898,Z5782,Z1898,Z1898⟩,⟨(R u121 Z2961 121),Z6902,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4000 u32 32) u76 76) u96 96),(R Z7831 u99 99),(R (R (R Z4000 u32 32) u76 76) u96 96),(R (R (R Z4000 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4421 u32 32) u96 96),Z156,Z156⟩,⟨Z1124,Z5363,Z1124,Z1124⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6374 u99 99),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3359,Z7257,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z362 71),Z4604,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5509 u32 32) u96 96),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u121 Z2541 121),Z6664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7506,Z3593,Z3593⟩⟩,⟨⟨(R u10 Z653 10),(R Z4844 u76 76),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨Z1749,(R (R Z5642 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6808,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3787,(R Z7707 u104 104),Z3787,Z3787⟩⟩,⟨⟨Z909,Z5053,Z909,Z909⟩,⟨Z1937,Z5864,Z1937,Z1937⟩,⟨(R u57 Z3032 57),Z6950,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4220,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),(R (R Z5245 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),Z6048,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3198 126),(R Z6990 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z265,(R (R Z4451 u32 32) u96 96),Z265,Z265⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5404,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨Z3437,(R Z7300 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u10 Z453 10),(R Z4739 u76 76),(R u10 Z453 10),(R u10 Z453 10)⟩,⟨(R u126 Z1533 126),Z5561,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2612 u116 116),Z6728,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,(R (R Z7547 u99 99) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),(R Z4882 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z5694,Z1787,Z1787⟩,⟨Z2864,Z6838,Z2864,Z2864⟩,⟨Z3841,(R Z7757 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4278,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u23 23),Z5298,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2086 57),(R Z6208 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3254,(R Z7016 u99 99),Z3254,Z3254⟩⟩,⟨⟨Z298,Z4491,Z298,Z298⟩,⟨(R u121 Z1280 121),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z6542 u99 99),Z2401,Z2401⟩,⟨Z3500,(R Z7375 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u10 Z548 10),(R Z4791 u76 76),(R u10 Z548 10),(R u10 Z548 10)⟩,⟨Z1659,(R (R Z5599 u32 32) u96 96),Z1659,Z1659⟩,⟨(R Z2665 u99 99),Z6764,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3708,(R Z7598 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1842 u44 44),Z5748,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2949 121),Z6862,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3939,(R (R Z7801 u99 99) u116 116),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4364 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5341 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6304,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z7205,Z3326,Z3326⟩⟩,⟨⟨Z334,Z4534,Z334,Z334⟩,⟨Z1349,(R Z5465 u91 91),Z1349,Z1349⟩,⟨(R u112 (R u108 Z2481 108) 112),(R Z6604 u99 99),(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3564,(R Z7466 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z621,(R (R (R Z4828 u32 32) u76 76) u96 96),Z621,Z621⟩,⟨Z1726,(R (R Z5620 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2761,(R Z6791 u116 116),Z2761,Z2761⟩,⟨Z3754,Z7654,Z3754,Z3754⟩⟩,⟨⟨(R Z887 u20 20),Z4997,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1905,Z5794,Z1905,Z1905⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6920,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4426 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1128,Z5371,Z1128,Z1128⟩,⟨(R u108 Z2276 108),Z6390,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3376,Z7262,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z368 71),Z4632,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R (R Z5513 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u121 Z2550 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7516,Z3610,Z3610⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4854 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1753,(R (R Z5648 u32 32) u96 96),Z1753,Z1753⟩,⟨Z2825,Z6812,Z2825,Z2825⟩,⟨Z3793,(R (R Z7725 u104 104) u116 116),Z3793,Z3793⟩⟩,⟨⟨Z932,Z5197,Z932,Z932⟩,⟨Z1956,Z5968,Z1956,Z1956⟩,⟨(R u121 Z3046 121),Z6956,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5253,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6076 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),Z6995,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z270,(R (R Z4462 u32 32) u96 96),Z270,Z270⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5413,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2346,(R Z6476 u104 104),Z2346,Z2346⟩,⟨Z3449,Z7322,Z3449,Z3449⟩⟩,⟨⟨(R u10 Z462 10),(R Z4743 u76 76),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u126 Z1545 126),Z5577,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2620,Z6750,Z2620,Z2620⟩,⟨Z3672,Z7568,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z723 7),(R Z4896 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨Z2877,(R Z6846 u116 116),Z2877,Z2877⟩,⟨Z3860,(R Z7766 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4298,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1058,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1058,Z1058⟩,⟨(R u57 Z2097 57),Z6232,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3258 u128 128),Z7024,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z4499,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5438 u32 32) u91 91) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2425 u48 48),(R Z6552 u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3517,(R (R Z7390 u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z554,(R Z4798 u76 76),Z554,Z554⟩,⟨(R u65 Z1692 65),(R (R Z5604 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z6768,Z2680,Z2680⟩,⟨Z3715,(R (R Z7613 u99 99) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4979 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,Z5759,Z1876,Z1876⟩,⟨(R u121 Z2953 121),(R (R Z6867 u99 99) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3983 u76 76),(R (R Z7810 u104 104) u116 116),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5346 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2189,(R Z6332 u104 104),Z2189,Z2189⟩,⟨Z3337,(R Z7220 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),Z4566,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1363,(R Z5473 u91 91),Z1363,Z1363⟩,⟨Z2507,(R Z6632 u99 99),Z2507,Z2507⟩,⟨Z3570,(R (R Z7472 u99 99) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z635,(R (R (R Z4833 u32 32) u76 76) u96 96),Z635,Z635⟩,⟨Z1735,(R (R Z5626 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2769,Z6795,Z2769,Z2769⟩,⟨Z3775,(R (R Z7668 u99 99) u104 104),Z3775,Z3775⟩⟩,⟨⟨Z899,Z5016,Z899,Z899⟩,⟨Z1920,Z5828,Z1920,Z1920⟩,⟨Z3018,Z6931,Z3018,Z3018⟩,(R Z4015 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4430 u32 32) u96 96),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5376,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6404,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3385,(R Z7267 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4648,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5519 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2563,(R Z6712 u116 116),Z2563,Z2563⟩,⟨Z3633,(R Z7524 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z692,(R Z4862 u76 76),Z692,Z692⟩,⟨Z1757,Z5658,Z1757,Z1757⟩,⟨(R (R Z2850 u23 23) u56 56),Z6817,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3805,(R Z7736 u104 104),Z3805,Z3805⟩⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1969,Z5990,Z1969,Z1969⟩,⟨(R u121 Z3058 121),Z6972,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4199,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R (R Z5236 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1975,Z6008,Z1975,Z1975⟩,⟨(R u108 Z3107 108),(R Z6977 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4439 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5382,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6422 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,(R (R Z7276 u99 99) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z430 65),Z4694,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5526,Z1485,Z1485⟩,⟨(R (R Z2585 u54 54) u58 58),Z6718,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,Z7531,Z3645,Z3645⟩⟩,⟨⟨Z702,(R Z4868 u76 76),Z702,Z702⟩,⟨Z1762,Z5666,Z1762,Z1762⟩,⟨(R u120 Z2856 120),Z6823,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3824,(R Z7743 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4264 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5276,Z1023,Z1023⟩,⟨(R (R Z2024 u99 99) u104 104),Z6100,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩,⟨⟨Z289,(R (R Z4467 u32 32) u96 96),Z289,Z289⟩,⟨(R u57 Z1250 57),(R Z5422 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2384 126),Z6500,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,(R Z7338 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z514,(R Z4750 u76 76),Z514,Z514⟩,⟨(R Z1579 u23 23),(R (R Z5590 u32 32) u96 96),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2637,Z6755,Z2637,Z2637⟩,⟨Z3689,(R Z7590 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4936,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1825,Z5730,Z1825,Z1825⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6854 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z3866,(R Z7774 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4310,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z5323 u91 91),Z1075,Z1075⟩,⟨(R u121 Z2121 121),Z6260,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,Z7179,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z322 71),Z4514,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1338 u74 74),(R Z5444 u91 91),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u112 Z2430 112),(R Z6576 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3531,(R Z7446 u99 99),Z3531,Z3531⟩⟩,⟨⟨Z599,(R (R Z4811 u76 76) u91 91),Z599,Z599⟩,⟨(R Z1706 u99 99),(R (R Z5611 u32 32) u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6776,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3733,(R Z7636 u99 99),Z3733,Z3733⟩⟩,⟨⟨Z864,(R (R Z4985 u32 32) u96 96),Z864,Z864⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R Z6875 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z3997 u32 32) u76 76) u96 96),(R (R Z7824 u99 99) u104 104),(R (R (R Z3997 u32 32) u76 76) u96 96),(R (R (R Z3997 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4404,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5352,Z1118,Z1118⟩,⟨(R Z2214 u44 44),Z6362,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3353,(R Z7252 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),Z4582,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1398,(R Z5502 u91 91),Z1398,Z1398⟩,⟨(R u57 Z2524 57),(R Z6650 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3581,Z7492,Z3581,Z3581⟩⟩,⟨⟨Z650,(R Z4839 u76 76),Z650,Z650⟩,⟨Z1743,(R (R Z5638 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u126 Z2807 126),Z6803,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3783,(R Z7690 u99 99),Z3783,Z3783⟩⟩,⟨⟨(R u84 Z905 84),Z5045,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1925,Z5855,Z1925,Z1925⟩,⟨(R u57 Z3029 57),Z6943,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4207,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1002 84),(R (R Z5241 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),Z6028,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6982,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4447 u32 32) u96 96),Z247,Z247⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),Z5393,(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨Z2332,Z6440,Z2332,Z2332⟩,⟨Z3427,(R Z7290 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u10 Z443 10),Z4714,(R u10 Z443 10),(R u10 Z443 10)⟩,⟨Z1497,Z5534,Z1497,Z1497⟩,⟨(R Z2608 u116 116),(R Z6724 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3653,Z7543,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z710 7),(R Z4874 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,Z5674,Z1771,Z1771⟩,⟨(R u120 Z2860 120),(R Z6832 u99 99),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3837,(R (R Z7752 u99 99) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4272,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u23 23),Z5287,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6194,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u64 Z3221 64),(R Z7011 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z295,Z4478,Z295,Z295⟩,⟨(R u121 Z1270 121),(R Z5430 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2391 126),Z6524,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,Z7367,Z3491,Z3491⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4783 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5596 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6761,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3694,(R Z7595 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u1 Z814 1),Z4946,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R u57 Z2946 57),(R Z6858 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,(R Z7797 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5332,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6284,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7193,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z329 71),Z4530,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1344,(R Z5455 u91 91),Z1344,Z1344⟩,⟨Z2439,(R Z6596 u116 116),Z2439,Z2439⟩,⟨Z3547,(R Z7459 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z615,(R Z4825 u76 76),Z615,Z615⟩,⟨Z1718,(R (R Z5616 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2755,(R Z6786 u99 99),Z2755,Z2755⟩,⟨Z3739,(R Z7650 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z883,(R (R Z4990 u32 32) u96 96),Z883,Z883⟩,⟨Z1899,Z5784,Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R Z6910 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4002 u76 76),(R (R Z7835 u104 104) u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4422 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1125,Z5364,Z1125,Z1125⟩,⟨(R u108 Z2271 108),(R Z6376 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3372,(R Z7258 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),Z4614,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1435 84),(R (R Z5510 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2542 121),(R Z6668 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R Z7510 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z654,(R Z4845 u76 76),Z654,Z654⟩,⟨Z1750,(R (R Z5643 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u126 Z2815 126),Z6809,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3789,(R Z7710 u116 116),Z3789,Z3789⟩⟩,⟨⟨Z910,Z5056,Z910,Z910⟩,⟨(R (R Z1945 u46 46) u54 54),Z5871,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z6951,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4236,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),(R (R Z5246 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),Z6052,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3199 126),Z6992,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z267,(R (R Z4452 u32 32) u96 96),Z267,Z267⟩,⟨(R u84 Z1220 84),Z5406,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨Z3441,Z7301,Z3441,Z3441⟩⟩,⟨⟨(R u10 Z456 10),(R Z4740 u76 76),(R u10 Z456 10),(R u10 Z456 10)⟩,⟨(R u126 Z1535 126),Z5564,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2613,(R Z6729 u116 116),Z2613,Z2613⟩,⟨Z3665,(R (R Z7550 u99 99) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z719 7),(R Z4892 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z5697,Z1788,Z1788⟩,⟨Z2865,Z6839,Z2865,Z2865⟩,⟨Z3854,Z7758,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4282,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨(R u57 Z2089 57),Z6212,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3255,(R (R Z7017 u99 99) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z302 7),Z4492,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1282 u91 91),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2412,Z6546,Z2412,Z2412⟩,⟨Z3501,(R Z7377 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u10 Z549 10),(R Z4793 u76 76),(R u10 Z549 10),(R u10 Z549 10)⟩,⟨(R u1 Z1663 1),(R (R Z5600 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6765,Z2668,Z2668⟩,⟨Z3710,Z7599,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R Z4954 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1859 108),Z5752,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2950 121),(R Z6863 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3974 u76 76),(R Z7803 u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4366 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5342 u32 32) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2164 108),Z6310,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3327,Z7207,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z335 7),Z4536,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1351,(R Z5467 u91 91),Z1351,Z1351⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z6612 u104 104),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3566,(R Z7468 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z625,(R (R (R Z4829 u32 32) u76 76) u96 96),Z625,Z625⟩,⟨Z1729,(R (R Z5621 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2764,Z6792,Z2764,Z2764⟩,⟨Z3756,Z7661,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z892 84),Z5011,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1911,Z5803,Z1911,Z1911⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6923,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4427 u32 32) u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1158 71),Z5372,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6392,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3380,(R Z7263 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z386 u104 104),Z4642,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5515 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z6688 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R Z7520 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z680,(R Z4857 u76 76),Z680,Z680⟩,⟨Z1754,(R (R Z5649 u32 32) u96 96),Z1754,Z1754⟩,⟨Z2836,(R Z6813 u104 104),Z2836,Z2836⟩,⟨Z3800,Z7733,Z3800,Z3800⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5198,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1957,Z5972,Z1957,Z1957⟩,⟨(R u121 Z3047 121),(R Z6957 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4251,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5258,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3207 126),(R Z6996 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z272,(R (R Z4463 u32 32) u96 96),Z272,Z272⟩,⟨Z1235,Z5414,Z1235,Z1235⟩,⟨Z2347,Z6484,Z2347,Z2347⟩,⟨Z3454,Z7332,Z3454,Z3454⟩⟩,⟨⟨Z496,(R Z4745 u76 76),Z496,Z496⟩,⟨(R u126 Z1546 126),Z5583,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2623,Z6751,Z2623,Z2623⟩,⟨Z3674,Z7572,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z725 7),(R Z4899 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨(R u120 Z2908 120),Z6848,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3861,Z7767,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4299,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R Z5316 u91 91),Z1070,Z1070⟩,⟨(R u57 Z2099 57),Z6236,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3259 u128 128),(R Z7025 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4500,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1319,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1319,Z1319⟩,⟨(R Z2426 u48 48),Z6560,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3519,Z7401,Z3519,Z3519⟩⟩,⟨⟨(R u10 Z557 10),(R (R (R (R Z4800 u32 32) u76 76) u91 91) u96 96),(R u10 Z557 10),(R u10 Z557 10)⟩,⟨(R u65 Z1694 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2687 u56 56),Z6771,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3716,(R (R Z7616 u99 99) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4980 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5762,Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R Z6868 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3984 u76 76),(R Z7815 u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,(R (R Z5347 u32 32) u96 96),Z1106,Z1106⟩,⟨Z2207,Z6340,Z2207,Z2207⟩,⟨Z3339,Z7221,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),Z4567,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1364,(R Z5476 u91 91),Z1364,Z1364⟩,⟨(R u57 Z2509 57),(R (R Z6634 u99 99) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7477 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z644,(R (R (R Z4834 u32 32) u76 76) u96 96),Z644,Z644⟩,⟨Z1736,(R (R Z5627 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2770,Z6796,Z2770,Z2770⟩,⟨Z3776,(R (R Z7671 u99 99) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z901 84),Z5017,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1921,Z5831,Z1921,Z1921⟩,⟨(R u57 Z3019 57),Z6934,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4431 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5377,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6410,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3386,(R Z7270 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z4678,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1474,(R (R Z5520 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2576,Z6714,Z2576,Z2576⟩,⟨Z3635,Z7525,Z3635,Z3635⟩⟩,⟨⟨Z693,(R Z4863 u76 76),Z693,Z693⟩,⟨Z1758,Z5659,Z1758,Z1758⟩,⟨(R u120 Z2852 120),Z6818,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3806,Z7738,Z3806,Z3806⟩⟩,⟨⟨(R u84 Z944 84),(R Z5220 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1971 u104 104),Z5992,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3069 u91 91),Z6973,(R Z3069 u91 91),(R Z3069 u91 91)⟩,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4202 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z998 84),(R (R Z5237 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1976 u104 104),(R Z6012 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6979,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4440 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5386,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6424 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,(R Z7281 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),Z4696,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5527,Z1487,Z1487⟩,⟨(R (R Z2586 u54 54) u58 58),Z6719,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3647,(R Z7532 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R Z703 u74 74),(R Z4870 u76 76),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1763,Z5667,Z1763,Z1763⟩,⟨(R u120 Z2857 120),Z6826,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3830,(R Z7746 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,Z5277,Z1030,Z1030⟩,⟨(R Z2052 u48 48),Z6172,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z3218 64),(R Z7007 u116 116),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z290,(R (R Z4468 u32 32) u96 96),Z290,Z290⟩,⟨(R u57 Z1251 57),(R Z5423 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6508 u99 99),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3471,Z7353,Z3471,Z3471⟩⟩,⟨⟨Z515,(R (R (R Z4771 u32 32) u76 76) u96 96),Z515,Z515⟩,⟨Z1594,(R (R Z5592 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2639,(R Z6757 u99 99),Z2639,Z2639⟩,⟨Z3690,Z7591,Z3690,Z3690⟩⟩,⟨⟨(R u112 Z799 112),(R (R Z4939 u32 32) u96 96),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1828,Z5731,Z1828,Z1828⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6855,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨Z3868,(R (R Z7777 u99 99) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1076,(R Z5325 u91 91),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z6268 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R Z7181 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),Z4518,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1339 u74 74),(R Z5449 u91 91),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u112 Z2432 112),Z6580,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3533,(R Z7448 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z602,(R (R (R Z4813 u32 32) u76 76) u96 96),Z602,Z602⟩,⟨Z1712,(R (R Z5612 u32 32) u96 96),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6777 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3735,(R Z7641 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z871,(R (R Z4986 u32 32) u96 96),Z871,Z871⟩,⟨Z1895,Z5778,Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z3998 u32 32) u76 76) u96 96),(R (R (R Z7825 u99 99) u104 104) u116 116),(R (R (R Z3998 u32 32) u76 76) u96 96),(R (R (R Z3998 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4408,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,Z5353,Z1119,Z1119⟩,⟨(R u108 Z2222 108),Z6368,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3355,(R Z7255 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),Z4598,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1404,(R Z5504 u91 91),Z1404,Z1404⟩,⟨(R u121 Z2535 121),(R Z6652 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7502,Z3589,Z3589⟩⟩,⟨⟨(R Z651 u79 79),(R Z4841 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1744,(R (R Z5639 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6805,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3784,Z7696,Z3784,Z3784⟩⟩,⟨⟨(R u84 Z906 84),Z5046,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1928,Z5856,Z1928,Z1928⟩,⟨(R u57 Z3030 57),Z6947,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1004 84),(R (R Z5242 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1986 7),Z6036,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6985 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z262,(R (R Z4448 u32 32) u96 96),Z262,Z262⟩,⟨(R (R (R (R Z1207 u20 20) u23 23) u32 32) u56 56),Z5395,(R (R (R (R Z1207 u20 20) u23 23) u32 32) u56 56),(R (R (R (R Z1207 u20 20) u23 23) u32 32) u56 56)⟩,⟨Z2334,Z6446,Z2334,Z2334⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩,⟨⟨(R u10 Z450 10),Z4716,(R u10 Z450 10),(R u10 Z450 10)⟩,⟨Z1498,Z5540,Z1498,Z1498⟩,⟨(R Z2610 u116 116),Z6725,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3656,(R Z7544 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z713 7),(R Z4878 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,Z5681,Z1773,Z1773⟩,⟨Z2862,Z6833,Z2862,Z2862⟩,⟨Z3839,(R Z7753 u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4275,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u23 23),Z5290,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6196,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3231,Z7013,Z3231,Z3231⟩⟩,⟨⟨Z296,Z4482,Z296,Z296⟩,⟨(R u121 Z1271 121),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2393 126),Z6534,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3495,(R Z7370 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z4786 u32 32) u76 76) u96 96),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5597 u32 32) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6762 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3696,Z7596,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z817 1),Z4947,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z5745,Z1837,Z1837⟩,⟨(R u57 Z2947 57),Z6860,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3895 u76 76),(R (R Z7798 u99 99) u104 104),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4328 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5338,Z1088,Z1088⟩,⟨Z2131,Z6292,Z2131,Z2131⟩,⟨Z3323,(R Z7195 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),Z4531,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1346,(R Z5456 u91 91),Z1346,Z1346⟩,⟨Z2441,Z6600,Z2441,Z2441⟩,⟨Z3551,(R Z7461 u99 99),Z3551,Z3551⟩⟩,⟨⟨Z618,(R (R (R Z4826 u32 32) u76 76) u96 96),Z618,Z618⟩,⟨Z1723,(R (R Z5617 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2757,Z6787,Z2757,Z2757⟩,⟨Z3752,Z7651,Z3752,Z3752⟩⟩,⟨⟨Z884,Z4992,Z884,Z884⟩,⟨Z1900,Z5785,Z1900,Z1900⟩,⟨(R u121 Z2963 121),(R Z6915 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4004 u76 76),(R Z7840 u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4423 u32 32) u96 96),Z163,Z163⟩,⟨Z1126,Z5365,Z1126,Z1126⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6380,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3373,Z7259,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),Z4616,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R Z5511 u32 32) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u121 Z2544 121),Z6672,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,Z7512,Z3595,Z3595⟩⟩,⟨⟨(R u10 Z657 10),(R Z4850 u76 76),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1751,(R (R Z5645 u32 32) u96 96),Z1751,Z1751⟩,⟨(R u126 Z2816 126),Z6810,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3791,(R (R Z7713 u99 99) u104 104),Z3791,Z3791⟩⟩,⟨⟨Z915,(R Z5193 u91 91),Z915,Z915⟩,⟨(R (R Z1948 u46 46) u54 54),Z5956,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),(R Z6952 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4239,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1013 84),Z5248,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1993 7),Z6056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),Z6993,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z268,(R (R Z4454 u32 32) u96 96),Z268,Z268⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5408,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2344,(R Z6468 u99 99),Z2344,Z2344⟩,⟨Z3443,Z7308,Z3443,Z3443⟩⟩,⟨⟨(R u10 Z459 10),(R Z4741 u76 76),(R u10 Z459 10),(R u10 Z459 10)⟩,⟨(R u126 Z1536 126),Z5565,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2617,Z6730,Z2617,Z2617⟩,⟨Z3670,(R (R Z7559 u104 104) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),(R Z4893 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,Z5698,Z1790,Z1790⟩,⟨Z2866,(R Z6841 u99 99),Z2866,Z2866⟩,⟨Z3858,(R Z7760 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,Z4291,Z35,Z35⟩,⟨Z1053,Z5303,Z1053,Z1053⟩,⟨(R u57 Z2091 57),(R Z6216 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3256,(R (R Z7020 u99 99) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z304 7),Z4496,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1288,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1288,Z1288⟩,⟨Z2413,Z6548,Z2413,Z2413⟩,⟨Z3503,(R (R Z7378 u99 99) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z551,(R Z4794 u76 76),Z551,Z551⟩,⟨(R u1 Z1666 1),(R (R Z5602 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6766,Z2669,Z2669⟩,⟨Z3712,(R Z7603 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z847 65),(R Z4965 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5755,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2951 121),(R (R Z6864 u99 99) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3976 u76 76),(R Z7806 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4370 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5343 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u108 Z2173 108),Z6316,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3331,(R Z7213 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z336 7),Z4539,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1355,(R Z5469 u91 91),Z1355,Z1355⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6620,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3568,(R (R Z7469 u99 99) u104 104),Z3568,Z3568⟩⟩,⟨⟨Z631,(R (R (R Z4830 u32 32) u76 76) u96 96),Z631,Z631⟩,⟨Z1730,(R (R Z5623 u32 32) u96 96),Z1730,Z1730⟩,⟨Z2766,Z6793,Z2766,Z2766⟩,⟨Z3757,(R Z7662 u104 104),Z3757,Z3757⟩⟩,⟨⟨(R u84 Z894 84),Z5013,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1914,Z5812,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6925 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4428 u32 32) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1161 71),Z5373,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6394 u116 116),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3382,(R Z7265 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5516 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2556,Z6708,Z2556,Z2556⟩,⟨Z3620,Z7522,Z3620,Z3620⟩⟩,⟨⟨Z681,(R Z4859 u76 76),Z681,Z681⟩,⟨Z1755,(R (R Z5652 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2837,Z6815,Z2837,Z2837⟩,⟨Z3801,(R Z7734 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5204,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1959,Z5980,Z1959,Z1959⟩,⟨(R u121 Z3055 121),Z6961,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5266,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z6084 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3208 126),(R Z6999 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z284,(R (R Z4464 u32 32) u96 96),Z284,Z284⟩,⟨(R u57 Z1239 57),Z5417,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6486 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3455,Z7335,Z3455,Z3455⟩⟩,⟨⟨Z499,(R Z4746 u76 76),Z499,Z499⟩,⟨(R Z1547 u96 96),(R (R Z5587 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2629,Z6752,Z2629,Z2629⟩,⟨Z3675,Z7578,Z3675,Z3675⟩⟩,⟨⟨Z758,(R Z4900 u76 76),Z758,Z758⟩,⟨Z1821,Z5715,Z1821,Z1821⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6849 u99 99),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z3862,(R Z7768 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4300,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R Z5317 u91 91),Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z6244,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3260 u128 128),Z7026,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4506,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1325,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1325,Z1325⟩,⟨Z2427,(R Z6562 u116 116),Z2427,Z2427⟩,⟨Z3521,Z7413,Z3521,Z3521⟩⟩,⟨⟨(R u10 Z558 10),(R (R Z4801 u76 76) u91 91),(R u10 Z558 10),(R u10 Z558 10)⟩,⟨(R u65 Z1695 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6772 u99 99),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3718,Z7622,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4981 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5766,Z1885,Z1885⟩,⟨(R u121 Z2955 121),(R Z6869 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3988 u76 76),(R (R Z7818 u99 99) u104 104),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5348 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z2210 u44 44),Z6350,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3341,Z7232,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1365,(R Z5480 u91 91),Z1365,Z1365⟩,⟨(R u57 Z2512 57),(R (R Z6636 u99 99) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R (R Z7481 u104 104) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4836 u32 32) u76 76) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1739,(R (R Z5628 u32 32) u96 96),Z1739,Z1739⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6799 u99 99),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3778,(R Z7673 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u84 Z902 84),Z5020,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1922,Z5833,Z1922,Z1922⟩,⟨(R u57 Z3020 57),Z6937,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4432 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5378,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z6412,Z2295,Z2295⟩,⟨Z3388,(R Z7272 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z402 1),Z4679,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1475,Z5522,Z1475,Z1475⟩,⟨(R (R Z2581 u54 54) u58 58),Z6715,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3641,(R Z7526 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R Z699 u74 74),(R Z4864 u76 76),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1759,Z5662,Z1759,Z1759⟩,⟨(R u120 Z2853 120),Z6820,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3808,(R Z7739 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u84 Z947 84),(R Z5221 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1972 u104 104),Z5996,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3071,Z6974,Z3071,Z3071⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29573 ok29573)
