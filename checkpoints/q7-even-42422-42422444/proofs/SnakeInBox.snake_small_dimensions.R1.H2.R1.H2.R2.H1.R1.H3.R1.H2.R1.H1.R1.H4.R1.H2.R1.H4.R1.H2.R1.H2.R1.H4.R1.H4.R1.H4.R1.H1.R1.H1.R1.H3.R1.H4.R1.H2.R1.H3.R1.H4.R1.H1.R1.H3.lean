import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s36609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 7453151215494289850380) (lf 57349)) (node (lf 58827831877675) (lf 7896071238244798824472) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206729) (lf 8855446061760190873654) (lf 15101206729) (lf 15101206729)) (node (lf 1080995317645164718) (lf 1130496974353940492) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9887652990688889487364) (lf 1053936880133685292) (lf 999880487445512212) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 8486322023603420708908) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 1117024657037197370) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056427) (lf 1130525562596212762) (lf 2056427) (lf 2056427))) (node (node (lf 46732801122323) (lf 105562176651328) (lf 114354578571302) (lf 46732801122323)) (node (lf 4228309023) (lf 9150638997438796218412) (lf 4228309023) (lf 4228309023)) (node (lf 1004422578034032798) (lf 9150566955237920948296) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293463) (lf 138004682096688) (lf 3293463) (lf 3293463))) (node (node (lf 1548429) (lf 1117018059967332359) (lf 1548429) (lf 1548429)) (node (lf 12101460469257547055112) (lf 8855446060660679245876) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1974503) (lf 9150612001129799385178) (lf 1974503) (lf 1974503)) (node (lf 3293511) (lf 936830091722391560) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335429) (lf 94567060045835) (lf 76970511958028) (lf 1335429)) (node (lf 24741897609229) (lf 963853888913047576) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 1008911876090232890) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 134700106809364) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 1026919677798285323) (lf 936831191234166806) (lf 647215)) (node (lf 65424633159703) (lf 864785692092792876) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 1080969471202066496) (lf 119311441666201) (lf 119311441666201)) (node (lf 210014103650366) (lf 138002668584996) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 47832447000599) (lf 109960223162440) (lf 114354578571312) (lf 47832447000599)) (node (lf 17248559295) (lf 981883680853540916) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564909264) (lf 1026938369496236116) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227943) (lf 1130525565414785092) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 7084324427007554584600) (lf 12819095703) (lf 12819095703)) (node (lf 15772377291) (lf 981884780365168694) (lf 15772377291) (lf 15772377291)) (node (lf 1630363545429098570) (lf 8855473108646722584676) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539285) (lf 999883785980035080) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 83566776221707) (lf 81368558370836) (lf 1409392645)) (node (lf 4228259887) (lf 8634085116382599184408) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 119852807913530) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 1130488178931875862) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 981884783385329718) (lf 999881586957139990) (lf 7600842271574581133446)) (node (lf 12953493657) (lf 9150485875051465343020) (lf 12953493657) (lf 12953493657)) (node (lf 52232909840411) (lf 8855446067257749012544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 138002265882662) (lf 3293443) (lf 3293443))) (node (node (lf 1261056275853262868) (lf 126452897726548) (lf 999906875724578884) (lf 1261056275853262868)) (node (lf 55531042021443) (lf 9150449850652492824628) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 1053967664244621396) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 1130525565817438282) (lf 3244337) (lf 3244337))) (node (node (lf 1008911880251703440) (lf 7896017195049270280216) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 129755929673868) (lf 9150449851752004452406) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906726117) (lf 137999044263944) (lf 15906726117) (lf 15906726117)) (node (lf 3539297) (lf 118753161773064) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40133852274697) (lf 1116976279532273688) (lf 882786895388868628) (lf 40133852274697)) (node (lf 62126769446957) (lf 7379508371979579588652) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621101266) (lf 1053962166686400570) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7986798647) (lf 1103512760656707606) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 119852807700491) (lf 107756837699620) (lf 1812127763)) (node (lf 12685058221) (lf 8412697176895033917484) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938719) (lf 1035937872303784008) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244301) (lf 1130522265135022122) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 1117010364392734806) (lf 8191327260602071187536) (lf 50031738707987)) (node (lf 98531217785703672605851654) (lf 1080962874132299828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 8634103164865969160278) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211583) (lf 765688905285599240) (lf 3211583) (lf 3211583))) (node (node (lf 55528894341157) (lf 8633895965198249279512) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972619) (lf 1116992771199762486) (lf 14966972619) (lf 14966972619)) (node (lf 7449960551) (lf 138002265882632) (lf 7449960551) (lf 7449960551)) (node (lf 3244399) (lf 130849266253832) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548869) (lf 3539321) (lf 8781316788803793485836) (lf 548869)) (node (lf 90068884532267569981440010) (lf 8633941001194523066392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174948497) (lf 8855464076158700388406) (lf 16174948497) (lf 16174948497)) (node (lf 202317723713616) (lf 1130507969470382092) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11610988677) (lf 98965106671668) (lf 8191291198819703324692) (lf 11610988677)) (node (lf 1482805) (lf 864785690750566444) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 8265042170506912530496) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056381) (lf 134701583253540) (lf 2056381) (lf 2056381))) (node (node (lf 10182981044251920580612) (lf 1008911878707740736) (lf 972891874627551270) (lf 10182981044251920580612)) (node (lf 105565935550622) (lf 7379517383576880857140) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018385) (lf 9150593976835685220424) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522841) (lf 1130514569895690302) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 1053968763756265483) (lf 4228112411) (lf 4228112411)) (node (lf 14564335817) (lf 8855464075059188760628) (lf 14564335817) (lf 14564335817)) (node (lf 16712081637) (lf 8855491117547673960538) (lf 16712081637) (lf 16712081637)) (node (lf 3162443) (lf 82465788182536) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 9060384779) (lf 882782497476739084) (lf 1335431)) (node (lf 1351104630041640972) (lf 1053925882802634776) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 1080969471201902650) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 134700106907668) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 1053941275965161483) (lf 82468070096918) (lf 1302673)) (node (lf 12282388631) (lf 8412580083304722071596) (lf 12282388631) (lf 12282388631)) (node (lf 1008925627905540248) (lf 8634040102376557953088) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248952545) (lf 134706147213348) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517546408279781031942) (lf 981894678989979720) (lf 999917870841004080) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 1053941275965210676) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1117010363385823316) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 138002265882694) (lf 3162411) (lf 3162411))) (node (node (lf 1581215) (lf 8043555118842196099096) (lf 1581215) (lf 1581215)) (node (lf 14027415749) (lf 1053942375476838454) (lf 14027415749) (lf 14027415749)) (node (lf 13355938164155175485482) (lf 9150666049822886068324) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539287) (lf 107756703236104) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630683653) (lf 900803497418096664) (lf 765693303332323348) (lf 4630683653)) (node (lf 7449468971) (lf 8634103130781108699160) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 128649974677562) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040053) (lf 134700241125398) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 1053942377423388726) (lf 8781587010278994346006) (lf 5435957261)) (node (lf 2040001) (lf 1026915279752036396) (lf 2040001) (lf 2040001)) (node (lf 1126021967331868826) (lf 8855464081656258527296) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3449251) (lf 138003205521446) (lf 3449251) (lf 3449251))) (node (node (lf 10268893333) (lf 131948912214023) (lf 8191327254005001420868) (lf 10268893333)) (node (lf 13490495683) (lf 8265042163909842763828) (lf 13490495683) (lf 13490495683)) (node (lf 1876069) (lf 1080990361923141716) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 1103503968455868496) (lf 3424565) (lf 3424565))) (node (node (lf 3422855203) (lf 8486313005409049673752) (lf 3422855203) (lf 3422855203)) (node (lf 5436465223) (lf 8412616117599299239990) (lf 5436465223) (lf 5436465223)) (node (lf 1974509) (lf 16844636168) (lf 1974509) (lf 1974509)) (node (lf 3457381) (lf 936853181466918920) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205143287027277830) (lf 900814492534374444) (lf 999880487445331988) (lf 9740205143287027277830)) (node (lf 11216124826914795126800) (lf 8486313016404165951532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568621101206) (lf 1053965465221333050) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16577781943) (lf 134700509478938) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 126450682773515) (lf 118753161953316) (lf 5570256915)) (node (lf 35738356244535) (lf 9150566939844758159404) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376054815) (lf 8043744296414825070664) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 138001460478000) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 1080983766396960858) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1646665) (lf 8486466143189543338036) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 8855473100950141190230) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408193) (lf 909804095508938760) (lf 3408193) (lf 3408193))) (node (node (lf 10773348927599370608674) (lf 900803493190123544) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1712209) (lf 8634040096878999814198) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 138003205521416) (lf 7449927759) (lf 7449927759)) (node (lf 3408241) (lf 1071971067906097160) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 6272586616372495335436) (lf 548875)) (node (lf 783720904639398026) (lf 7896107267041817853976) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 9150620988537844842550) (lf 5839167571) (lf 5839167571)) (node (lf 16175194349) (lf 137998105100300) (lf 16175194349) (lf 16175194349))) (node (node (lf 139271) (lf 900818886352863243) (lf 7674539171474529533974) (lf 139271)) (node (lf 1387137825643986964) (lf 981879282807029804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287234073) (lf 8855337980866691924032) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007277) (lf 134702925594660) (lf 2007277) (lf 2007277))) (node (node (lf 12147957909) (lf 1053947873035026443) (lf 8781505956480817807402) (lf 12147957909)) (node (lf 1581121) (lf 8412535051706494795828) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 9150611991234194735176) (lf 15101321433) (lf 15101321433)) (node (lf 3277083) (lf 1103512763341062206) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1117019159478976523) (lf 6375858207) (lf 6375858207)) (node (lf 12175256455500754599946) (lf 9150620987438333214772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1876169) (lf 8855464099248444571744) (lf 1876169) (lf 1876169)) (node (lf 3342667) (lf 882787994900283400) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 128651921014795) (lf 7969930265536739541004) (lf 1335443)) (node (lf 129754989961386) (lf 8412679151501408124952) (lf 129754989961386) (lf 129754989961386)) (node (lf 5704933397) (lf 981894675969933370) (lf 5704933397) (lf 5704933397)) (node (lf 2007251) (lf 134700107087892) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 1116991672695062580) (lf 7969849206241004863510) (lf 1433739)) (node (lf 1499317) (lf 9150449846254446313516) (lf 1499317) (lf 1499317)) (node (lf 1117015867454455960) (lf 8412697187890150195264) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162371) (lf 16442064934) (lf 3162371) (lf 3162371))) (node (node (lf 7896026202252887867526) (lf 1053952273028038728) (lf 936853181466984510) (lf 7896026202252887867526)) (node (lf 5570617411) (lf 864790090139303988) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 1080983764853276756) (lf 6913024035) (lf 6913024035)) (node (lf 3309867) (lf 138003205521478) (lf 3309867) (lf 3309867))) (node (node (lf 1253521) (lf 8633850929201975492632) (lf 1253521) (lf 1253521)) (node (lf 13624713357) (lf 864791189650931766) (lf 13624713357) (lf 13624713357)) (node (lf 131407411962059) (lf 9150666053121420951658) (lf 131407411962059) (lf 131407411962059)) (node (lf 3211615) (lf 122052099227656) (lf 3211615) (lf 3211615)))) (node (node (node (lf 107762072780933) (lf 981868290710913048) (lf 81368558387220) (lf 107762072780933)) (node (lf 12819226795) (lf 8855473066865280729112) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 1008923970718318650) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991351) (lf 1130511268676403222) (lf 991351) (lf 991351))) (node (node (lf 1187981) (lf 1116992772206690358) (lf 7674728324857902694426) (lf 1187981)) (node (lf 34638576050203) (lf 1116987273641623596) (lf 34638576050203) (lf 34638576050203)) (node (lf 745557) (lf 9150620994035402981440) (lf 745557) (lf 745557)) (node (lf 3383707) (lf 138004682096678) (lf 3383707) (lf 3383707))) (node (node (lf 14563877015) (lf 136348502523988) (lf 999910174259494982) (lf 14563877015)) (node (lf 15369543813) (lf 8855337974269622157364) (lf 15369543813) (lf 15369543813)) (node (lf 1603336999258325028) (lf 1117024657037197396) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408183) (lf 1130534362850115672) (lf 3408183) (lf 3408183))) (node (node (lf 3422904355) (lf 819738698957897752) (lf 3422904355) (lf 3422904355)) (node (lf 6375989323) (lf 9150485880549023481910) (lf 6375989323) (lf 6375989323)) (node (lf 1941677) (lf 16844718088) (lf 1941677) (lf 1941677)) (node (lf 3408231) (lf 909834881834975240) (lf 3408231) (lf 3408231)))) (node (node (node (lf 614411) (lf 963864887317676076) (lf 882786895523250196) (lf 614411)) (node (lf 1466419) (lf 819749694074175532) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 1053967664244621370) (lf 48934106603593) (lf 48934106603593)) (node (lf 25233924214) (lf 137999044444186) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161191059) (lf 131950455947322) (lf 4698013734) (lf 14161191059)) (node (lf 4362592311) (lf 8855446056262632734764) (lf 4362592311) (lf 4362592311)) (node (lf 123710025162959) (lf 8634040106774604464200) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 138002265882672) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 1035951066443415563) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933703852103) (lf 8265123228703135580212) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 9150666042126304673878) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 675621309442588680) (lf 3522881) (lf 3522881))) (node (node (lf 56628540203047) (lf 1008889885857628184) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750363153) (lf 8412697182392592056374) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090831) (lf 138004682096648) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539313) (lf 5682263784414951669772) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 76970511859724) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 8486403077401597247512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107619411) (lf 900825483422728250) (lf 6107619411) (lf 6107619411)) (node (lf 17248952529) (lf 1103500665357533196) (lf 17248952529) (lf 17248952529))) (node (node (lf 253963) (lf 963869282075574283) (lf 936831191234150422) (lf 253963)) (node (lf 1499191) (lf 1053936877918699564) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1008911876090396736) (lf 123709622509769) (lf 123709622509769)) (node (lf 7449862207) (lf 16844898340) (lf 7449862207) (lf 7449862207))) (node (node (lf 30238247673875) (lf 1080969471201902603) (lf 1071961172301299760) (lf 30238247673875)) (node (lf 175926223028272) (lf 864790088797077556) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441489) (lf 8855491107652069310536) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227941) (lf 1103496271069052996) (lf 3227941) (lf 3227941))) (node (node (lf 1826975) (lf 1117024657037197323) (lf 1826975) (lf 1826975)) (node (lf 14698537163) (lf 864791188308705334) (lf 14698537163) (lf 14698537163)) (node (lf 2040009) (lf 9150621011627589025888) (lf 2040009) (lf 2040009)) (node (lf 3277139) (lf 999881586956746760) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 810731504870522904) (lf 675621312663830548) (lf 872488965)) (node (lf 129754989961356) (lf 8412697165899917639704) (lf 129754989961356) (lf 129754989961356)) (node (lf 5704818709) (lf 1053952271081603130) (lf 5704818709) (lf 5704818709)) (node (lf 2023603) (lf 1130517865612050452) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 100061195714567) (lf 8781532967083465801750) (lf 1695879)) (node (lf 1499289) (lf 8265042159511796252716) (lf 1499289) (lf 1499289)) (node (lf 6107586635) (lf 9150566950839874437184) (lf 6107586635) (lf 6107586635)) (node (lf 3227907) (lf 138001863180326) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 119855827861588) (lf 7969930293024530235454) (lf 13745439023113)) (node (lf 14161584323) (lf 8412580087702768582708) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 1053965465221333076) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 1103496271471706186) (lf 3457325) (lf 3457325))) (node (node (lf 1843345) (lf 810731499703140376) (lf 1843345) (lf 1843345)) (node (lf 15906513037) (lf 8412580088802280210486) (lf 15906513037) (lf 15906513037)) (node (lf 9224444023324234498218) (lf 137998641561608) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3342687) (lf 104457765781512) (lf 3342687) (lf 3342687)))) (node (node (node (lf 319495) (lf 1035911486239457304) (lf 999880487445250068) (lf 319495)) (node (lf 35737416622125) (lf 9150666008041444212760) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653084887) (lf 1080981565829988410) (lf 135804653084887) (lf 135804653084887)) (node (lf 974951) (lf 1103496267982045206) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 9060384826) (lf 93463186325540) (lf 1543675923)) (node (lf 1414162721943142426) (lf 8634040091381441675308) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338139) (lf 963880277192114248) (lf 6510338139) (lf 6510338139)) (node (lf 3293449) (lf 1130511270018580522) (lf 3293449) (lf 3293449))) (node (node (lf 14563877013) (lf 1026938371845161046) (lf 999917870841004102) (lf 14563877013)) (node (lf 56630687899719) (lf 1008905279020630068) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 8634085150467459645526) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 675616911396012040) (lf 3391803) (lf 3391803))) (node (node (lf 29140078338083) (lf 7896026202248525037592) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449862223) (lf 1026920777310175286) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929871) (lf 138001863180296) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391851) (lf 111055641034760) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1663115) (lf 1035922481355735084) (lf 8781532965983954173972) (lf 1663115)) (node (lf 3557187603) (lf 7896026213243641315372) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 1080990361923141690) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018073) (lf 137999044624410) (lf 17249018073) (lf 17249018073))) (node (node (lf 7748434236364146507923) (lf 136347495383051) (lf 107756837699622) (lf 7748434236364146507923)) (node (lf 4228341815) (lf 9150611975841031946284) (lf 4228341815) (lf 4228341815)) (node (lf 8265145767599913156766) (lf 8412697192288196706376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162391) (lf 138003205521456) (lf 3162391) (lf 3162391))) (node (node (lf 10403094669) (lf 1117015860944044043) (lf 10403094669) (lf 10403094669)) (node (lf 44535120437257) (lf 8855419039062914973748) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023753) (lf 8855446081551400173658) (lf 15504023753) (lf 15504023753)) (node (lf 3227973) (lf 855765297221763080) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912193109417990) (lf 1080947480969297944) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12396716473473078771728) (lf 9150566945342316298294) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1080995317913796814) (lf 134699569938444) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3539315) (lf 666609713886167052) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 7674512144379207122956) (lf 90117)) (node (lf 58827831894059) (lf 8265006119719660945432) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948553) (lf 9150593966940080570422) (lf 16174948553) (lf 16174948553)) (node (lf 1076488969238724782) (lf 134699570036748) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1206988890464952330) (lf 1080958477629521964) (lf 7674755343157132083220) (lf 1206988890464952330)) (node (lf 12148170899) (lf 8633895976193365557292) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 900825484228100160) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 1130534358689366042) (lf 2056411) (lf 2056411))) (node (node (lf 29138736029701) (lf 105558753935371) (lf 118753161953318) (lf 29138736029701)) (node (lf 96111964126363120197550110) (lf 9150666019036560490540) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 8412724213885960978504) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 1130511271360757822) (lf 3326231) (lf 3326231))) (node (node (lf 103364428988556) (lf 1117018060974129252) (lf 103364428988556) (lf 103364428988556)) (node (lf 12101460473106039078920) (lf 9150593965840568942644) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711999689) (lf 8634112174264247173210) (lf 16711999689) (lf 16711999689)) (node (lf 3342663) (lf 972858889278226440) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 100064618266635) (lf 936825693676109836) (lf 1597573)) (node (lf 26941055082509) (lf 1008889885857841176) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1026926274868150330) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 134700106825748) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 1035926879402246196) (lf 972859988790001686) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 7896071249239915102252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 1116998268757901376) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018097) (lf 134704670638116) (lf 17249018097) (lf 17249018097))) (node (node (lf 84022336846697872777953286) (lf 963880277192015879) (lf 118753161953328) (lf 84022336846697872777953286)) (node (lf 1581245) (lf 1008905279020417076) (lf 1581245) (lf 1581245)) (node (lf 1859683) (lf 1035945568885194836) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 1103512763743715396) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 7379472332187444281368) (lf 14966579351) (lf 14966579351)) (node (lf 129207314800843) (lf 1008906378532044854) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098538) (lf 9150621013826612281444) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359063) (lf 93461307228168) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 864774700399067160) (lf 936830091722522644) (lf 2483134469)) (node (lf 7449485359) (lf 8855446045267516456984) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 123151745450042) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 137998775910422) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1008906381149601846) (lf 7969903249436533407766) (lf 1187857)) (node (lf 1482905) (lf 963864884029325356) (lf 1482905) (lf 1482905)) (node (lf 122610245001371) (lf 9150593972437638709312) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 134704133701670) (lf 3318163) (lf 3318163))) (node (node (lf 10330573011789929414664) (lf 126450682986507) (lf 1071964470836248644) (lf 10330573011789929414664)) (node (lf 55531042054213) (lf 900818887158333492) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1080989262411497556) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 1130534361910591562) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 8043591147639215128600) (lf 1335331) (lf 1335331)) (node (lf 129756332327052) (lf 900819986669961270) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941739) (lf 16441966600) (lf 1941739) (lf 1941739)) (node (lf 3375461) (lf 122052099309576) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9739988966106397196292) (lf 810742494416699403) (lf 81368558469140) (lf 9739988966106397196292)) (node (lf 62125695672337) (lf 810742496564248620) (lf 62125695672337) (lf 62125695672337)) (node (lf 999917878962176150) (lf 1080983764853276730) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986667575) (lf 1130534358420930582) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 123154362794042) (lf 936856480001851428) (lf 3422740499)) (node (lf 1548469) (lf 8486484153190006341676) (lf 1548469) (lf 1548469)) (node (lf 6376087631) (lf 1053952271081701448) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 1130525563669954602) (lf 3293453) (lf 3293453))) (node (node (lf 10404224882845061103626) (lf 1008926172358901850) (lf 8781623070961850581072) (lf 10404224882845061103626)) (node (lf 98531217821732469624815622) (lf 1116991671688134708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 8855464093750886432854) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 76969035268104) (lf 3309887) (lf 3309887))) (node (node (lf 55528357404677) (lf 8855256894083166552088) (lf 55528357404677) (lf 55528357404677)) (node (lf 16040714443) (lf 8265105215404137693238) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833871) (lf 134704133701640) (lf 61030076833871) (lf 61030076833871)) (node (lf 3285391) (lf 972888576092618760) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286727) (lf 3187075) (lf 675616914617319436) (lf 286727)) (node (lf 96218878664867) (lf 8855301930079440338968) (lf 96218878664867) (lf 96218878664867)) (node (lf 132506252353737) (lf 9150611981338590085174) (lf 132506252353737) (lf 132506252353737)) (node (lf 202317723713584) (lf 1103489670241091596) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1155205) (lf 98959939239947) (lf 8191327227616722354196) (lf 1155205)) (node (lf 29140480991253) (lf 900814488306401324) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972287513) (lf 8412616123096857378880) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105589) (lf 138000118136868) (lf 2105589) (lf 2105589))) (node (node (lf 10182981059645083369476) (lf 1035933476472012864) (lf 999913472794427430) (lf 10182981059645083369476)) (node (lf 105565935485086) (lf 819754093865517108) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457315920) (lf 8486529204579442917448) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162395) (lf 1103496270666399806) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 1080990363466727526) (lf 6375596059) (lf 6375596059)) (node (lf 118761216090308) (lf 9150611980239078457396) (lf 118761216090308) (lf 118761216090308)) (node (lf 16175112393) (lf 9150639022727563657306) (lf 16175112393) (lf 16175112393)) (node (lf 3195211) (lf 82465922400264) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 117656804573195) (lf 7969876222341210996748) (lf 1597575)) (node (lf 103915460059277) (lf 1080947480969510936) (lf 103915460059277) (lf 103915460059277)) (node (lf 981902380672499858) (lf 1116998268757737530) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023669) (lf 137998641790996) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 1053941278180196404) (lf 936831191234248726) (lf 1433745)) (node (lf 12819292311) (lf 8486367059599694495788) (lf 12819292311) (lf 12819292311)) (node (lf 1117015867454570648) (lf 8855401031261475225664) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17248952513) (lf 138004682096676) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782161559) (lf 1008916276754251848) (lf 882809985267433534) (lf 118209782161559)) (node (lf 5033730115) (lf 1080962874132086836) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 1026940568519524436) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 134704133701702) (lf 3195179) (lf 3195179))) (node (node (lf 1843359) (lf 8264916047727113371672) (lf 1843359) (lf 1843359)) (node (lf 15906513099) (lf 1080963973643714614) (lf 15906513099) (lf 15906513099)) (node (lf 131407546245347) (lf 8855491124144743727206) (lf 131407546245347) (lf 131407546245347)) (node (lf 3178841) (lf 4697931784) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630814725) (lf 900803493189845003) (lf 81367081992212) (lf 4630814725)) (node (lf 4228243495) (lf 8855464059666025971736) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 131948912214074) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007269) (lf 137998776008726) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 1053942375476805643) (lf 8191327228716233981974) (lf 3288473609)) (node (lf 2039961) (lf 1035922479140995116) (lf 2039961) (lf 2039961)) (node (lf 1126021967331803290) (lf 9150611986836148224064) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3482023) (lf 134705073340454) (lf 3482023) (lf 3482023))) (node (node (lf 10268893333) (lf 131950455947348) (lf 8781623064364780814404) (lf 10268893333)) (node (lf 15369543875) (lf 8412616116499787612212) (lf 15369543875) (lf 15369543875)) (node (lf 55531981545509) (lf 1117019159478976596) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473717) (lf 1130525566220091472) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 8633886957998994522136) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 8486403093894271664182) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 134701583253512) (lf 16175177901) (lf 16175177901)) (node (lf 3506533) (lf 972881979022753800) (lf 3506533) (lf 3506533)))) (node (node (node (lf 106507) (lf 94563637493767) (lf 855765297758978068) (lf 106507)) (node (lf 91882494649641645491191824) (lf 8633886968994110799916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568553951382) (lf 1080987063388209210) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 137999044362266) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 128651921014842) (lf 972891874627551268) (lf 10134659219)) (node (lf 35738356244511) (lf 8412724198492798189612) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 8265105225299742343240) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 134703328297008) (lf 3244303) (lf 3244303))) (node (node (lf 14698143899) (lf 1117012563415990362) (lf 14698143899) (lf 14698143899)) (node (lf 44535120453701) (lf 8634040095779488186420) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238163494748198) (lf 9150621006130030886998) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440961) (lf 936825693675814920) (lf 3440961) (lf 3440961))) (node (node (lf 10773348923200854310916) (lf 83568521330712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750412361) (lf 8855401025763917086774) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 134705073340424) (lf 7449927727) (lf 7449927727)) (node (lf 3441009) (lf 999917870841004040) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 7674539165976971395084) (lf 286739)) (node (lf 8633859947400709554314) (lf 8043681219631762702360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 8855491097756464660534) (lf 6107603027) (lf 6107603027)) (node (lf 17248952559) (lf 1103492968776024076) (lf 17248952559) (lf 17248952559))) (node (node (lf 253969) (lf 98965106884660) (lf 7969687076654419230742) (lf 253969)) (node (lf 169328347742228) (lf 1008900880973905964) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769369) (lf 9150485886046581620800) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007229) (lf 138001460477988) (lf 2007229) (lf 2007229))) (node (node (lf 12147925125) (lf 1053947875249963072) (lf 972870983906541610) (lf 12147925125)) (node (lf 175926223028272) (lf 8633895980591412068404) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 8634112164368642523208) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293467) (lf 1130534361105285182) (lf 3293467) (lf 3293467))) (node (node (lf 1302683) (lf 1080992562489983082) (lf 1302683) (lf 1302683)) (node (lf 12175328513094792527882) (lf 8855491096656953032756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712081609) (lf 9150612004428334268512) (lf 16712081609) (lf 16712081609)) (node (lf 3178833) (lf 82468069883912) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 136348502523915) (lf 8191327223218675843084) (lf 1597587)) (node (lf 129753983303820) (lf 8634040080386325397528) (lf 129753983303820) (lf 129753983303820)) (node (lf 5973385285) (lf 1008916274136809530) (lf 5973385285) (lf 5973385285)) (node (lf 2056439) (lf 137998641971220) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 1116991671687872523) (lf 882787995034877974) (lf 1695883)) (node (lf 12282405017) (lf 900814489111822380) (lf 12282405017) (lf 12282405017)) (node (lf 1794139) (lf 8486484164185122619456) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 16844718118) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551489900678) (lf 1080973870792310856) (lf 972881979022819390) (lf 7896026205551489900678)) (node (lf 5570650179) (lf 7896071253637961613364) (lf 5570650179) (lf 5570650179)) (node (lf 7181459523) (lf 1117012562409111636) (lf 7181459523) (lf 7181459523)) (node (lf 3375405) (lf 134705073340486) (lf 3375405) (lf 3375405))) (node (node (lf 1581209) (lf 8855211858086892765208) (lf 1581209) (lf 1581209)) (node (lf 15906463885) (lf 7896071254737473241142) (lf 15906463885) (lf 15906463885)) (node (lf 131407411962027) (lf 134699569741832) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244383) (lf 882798990016725000) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1105927) (lf 1008889888475185176) (lf 909808493555662868) (lf 1105927)) (node (lf 16040452267) (lf 9150620972045170425880) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 1026938369496236090) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 134700241305622) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 105557411708935) (lf 972862187813519386) (lf 14026940557)) (node (lf 1414164371814629418) (lf 8265105209906579554348) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794709) (lf 8855491103254022799424) (lf 794709) (lf 794709)) (node (lf 3178761) (lf 134701583302698) (lf 3178761) (lf 3178761))) (node (node (lf 14563877015) (lf 136347495596043) (lf 972891874627551302) (lf 14563877015)) (node (lf 1026930679425286276) (lf 9150485879449511854132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 195719848296484) (lf 8486484176279750525014) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424567) (lf 1103512765488545886) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 7084369463003828371480) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 963870381587464246) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 134702925594632) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 936856480001851400) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155211) (lf 981879282806915079) (lf 7453367392674450538516) (lf 1155211)) (node (lf 3691421747) (lf 7084369473998944649260) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1080989262411497530) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 1130507970409906202) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 131948912001035) (lf 104458302767142) (lf 10403111059)) (node (lf 4362592303) (lf 9150593961442522431532) (lf 4362592303) (lf 4362592303)) (node (lf 122610245099727) (lf 8855401035659521736776) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178773) (lf 134704133701680) (lf 3178773) (lf 3178773))) (node (node (lf 1269909) (lf 1080987064931844192) (lf 1269909) (lf 1269909)) (node (lf 44535120453641) (lf 8412697181293080428596) (lf 44535120453641) (lf 44535120453641)) (node (lf 135255904018658) (lf 8412724223781565628506) (lf 135255904018658) (lf 135255904018658)) (node (lf 3547567) (lf 81366276538376) (lf 3547567) (lf 3547567))) (node (node (lf 10846928735012479320070) (lf 1026904284635545624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843385361) (lf 8486484158687564480566) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090799) (lf 1103463281961631756) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359091) (lf 666609713080860684) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 76970511876108) (lf 1106053)) (node (lf 1417261) (lf 8633977029991542095896) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 105558753935418) (lf 5839151171) (lf 5839151171)) (node (lf 1153054011731837136) (lf 1130525561656688652) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 253959) (lf 981883680853491723) (lf 972859988789985302) (lf 253959)) (node (lf 34638307680295) (lf 1080958476085575724) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930391) (lf 1026926274868314176) (lf 136904298930391) (lf 136904298930391)) (node (lf 210014640652382) (lf 134703730999332) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 47830433718291) (lf 1116998268757737479) (lf 107756837699632) (lf 47830433718291)) (node (lf 21475369008) (lf 900818886352912436) (lf 21475369008) (lf 21475369008)) (node (lf 15101272273) (lf 9150639012831959007304) (lf 15101272273) (lf 15101272273)) (node (lf 3309861) (lf 1130517868833275972) (lf 3309861) (lf 3309861))) (node (node (lf 10671579287) (lf 6641602569237720039448) (lf 10671579287) (lf 10671579287)) (node (lf 15772278987) (lf 900819985864540214) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664420122824) (lf 8855491120846208843872) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3391829) (lf 1071939182068416520) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 819738704125280280) (lf 7674521155976508391444) (lf 1409359877)) (node (lf 1433647) (lf 8855419023669752184856) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 1080973869248479290) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056419) (lf 1130525562193559572) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 100064618512438) (lf 909809593067552790) (lf 1433759)) (node (lf 2039991) (lf 8412616112101741101100) (lf 2039991) (lf 2039991)) (node (lf 6107586587) (lf 8412724209487914467392) (lf 6107586587) (lf 6107586587)) (node (lf 3252619) (lf 16442245158) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 123154362794068) (lf 8781623061066245931070) (lf 48929945346069)) (node (lf 15235326147) (lf 8486367063997741006900) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1080987063388209236) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 1130517869235929162) (lf 3522861) (lf 3522861))) (node (node (lf 1843393) (lf 7084360455804573614104) (lf 1843393) (lf 1843393)) (node (lf 15906414733) (lf 8486367065097252634678) (lf 15906414733) (lf 15906414733)) (node (lf 9224444023324234301610) (lf 134700240912392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440993) (lf 107756703318024) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 1053925884748972056) (lf 1071938082556919828) (lf 581639)) (node (lf 62125695688749) (lf 6715425585324827770924) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881943) (lf 1008926169741606970) (lf 122610110881943) (lf 122610110881943)) (node (lf 974935) (lf 1130517865746268182) (lf 974935) (lf 974935))) (node (node (lf 1812111379) (lf 5637619723) (lf 104458302767140) (lf 1812111379)) (node (lf 12953559221) (lf 8855401020266358947884) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 981894675970031688) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 138000118366250) (lf 3326217) (lf 3326217))) (node (node (lf 1777817) (lf 1035945571099918422) (lf 1071975465952673862) (lf 1777817)) (node (lf 56630687883331) (lf 1026919677798547508) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008066820260036) (lf 8855446079352376918102) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440955) (lf 693631310173929480) (lf 3440955) (lf 3440955))) (node (node (lf 55528357404707) (lf 8043600154838469885976) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027448523) (lf 1035927976699134006) (lf 14027448523) (lf 14027448523)) (node (lf 7584211047) (lf 16442245128) (lf 7584211047) (lf 7584211047)) (node (lf 3441003) (lf 114354578571272) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155085) (lf 1035922479140667403) (lf 909808493555925012) (lf 1155085)) (node (lf 3959873587) (lf 8043600165833586163756) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 1117019159478976570) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105593) (lf 1130514567479771162) (lf 2105593) (lf 2105593))) (node (node (lf 1220629) (lf 900825483422728199) (lf 936856480001851430) (lf 1220629)) (node (lf 4228341807) (lf 8634112148975479734316) (lf 4228341807) (lf 4228341807)) (node (lf 1008928926708973726) (lf 8486484168583169130568) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211543) (lf 134705073340464) (lf 3211543) (lf 3211543))) (node (node (lf 12684845197) (lf 1035953267681312868) (lf 12684845197) (lf 12684845197)) (node (lf 48933166948361) (lf 9150566944242804670516) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892581) (lf 9150593986731289870426) (lf 1892581) (lf 1892581)) (node (lf 3162439) (lf 882786895388639240) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120685952352403462) (lf 1116976278525132824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461298454544) (lf 8412724203990356328502) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1080995317913796782) (lf 137998104821772) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7969660049559096819724) (lf 155653)) (node (lf 90067113590792198824411146) (lf 8412580072309605793816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399313) (lf 8486529194683838267446) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 137998104920076) (lf 1974385) (lf 1974385))) (node (node (lf 1187981) (lf 1116987274648551468) (lf 7969903248337021779988) (lf 1187981)) (node (lf 12282388643) (lf 8855256905078282829868) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 7896107289032050409536) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 16441983012) (lf 2105595) (lf 2105595))) (node (node (lf 46730922074117) (lf 963875882433953856) (lf 122052099489830) (lf 46730922074117)) (node (lf 864796144030826654) (lf 819754092120686644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338137) (lf 8634085142770878251080) (lf 6510338137) (lf 6510338137)) (node (lf 3408153) (lf 134702925660222) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 1117018059967332363) (lf 1302559) (lf 1302559)) (node (lf 119311039013061) (lf 8486529193584326639668) (lf 119311039013061) (lf 119311039013061)) (node (lf 2040039) (lf 8855473103149164445786) (lf 2040039) (lf 2040039)) (node (lf 3424585) (lf 999880487445102600) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1138823) (lf 105562176487435) (lf 855760899712466956) (lf 1138823)) (node (lf 1351106279510458404) (lf 1026904284635758616) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134419) (lf 1035933474257109050) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 137998641709076) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 1035926877187244043) (lf 1071939182068547606) (lf 1187979)) (node (lf 11437512784544503578646) (lf 8043645201829859950636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930329) (lf 8412679173491640680512) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249018081) (lf 134705073340452) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517438318590189256710) (lf 963880280480464968) (lf 122052099489840) (lf 84023517438318590189256710)) (node (lf 2105537) (lf 1026919677798334516) (lf 2105537) (lf 2105537)) (node (lf 6913040483) (lf 1053959967663112276) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 1130534361507938372) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 774702704428941336) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 1026920777309962294) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 8855491123045232099428) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424599) (lf 107756703219720) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 864774695634010123) (lf 972858889278357524) (lf 4630618117)) (node (lf 3154468903) (lf 9150593950447406153752) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 125351037141050) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 137998775926806) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 1026920779659116598) (lf 7969930271034297679894) (lf 1140957193)) (node (lf 2039989) (lf 981879282807242796) (lf 2039989) (lf 2039989)) (node (lf 120410684874907) (lf 8486529200181396406336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 138002668584998) (lf 3326211) (lf 3326211))) (node (node (lf 1261056275853262856) (lf 128651921014868) (lf 7969930296323065118788) (lf 1261056275853262856)) (node (lf 55531042021381) (lf 7896107282434980642868) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442819) (lf 1117018059967332436) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 1103500669920936016) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 8264952076524132401176) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 8043681236124437119030) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 16844619784) (lf 15906726061) (lf 15906726061)) (node (lf 3391845) (lf 882809985133166600) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 94561892663303) (lf 936830091722620948) (lf 79791760533807327459983364)) (node (lf 62126769446929) (lf 7896017206044386557996) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061571222) (lf 1117012562409111610) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 134700509462554) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 125351036928011) (lf 972885277557686308) (lf 5570224147)) (node (lf 1548461) (lf 8634058105779951190060) (lf 1548461) (lf 1548461)) (node (lf 6376087583) (lf 1080973869248577608) (lf 6376087583) (lf 6376087583)) (node (lf 3326221) (lf 1130534359763107882) (lf 3326221) (lf 3326221))) (node (node (lf 10404368998033136959498) (lf 1035947770123173978) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217821735768226848774) (lf 8265105214304626065460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 9150611998930776129622) (lf 65427854647335) (lf 65427854647335)) (node (lf 3350935) (lf 882782497342062600) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275589) (lf 9150404799263056248856) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040845519) (lf 8412679167994082541622) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 138002668584968) (lf 61030076833839) (lf 61030076833839)) (node (lf 3309935) (lf 972891874627551240) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 7674521151578461880332) (lf 155659)) (node (lf 129204361732267) (lf 9150449835259330035736) (lf 129204361732267) (lf 129204361732267)) (node (lf 8855446076609906933904) (lf 8634112154473037873206) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792661942320) (lf 1130511268005314572) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1417357) (lf 864790088797028363) (lf 8781623037976501747732) (lf 1417357)) (node (lf 169328347856932) (lf 94563637608492) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426865689) (lf 8486403099391829803072) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105581) (lf 16442064932) (lf 2105581) (lf 2105581))) (node (node (lf 12147925139) (lf 1035933474257109003) (lf 999917870841004070) (lf 12147925139)) (node (lf 864796144030826654) (lf 7896026217641687826484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025179345) (lf 8634103157169387765832) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 1130517868430622782) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1080990361923141643) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 8634112153373526245428) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 9150666044325327929434) (lf 1974501) (lf 1974501)) (node (lf 3244363) (lf 82466593488904) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 123154362793995) (lf 936825693676290060) (lf 1204363)) (node (lf 130303739125901) (lf 1116976278525345816) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973385299) (lf 109956800512058) (lf 5973385299) (lf 5973385299)) (node (lf 2056437) (lf 1130507970007253012) (lf 2056437) (lf 2056437))) (node (node (lf 1695889) (lf 1080962874132037639) (lf 972859988790083606) (lf 1695889)) (node (lf 135802505322647) (lf 8633941012189639344172) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117012018962432152) (lf 9150548936441364922432) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17248821441) (lf 134701583253542) (lf 17248821441) (lf 17248821441))) (node (node (lf 6715326495144419672198) (lf 1026930675263766600) (lf 7674728344649111994430) (lf 6715326495144419672198)) (node (lf 5570601027) (lf 1116991671687921716) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1035947767908483156) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 138002668585030) (lf 3244331) (lf 3244331))) (node (node (lf 15100797081) (lf 8412490000317058220056) (lf 15100797081) (lf 15100797081)) (node (lf 14027415693) (lf 1116992771199549494) (lf 14027415693) (lf 14027415693)) (node (lf 131407546245291) (lf 9150639029324633423974) (lf 131407546245291) (lf 131407546245291)) (node (lf 3211609) (lf 114354578309128) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221601413) (lf 83571944095768) (lf 855765297221910548) (lf 13221601413)) (node (lf 7449468967) (lf 9150611964845915668504) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 136347495596090) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007221) (lf 1130507970141470742) (lf 2007221) (lf 2007221))) (node (node (lf 5435957257) (lf 1080963973643681799) (lf 8781623039076013375510) (lf 5435957257)) (node (lf 1116998272919437464) (lf 1053936877918912556) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1126020317460381850) (lf 8634112159970596012096) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 138003608223782) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507029) (lf 131948912214027) (lf 936859778536783942) (lf 119307280507029)) (node (lf 15369576645) (lf 8486403092794760036404) (lf 15369576645) (lf 15369576645)) (node (lf 195719848542276) (lf 1080992560946430036) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522869) (lf 1130534362313244752) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 8855247886883911794712) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 8633977046484216512566) (lf 7449747535) (lf 7449747535)) (node (lf 1941733) (lf 138000118136840) (lf 1941733) (lf 1941733)) (node (lf 3539301) (lf 1071961172301299720) (lf 3539301) (lf 3539301)))) (node (node (node (lf 221195) (lf 94567060373548) (lf 7674701299961603538964) (lf 221195)) (node (lf 11216124835161333678096) (lf 8855247897879028072492) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777753) (lf 1117015860944044090) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1130496975293464602) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 128649974464523) (lf 999917870841004068) (lf 10403094675)) (node (lf 4362592315) (lf 8486511174787770613804) (lf 4362592315) (lf 4362592315)) (node (lf 123710025195735) (lf 8412679177889687191624) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 16442245168) (lf 3260687) (lf 3260687))) (node (node (lf 14698111123) (lf 1026943869403299936) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 8855401024664405458996) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012120989734) (lf 8855491115348650704982) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473729) (lf 972854491231649800) (lf 3473729) (lf 3473729))) (node (node (lf 10773348927598900822020) (lf 963853888912834584) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 62127843434569) (lf 9150548930943806783542) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 138003608223752) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3457393) (lf 1071975465952673800) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 7969687071156861091852) (lf 548883)) (node (lf 1053937981860438154) (lf 8265042148516679974936) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5704933443) (lf 9150639002936354357302) (lf 5704933443) (lf 5704933443)) (node (lf 16175194321) (lf 1130514566540247052) (lf 16175194321) (lf 16175194321))) (node (node (lf 385041) (lf 98961684070411) (lf 765694402843934742) (lf 385041)) (node (lf 12148170901) (lf 1026915279751823404) (lf 12148170901) (lf 12148170901)) (node (lf 66526426767385) (lf 963875879145603136) (lf 66526426767385) (lf 66526426767385)) (node (lf 1941693) (lf 138001863180324) (lf 1941693) (lf 1941693))) (node (node (lf 810731505810817156) (lf 1080969471201902599) (lf 104458302767152) (lf 810731505810817156)) (node (lf 175926223028272) (lf 8855256909476329340980) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 8855473093253559795784) (lf 15101321425) (lf 15101321425)) (node (lf 3178789) (lf 134703328313412) (lf 3178789) (lf 3178789))) (node (node (lf 1302679) (lf 1117021359509012586) (lf 1302679) (lf 1302679)) (node (lf 12175328519692063694858) (lf 9150639001836842729524) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2040049) (lf 8634112177562782056544) (lf 2040049) (lf 2040049)) (node (lf 3244369) (lf 936831191234035720) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 774702707851493400) (lf 7010438369321756573716) (lf 1597603)) (node (lf 1062952877763674252) (lf 8855401009271242670104) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5973385237) (lf 1026930672914726970) (lf 5973385237) (lf 5973385237)) (node (lf 2023651) (lf 1130514567077117972) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 100064618299446) (lf 7674728322658879438870) (lf 1302663)) (node (lf 1581239) (lf 7896107278036934131756) (lf 1581239) (lf 1581239)) (node (lf 6376087627) (lf 8634058116775067467840) (lf 6376087627) (lf 6376087627)) (node (lf 3195139) (lf 134702925594662) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 1117002667811340360) (lf 999903577189695550) (lf 7896026205551422750854)) (node (lf 6644392003) (lf 8043645206227906461748) (lf 6644392003) (lf 6644392003)) (node (lf 7181459491) (lf 1026943867054456916) (lf 7181459491) (lf 7181459491)) (node (lf 3391789) (lf 138003608223814) (lf 3391789) (lf 3391789))) (node (node (lf 1843353) (lf 9150359763266782461976) (lf 1843353) (lf 1843353)) (node (lf 15906513093) (lf 8043645207327418089526) (lf 15906513093) (lf 15906513093)) (node (lf 131407411765419) (lf 137998104625160) (lf 131407411765419) (lf 131407411765419)) (node (lf 3277151) (lf 93463186325512) (lf 3277151) (lf 3277151)))) (node (node (node (lf 73735) (lf 1026904286984699928) (lf 936830091722539028) (lf 73735)) (node (lf 16040583343) (lf 8855491081263790243864) (lf 16040583343) (lf 16040583343)) (node (lf 122610110882003) (lf 1035945568885194810) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 137998776188950) (lf 8121147479) (lf 8121147479))) (node (node (lf 1712273) (lf 105557411708939) (lf 93461307244580) (lf 1712273)) (node (lf 1414164371814629402) (lf 8412679162496524402732) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 9150639008433912496192) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 138000118186026) (lf 3211529) (lf 3211529))) (node (node (lf 1253525) (lf 981902375571374166) (lf 999913472794427462) (lf 1253525)) (node (lf 56629748359235) (lf 963869282075836468) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676963) (lf 9150566962934502342742) (lf 15906676963) (lf 15906676963)) (node (lf 3522871) (lf 1130534363252768862) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 7379517368183718068248) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 981884780365381686) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 138001460477960) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457383) (lf 972885277557686280) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1269899) (lf 981879285827190828) (lf 7674728321559367811092) (lf 1269899)) (node (lf 3959857203) (lf 7379517379178834346028) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 1117018059967332410) (lf 48934106603545) (lf 48934106603545)) (node (lf 25233924184) (lf 1103489671180615706) (lf 25233924184) (lf 25233924184))) (node (node (lf 12013723795) (lf 131950724382778) (lf 972881979022753830) (lf 12013723795)) (node (lf 4362592287) (lf 8634103141776224976940) (lf 4362592287) (lf 4362592287)) (node (lf 122610245099679) (lf 9150548940839411433544) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195157) (lf 138002668585008) (lf 3195157) (lf 3195157))) (node (node (lf 1269901) (lf 1117015860944044039) (lf 1269901) (lf 1269901)) (node (lf 48933166964745) (lf 8486484157588052852788) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175128805) (lf 8486511200076538052698) (lf 16175128805) (lf 16175128805)) (node (lf 3178821) (lf 81366410756104) (lf 3178821) (lf 3178821))) (node (node (lf 10847144907794593103878) (lf 1035911484024504344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396644407632502259728) (lf 8634058111277509328950) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411994831) (lf 1130484879725854732) (lf 131407411994831) (lf 131407411994831)) (node (lf 3391859) (lf 666609713215078412) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 999876089398738956) (lf 1138821)) (node (lf 26941055131685) (lf 8855337958876459368472) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 963875879145439290) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 1130534357749841932) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 1008905281637974068) (lf 882787994900414486) (lf 385055)) (node (lf 30239992635415) (lf 1116987273641410604) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509721) (lf 1035933474257272896) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640652350) (lf 138002265882660) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 30238650343447) (lf 1116998269764829248) (lf 936856480001851440) (lf 30238650343447)) (node (lf 12953575613) (lf 98961684119604) (lf 12953575613) (lf 12953575613)) (node (lf 17248821465) (lf 9150666034429723279432) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 1103500669115629636) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 6715389545532692463640) (lf 12819095707) (lf 12819095707)) (node (lf 14698504387) (lf 100061195747382) (lf 14698504387) (lf 14698504387)) (node (lf 1925227) (lf 9150639026026098540640) (lf 1925227) (lf 1925227)) (node (lf 3473749) (lf 84667093172232) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 83566776221703) (lf 7969669061156398088212) (lf 2483101701)) (node (lf 3288719403) (lf 9150566928849641881624) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 1117002666804314170) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1103512760522489876) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 100061195714571) (lf 936831191234428950) (lf 1695903)) (node (lf 16711606425) (lf 8486403088396713525292) (lf 16711606425) (lf 16711606425)) (node (lf 6107521051) (lf 8486511185782886891584) (lf 6107521051) (lf 6107521051)) (node (lf 3260675) (lf 16844898342) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346057) (lf 125353386082388) (lf 936856480001867844) (lf 48929945346057)) (node (lf 1613893) (lf 8633941016587685855284) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 1117015860944044116) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 1103500669518282826) (lf 3178801) (lf 3178801))) (node (node (lf 12953264273) (lf 7379508360984463310872) (lf 12953264273) (lf 12953264273)) (node (lf 129756332376260) (lf 8633941017687197483062) (lf 129756332376260) (lf 129756332376260)) (node (lf 9224435015574619766954) (lf 137998775795720) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3490145) (lf 4698013704) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 1080947482513244184) (lf 7231889370199221420052) (lf 1237127)) (node (lf 62126769446959) (lf 810742494819418156) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415255) (lf 1026940568519524410) (lf 135804250415255) (lf 135804250415255)) (node (lf 974903) (lf 1103500666028621846) (lf 974903) (lf 974903))) (node (node (lf 3422724115) (lf 117656804573242) (lf 972881979022753828) (lf 3422724115)) (node (lf 12953559213) (lf 9150548925446248644652) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 1008916274136907848) (lf 6510338127) (lf 6510338127)) (node (lf 3178765) (lf 1130514568553513002) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1035945568885194763) (lf 8191291228506517274698) (lf 1269787)) (node (lf 56630687948871) (lf 1035926877187506228) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 9150593984532266614870) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 76968229961736) (lf 3473723) (lf 3473723))) (node (node (lf 55528894275619) (lf 8264961083723387158552) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966989007) (lf 1053942375477051446) (lf 14966989007) (lf 14966989007)) (node (lf 7584211023) (lf 16844898312) (lf 7584211023) (lf 7584211023)) (node (lf 3457387) (lf 118753161953288) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9887652990688889487364) (lf 1053936879865249836) (lf 936830091722801172) (lf 9887652990688889487364)) (node (lf 3691405347) (lf 8264961094718503436332) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882121) (lf 1080992560946430010) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018073) (lf 1130517866014703642) (lf 17249018073) (lf 17249018073))) (node (node (lf 29138736029715) (lf 900825487650652224) (lf 972885277557686310) (lf 29138736029715)) (node (lf 4228341791) (lf 8855473077860397006892) (lf 4228341791) (lf 4228341791)) (node (lf 1008928926708908190) (lf 8634058121173113978952) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 138003608223792) (lf 3227927) (lf 3227927))) (node (node (lf 1220749) (lf 1035953265466703883) (lf 1220749) (lf 1220749)) (node (lf 48933703852041) (lf 8412724202890844700724) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712081639) (lf 8634103167064992415834) (lf 16712081639) (lf 16712081639)) (node (lf 3211591) (lf 81368558239752) (lf 3211591) (lf 3211591))) (node (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078722576) (lf 8486511180285328752694) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8855513644349823500462) (lf 134699569954828) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375481) (lf 7231790286609372577804) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 8191020978444014092300) (lf 286725)) (node (lf 90068884478223274941366282) (lf 8486367048604578218008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079633) (lf 8634103147273783115830) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 1103486371706159116) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11611021453) (lf 1116987273641295883) (lf 7969930269934786052116) (lf 11611021453)) (node (lf 12282388627) (lf 9150404810258172526636) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 8043681241621995257920) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056429) (lf 16844636196) (lf 2056429) (lf 2056429))) (node (node (lf 46732801155093) (lf 981890277923356679) (lf 130849266253862) (lf 46732801155093)) (node (lf 105565935550638) (lf 7084369478396991160372) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338129) (lf 8855446071655795523656) (lf 6510338129) (lf 6510338129)) (node (lf 3490073) (lf 138001460543550) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 1053968765702455398) (lf 2080595991) (lf 2080595991)) (node (lf 14564270277) (lf 8634103146174271488052) (lf 14564270277) (lf 14564270277)) (node (lf 1892553) (lf 9150621008329054142554) (lf 1892553) (lf 1892553)) (node (lf 3457353) (lf 1071938082556772360) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 109960223064075) (lf 7969849200743446724620) (lf 1204359)) (node (lf 1351106279510458380) (lf 1035911484024717336) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569923) (lf 1053947873035026490) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1130496974890811412) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 1053941277911760948) (lf 765694404723032086) (lf 1187975)) (node (lf 11437512780695877238806) (lf 8265006130714777223212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454570696) (lf 8486466149786613104704) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018049) (lf 138003608223780) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517546404981246148614) (lf 963880277192015883) (lf 972891874627551280) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 1035926877187293236) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1080981565829988436) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 134703730999366) (lf 3326247) (lf 3326247))) (node (node (lf 1302681) (lf 7895981166252251250712) (lf 1302681) (lf 1302681)) (node (lf 8634058124478159274122) (lf 1035927976698921014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630361895557480490) (lf 9150639028225121796196) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3490135) (lf 118753161674760) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 900803493189844999) (lf 999880487445233684) (lf 2483200005)) (node (lf 4228243499) (lf 8486529178191163850776) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 126450682986554) (lf 52232641470487) (lf 52232641470487)) (node (lf 9224480056518695862450) (lf 1130496975025029142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 8191291199919214952470) (lf 3288473613)) (node (lf 1581209) (lf 1008900880974118956) (lf 1581209) (lf 1581209)) (node (lf 1126021967331868874) (lf 8634103152771341254720) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 134704670638118) (lf 3350935) (lf 3350935))) (node (node (lf 1261056275853246472) (lf 128649974677515) (lf 8191291225207982391364) (lf 1261056275853246472)) (node (lf 11953868501719538221060) (lf 8043681235024925491252) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772442787) (lf 1053968763756265556) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 1130522267685158992) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 8412526029114077249560) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 8265042165009354391606) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 16441982984) (lf 16175177957) (lf 16175177957)) (node (lf 3424613) (lf 104458302767112) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205138888510980100) (lf 94561892663307) (lf 972858889278455828) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 8043591158634331406380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108004270019068054) (lf 1026943867054456890) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781975) (lf 137999044345882) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 126452897726522) (lf 114354578571300) (lf 3422773267)) (node (lf 1564735) (lf 8855419034664868462636) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 1117002666804412488) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 134702925594672) (lf 3162383) (lf 3162383))) (node (node (lf 10404369013426501148682) (lf 1035947767908483083) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 98531217821735768159698950) (lf 8412679166894570913844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 8634112172065223917654) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375425) (lf 76970511663112) (lf 3375425) (lf 3375425))) (node (node (lf 10773132750418740527108) (lf 864774695634288664) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1071978771065200842) (lf 8486466144289054965814) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7449960527) (lf 134704670638088) (lf 7449960527) (lf 7449960527)) (node (lf 3375473) (lf 999913472794427400) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 7969669056758351577100) (lf 286731)) (node (lf 129204227498147) (lf 900803493995544600) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 8855473083357955145782) (lf 1728595) (lf 1728595)) (node (lf 202317723467824) (lf 134699570216972) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 139275) (lf 900818890580885556) (lf 693636810684973078) (lf 139275)) (node (lf 169328347856916) (lf 963864884029112364) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769417) (lf 8633977051981774651456) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105533) (lf 16844718116) (lf 2105533) (lf 2105533))) (node (node (lf 10268876933) (lf 1053947873035026439) (lf 7969849217236121141290) (lf 10268876933)) (node (lf 105015575691422) (lf 8264961099116549947444) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490649) (lf 8855464086054305038408) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244315) (lf 1130525565012131902) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1117019160485757030) (lf 6375596055) (lf 6375596055)) (node (lf 58829979607107) (lf 8855473082258443518004) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040037) (lf 8634103170363527299168) (lf 2040037) (lf 2040037)) (node (lf 3293515) (lf 855766396733407240) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 125353386082315) (lf 972854491232124940) (lf 1597579)) (node (lf 103365704237196) (lf 8265105198911463276568) (lf 103365704237196) (lf 103365704237196)) (node (lf 5704933445) (lf 963880277192015930) (lf 5704933445) (lf 5704933445)) (node (lf 2007267) (lf 1103489670777962516) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 1080962874132037643) (lf 855766397270605846) (lf 1302667)) (node (lf 1107989974220161174) (lf 8855301941074556616748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9150593986187843141784) (lf 8265123235300205346880) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1157561459784024256) (lf 138000118136870) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7895918115861830975622) (lf 1035937874518523976) (lf 7969876249829001691198) (lf 7895918115861830975622)) (node (lf 5033746499) (lf 7379562419573154644020) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1053962166686400596) (lf 6913024067) (lf 6913024067)) (node (lf 3260715) (lf 134704670638150) (lf 3260715) (lf 3260715))) (node (node (lf 15101075615) (lf 8486276976612030644248) (lf 15101075615) (lf 15101075615)) (node (lf 15906463941) (lf 7379562420672666271798) (lf 15906463941) (lf 15906463941)) (node (lf 130307900137643) (lf 9150666050922397696102) (lf 130307900137643) (lf 130307900137643)) (node (lf 3227993) (lf 118753161691144) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221666949) (lf 963853892201398296) (lf 882786895388786708) (lf 13221666949)) (node (lf 7449600047) (lf 8634112137980363456536) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 981902372551442490) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1103489670912180246) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1080963975187660854) (lf 882790194058133530) (lf 5436219409)) (node (lf 34638576115755) (lf 1080958476085788716) (lf 34638576115755) (lf 34638576115755)) (node (lf 794715) (lf 8855473088855513284672) (lf 794715) (lf 794715)) (node (lf 3547567) (lf 134706147213350) (lf 3547567) (lf 3547567))) (node (node (lf 1253527) (lf 136347495596039) (lf 972888576092618822) (lf 1253527)) (node (lf 13490495621) (lf 8633977045384704884788) (lf 13490495621) (lf 13490495621)) (node (lf 195719848542244) (lf 1117021358502264916) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359031) (lf 1103512765085892696) (lf 3359031) (lf 3359031))) (node (node (lf 6644097059) (lf 9150395792063801491480) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 8855337975369133785142) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 16442064904) (lf 15906676909) (lf 15906676909)) (node (lf 3359079) (lf 107756837699592) (lf 3359079) (lf 3359079)))) (node (node (node (lf 352267) (lf 94563637493771) (lf 7969849205141493235732) (lf 352267)) (node (lf 11216124835161333661712) (lf 9150395803058917769260) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287348821) (lf 1035953265466703930) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161176) (lf 134700509560858) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 128652189450298) (lf 104457765781542) (lf 12013707411)) (node (lf 35738356211743) (lf 8634085127377715462188) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195727) (lf 8486466154184659615816) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 16844898352) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820755) (lf 1035951068658057312) (lf 120407194820755) (lf 120407194820755)) (node (lf 40136939708425) (lf 9150548929844295155764) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911075) (lf 9150639020528540401750) (lf 16040911075) (lf 16040911075)) (node (lf 3506497) (lf 999876089398525960) (lf 3506497) (lf 3506497))) (node (node (lf 56628540137507) (lf 981868287690752024) (lf 56628540137507) (lf 56628540137507)) (node (lf 62128917192777) (lf 8265123229802647207990) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090855) (lf 134706147213320) (lf 132507192090855) (lf 132507192090855)) (node (lf 3482023) (lf 5534689831825006821388) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 8781343810401557757964) (lf 548899)) (node (lf 1053936882281627786) (lf 8412616101106624823320) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5704933395) (lf 9150666024534118629430) (lf 5704933395) (lf 5704933395)) (node (lf 16175177937) (lf 1103496267310956556) (lf 16175177937) (lf 16175177937))) (node (node (lf 647185) (lf 963869285364187188) (lf 82468069998614) (lf 647185)) (node (lf 1098981675319574676) (lf 1035922479140782124) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103972048137830297584173128) (lf 981890277923520576) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058959936815292) (lf 16442245156) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1237015) (lf 1080969472745799744) (lf 972881979022753840) (lf 1237015)) (node (lf 21475369022) (lf 9150404814656219037748) (lf 21475369022) (lf 21475369022)) (node (lf 17248821471) (lf 9150620998433449492552) (lf 17248821471) (lf 17248821471)) (node (lf 3195173) (lf 138001863196740) (lf 3195173) (lf 3195173))) (node (node (lf 1564831) (lf 1117024658043895920) (lf 1564831) (lf 1564831)) (node (lf 99740291233317385788735498) (lf 9150666023434607001652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974473) (lf 8855473106447699329120) (lf 1974473) (lf 1974473)) (node (lf 3342673) (lf 972859988789870600) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 774702701744422923) (lf 7231799298206673846292) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 9150548914451132366872) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 1035937872303685690) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1103496267847827476) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 900819990092513334) (lf 7969876227838769135638) (lf 1433735)) (node (lf 12953510041) (lf 8043681230626878980140) (lf 12953510041) (lf 12953510041)) (node (lf 6376087579) (lf 8855419045659984740416) (lf 6376087579) (lf 6376087579)) (node (lf 3219847) (lf 138001460477990) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 117656804573268) (lf 7969903271426765963326) (lf 1253401)) (node (lf 13624713411) (lf 8265006135112823734324) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1035951066443415636) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 138004682096710) (lf 3440941) (lf 3440941))) (node (node (lf 1581201) (lf 6715425574329711493144) (lf 1581201) (lf 1581201)) (node (lf 14027366541) (lf 8265006136212335362102) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023324234498250) (lf 134700106678280) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3318163) (lf 972870983906312200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 1026904284635267083) (lf 972858889278373908) (lf 188423)) (node (lf 130854635823274) (lf 9150638986443679940632) (lf 130854635823274) (lf 130854635823274)) (node (lf 119311441748119) (lf 1053959967663112250) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1130514567211335702) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 109960223064122) (lf 4697931812) (lf 1204243)) (node (lf 1414164371814563866) (lf 8486466138791496826924) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 9150666030031676768320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 1130507971483648042) (lf 3227913) (lf 3227913))) (node (node (lf 14563877013) (lf 1008923973335646294) (lf 1071971067906097222) (lf 14563877013)) (node (lf 56630151028807) (lf 981883680853753908) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789637) (lf 8486511197877514797142) (lf 15369789637) (lf 15369789637)) (node (lf 3359035) (lf 666609712007053320) (lf 3359035) (lf 3359035))) (node (node (lf 124256760709283) (lf 819738700702728216) (lf 124256760709283) (lf 124256760709283)) (node (lf 7449731143) (lf 1008906378532257846) (lf 7449731143) (lf 7449731143)) (node (lf 7584211051) (lf 134703328296968) (lf 7584211051) (lf 7584211051)) (node (lf 3359083) (lf 999906875724562440) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1400971) (lf 1026915282100977708) (lf 7969876226739257507860) (lf 1400971)) (node (lf 3557187619) (lf 819749695819005996) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348809) (lf 1053968763756265530) (lf 53332287348809) (lf 53332287348809)) (node (lf 2040055) (lf 1130511268944838682) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 136348502523962) (lf 1071961172301299750) (lf 14161207443)) (node (lf 34638576148511) (lf 8855464070661142249516) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708973774) (lf 8265123239698251857992) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277077) (lf 134704670638128) (lf 3277077) (lf 3277077))) (node (node (lf 1548443) (lf 1117015861950873696) (lf 1548443) (lf 1548443)) (node (lf 48933703852101) (lf 8634058110177997701172) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711999717) (lf 8634085152666482901082) (lf 16711999717) (lf 16711999717)) (node (lf 3195205) (lf 81367081844744) (lf 3195205) (lf 3195205))) (node (node (lf 10847144912192639614982) (lf 1053925882802421784) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396716465226540187664) (lf 8855419040162426601526) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 131407411994799) (lf 1103464381473275916) (lf 131407411994799) (lf 131407411994799)) (node (lf 3424627) (lf 6272559594774731063308) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 83571943604235) (lf 7674611223571009454092) (lf 1204357)) (node (lf 26941055131661) (lf 9150485864056349065240) (lf 26941055131661) (lf 26941055131661)) (node (lf 102157552558725185994768402) (lf 981890277923356730) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974931) (lf 1130485979774369812) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 1008905279020367883) (lf 82468070014998) (lf 647199)) (node (lf 34638307581975) (lf 7379562415175108132908) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 1053947873035190336) (lf 136903762043081) (lf 136903762043081)) (node (lf 210014640521278) (lf 134704133701668) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 47830836387863) (lf 1116998268757737483) (lf 972885277557686320) (lf 47830836387863)) (node (lf 1581247) (lf 963869282075623476) (lf 1581247) (lf 1581247)) (node (lf 17248821457) (lf 1008923970718318676) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 1130522266879852612) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 774702702684110872) (lf 14966579355) (lf 14966579355)) (node (lf 15772246211) (lf 963870381587251254) (lf 15772246211) (lf 15772246211)) (node (lf 61030076604459) (lf 9150666047623862812768) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490133) (lf 972862187813158920) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 83571943882776) (lf 8191029990041315360788) (lf 4630585349)) (node (lf 3288719399) (lf 8412724187497681911832) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 117653516222522) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 1130534358286712852) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 963870384875814966) (lf 972859988790263830) (lf 1695919)) (node (lf 1581237) (lf 8633977040986658373676) (lf 1581237) (lf 1581237)) (node (lf 52232909905947) (lf 8634085138372831739968) (lf 52232909905947) (lf 52232909905947)) (node (lf 3285391) (lf 134703730999334) (lf 3285391) (lf 3285391))) (node (node (lf 48929945329673) (lf 125351037141003) (lf 972885277557702724) (lf 48929945329673)) (node (lf 55530236715075) (lf 8855301945472603127860) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772475619) (lf 1035953265466703956) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 1130522267282505802) (lf 3211569) (lf 3211569))) (node (node (lf 15101075609) (lf 810731501447970840) (lf 15101075609) (lf 15101075609)) (node (lf 129756332376204) (lf 8855301946572114755638) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177963) (lf 134700509380616) (lf 16175177963) (lf 16175177963)) (node (lf 3514795) (lf 114354578391048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209157) (lf 1080947480969019403) (lf 7969759133148945661972) (lf 40133852209157)) (node (lf 35737416605713) (lf 7084360466799689891884) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804653068439) (lf 1035947767908483130) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 1130525562327777302) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 119855827861562) (lf 1071961172301299748) (lf 5570207763)) (node (lf 1581245) (lf 8265123224305089069100) (lf 1581245) (lf 1581245)) (node (lf 6376087639) (lf 1026930672914825288) (lf 6376087639) (lf 6376087639)) (node (lf 3195149) (lf 1130517867088445482) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1080981567373705302) (lf 8191327257303536304202) (lf 50031738740763)) (node (lf 98530627489893313900199942) (lf 1053941275965423668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365607) (lf 8486529212276024311894) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522875) (lf 76968364179464) (lf 3522875) (lf 3522875))) (node (node (lf 29140078338053) (lf 8412535036313332006936) (lf 29140078338053) (lf 29140078338053)) (node (lf 16040730831) (lf 1080963973643927606) (lf 16040730831) (lf 16040730831)) (node (lf 7584210991) (lf 134703730999304) (lf 7584210991) (lf 7584210991)) (node (lf 3539307) (lf 122052099489800) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1206973497100812292) (lf 1053936877918584843) (lf 972858889278636052) (lf 1206973497100812292)) (node (lf 3959840787) (lf 8412535047308448284716) (lf 3959840787) (lf 3959840787)) (node (lf 48934106505241) (lf 1117021358502264890) (lf 48934106505241) (lf 48934106505241)) (node (lf 2040025) (lf 1130522264061280282) (lf 2040025) (lf 2040025))) (node (node (lf 46730922074131) (lf 105558753935367) (lf 111055641034790) (lf 46730922074131)) (node (lf 4228309039) (lf 9150620983040286703660) (lf 4228309039) (lf 4228309039)) (node (lf 1008928926440472734) (lf 8855419050058031251528) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277079) (lf 134706147213360) (lf 3277079) (lf 3277079))) (node (node (lf 1548437) (lf 1080989263955099748) (lf 1548437) (lf 1548437)) (node (lf 12101460473106039095364) (lf 8634085131775761973300) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175128777) (lf 8855464095949909688410) (lf 16175128777) (lf 16175128777)) (node (lf 3227975) (lf 909808493555515400) (lf 3227975) (lf 3227975))) (node (node (lf 32438747504683) (lf 864774696976515096) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948559) (lf 8634085132875273601078) (lf 16174948559) (lf 16174948559)) (node (lf 1080995317913600174) (lf 137998104838156) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3408249) (lf 666609715362562060) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p36609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93402c80a30dd61aec390923524af016434081f323da070c76a8251043148d614c91eea43305d491a51ffa3de026c0cb92571dea3acc90c91f51daa072c1268059053207cc39186bf0dfe1c8435d86eb1c0a01ac92d91ff014603146e8525b87ae3bba92ccef11dde167c19784c1072d47fe34191ff23d639c40c591851df9495e759921923ea3b540e5824d00b20a640f987230d7e1bfc39086bb0dd6381403580c9079a028c0c291ff23d639c40c592571df947ae03a91eaa4af016403583cd049a1c8435d86eb0192028c0c287250d861e0438f86b70f1649541f08ef11dde167c1978392a4ab0f3402c868309fa1404288843d1df23bbc1b8856306c947fe0c282991d660164725923505720ad40c7917506163bf406b80ed23fe02ac715843d0382049c288813b1df1494e06b80e1240239b2928c063000a048a91fc0cf079a48fa135c26b0145493e03e8267249b1b7c925c80d0e7d490692080a2a4931fec37e52478d02334c2f08ccea48b1bf4921c7fb0dd54906376919da33a048a91fc0a30c0e09ae377826b0e871b0c3a1523d830e062c72f523b80120d8291cc06d00de39b291bc0cf01963792918d2312466087491ace71030e392a919ce6d030e391a918ce43030e399a37cc80b0df1478e03180a323c61b4a917c7e30e213a5674a8dc506de3a62916d19f04cd026e04d922b8d121a1c118922984a2483a913c23f00b2028c8f486eb06221aec1838721053207ca912d1ed0622488e14c8306a2e745cc38e51e18d0647848f48f4d0fda47ca910c1870245487e133919f03e54876405871ca437203438652198d121a1c11c51ff832e1a0c28091ff09ed485e405877aa42b0f2402d818b01461b9c37586b30d761e4c3bf83f509ae0d7a909c70d242320343745205a40a1bba907c19724130c7c1855201833a45d2075c0eb0259026e8fa8ee501363c0410e8eaaa3ef1bfc3f18722a3b7048c03186f922e7202c36946f5901a1bd204dc31f060e0aac34191f7032e0c7c183809b23ea3b941738e6323b60aec15c865b15d226a434e917322dd47de8fa91f71dc947e640987f2a3eb1a0403b91f4a3ef47e4188819701361a0c03791f71eaa480411d8ed11e020164907520186220c3c14c8ed100b2072c12281f30e3a1acc39e8f012412099a8fbc06f23f20c448fb819701361fb4900830f05323b4402c81cb048a07cc39086bb0dd6028c904cf01019637c2900c7ed016208ec8f58ed11e023a0c02c91e9098247840638e1d1e8547e68fc91f69c3b3d341d68e1ca3ef065c04d86831cc647dc7aa9201061602fc12885011dca10f48edd20901ae03848ed5201a3ee3d54731805701361a0c1889201047609447808ee500de483e8f0920da30a3d32900c197241d466603c9198a3ef398c02b819701361a0c3f684df240201c42608e8300ea05c48fb80d71dca4824188920d241f0ad4187520d813608ec78091e9018e482e0ba8e1ca413015c183830b053208ec0948ed1240f1c040e5920583e6480e3618724a403136426f84d5032e1a0c340863d0c663d0c03c846b15a612dc741817100660e9c8ffc0bf03760c2a8fec8150fb3203c3ec51fb8e4a028c36186eea3f30aac18351eb8d0647aa8fbc68123eb094410a51f3a30a3d5204dc09b1d06061c73191f1855647be18f830681370264049817302ea38fc70e804100fa1b7c35b873f030a0274049809b06160c441338f00a3db072c0f9409b830a027404d8683016202fc12891ed1da23b947aa81cb0a0213f421e81bb060e0a640f987230d7e1bfc8f78e8302e2035c07980ed1cc638fc093813b0a223d428f7c1870556398a8f6c683031e062c7318e8323d703cc0b851e984ce479e05191e58e7a478e40586e6a3c3033c133873d0d661b9c05183c91e6d477e0cb830e8fdb0f5479b46cb8d961fb28eec6510da21a728edce8322eb1a0c3aac07502e10c263289174860f0c2405d83068d9f1b3c3aa51b9a3721d5a564cac915d51b363668806a3b3470c368c6d11021475e329866ea3ab194434f51b3a3661d5a8e9c27523a319cc8e7c28f239b1ffc3a3c80f0e8d1b2640086c90ed60c52368c6d10ffa19ca8e5c2e30d2d472632f8359089d471e3288672a38b1b443b351c38cba1a7a8e0c6d10ece0c5a8dfc317054a46f63b3874f90261d3a3a4c749062e1b243b551bb902246e64098744a36f09cc14751b582420a92564c4d315911fde3fb86288e0f1b3438351b390261ff28d8c6c90ea60a923d1c8130f4546be4018748a35b07541298212a35718ec317917ca353099418d4775868e00643ba880b0d61469e2e183a10779469634d86092347204440987e6a343197417882a2a33f1c74405873ca33b1f8c37f519b816602e401b519987c20e9a8cbc67f232b056c258519387ca030281fd08b207e110c84044f9833213e28c8c1570961463e28a918d87ba10328c5c3f523131dec234c80b0f25118e234863708c5461e28f869689f737842608dec89ef13ec05e84f6a30b066428a918387ba13f28c0c2e50d2d45fe31e863122fb0b7c34b517b8ce2153c8bcc7ff0f8b203c3e251778ca215cc2e991758ce21a748b9c7fd22e3204c408516f8caa12043394d5ba2de34ec2398d5aa2df11e42428d26a2db195c339516b8ce61884146516984c2183a8b3c27b05d20b4a8b2c2610449) (ReplayFast.packedGroup 6 0x1c82918ce471c4e3734914c13902453a2e111821f1d1548963fd86d6a403016494e47e18b3e3b0235dc0570146491409446b38d0648a2047c09b0d061a04047824323e248943598ec11c8a4a4c03c80571d7a0f5c3f08eaf00de0c7c1838299032e483c05f83a700664804735818701c2028c37586bb0dfa04a4914c43d089614047664e95819e028a706c28d23720b526fdc8130ead1f8603c86830d02094410c8035074e02f490446b380b248948f8809b011e090c34386850c7618cc2b987e10d663a7474c8dc524520f5c2b18dfb0c363a8430383731a2a1b0c2c8859903ea07e46d08daf039e0a848bd4dfb9b8a3a6402c83ad075237ec74a926e8d67026c04792252546016412181c50d66378494c926b1e52032c0fa86c306e60dd479d8f3f032e0c7c35bc0d50a360702359c09b011e47c491287e10d6e4a3c047922900f20714319863b0ae64a8c02c809b04861a1c341868103ea1c7435986d31c1a377401e8063027204f47198f31032e483c18f80ab017e07041d3817d0a3648ae19b83c2a453032c0639237075a36d2706c09b07ae1c74359873d0dba023c7069229075a0ea46da8dd900d6088c0228080a453026c04782430d0e1a1430d8de50c0e09a492d821b23ea3732706c71d0d661b7403c86830d0200f4361837306de383478d920f066e02fc1d34e0d875a0ea47068e5180d6088c04047e180b2090c72b8e431b7a39540e280cb07ae158c0fa86c306e60dbc72d83a91ca11ade91291f10136023c121831f0fc21adc7228e551c86158c10e927e8d6f023c8f89225063e1f840fe806f0c660c1c14c809b0d121a1c340863b00ae48a42b986b704623a1c10e928915f51ade04d808f244a0c7c183829923e21f8402b81fd00de090c0e591ed0e3e1adc3958207043a087c6fd8e991b8a05d41eb80cb24624a02914c06f04863b040e591ed0e3e1adc3959291040d1f8694d922900ae0c1c14c809b04861a0c340863b0c6601e42b9922b017e09441d38eaf1db600cc1eb8563240233344c481f924661c8435d86eb0fc2028c13285eca4571a0434180790c7a18cc18580bd034a0e9c2358035043248ac757529b8d061a0472b8e4700f2094410c830b006a02f41d3522b9db63b8c2b1844b1acd48a69148edca44b0c7c912929b2456072c04d859f00b20f4c038808f04861a041838299057647b438f87210d6e1aec39587e1040e087412f826319aa334c2f686510b1a157c8bd8cc6a44b026c915859f25424a6c1e98071011e090c9408187244a087410f8e6702ea37ea923c681199a176c92352258396016410387290e561acc35b873d0e3e489413352a3858e0ae4183528180b2090c05186e70dd61acc35d873d0e421afc94091eca4a74734338522b8136023c8f8807107a64a6c950922b254e4a8c8fa925300b2090c0cb920f063e02fc1838299255205d470082231d154aa60388683246639b405186e90dd61adc35d870d0dfa059409484c1087a140477152a7a3ea032c6e652a588020702951d1f5254a4a8c91952a5a44e071474552a3a3ea06748ba80ed1c4e0164121831f02ea0c1c7008299008201f436e86df0d661adc38e873f03f2176c13452a1a536026c8f8808f254248a472352a180e2090c2cf81cb1b7a390c065821d24fe081c2ed872b249609a294fc21d1bf54a7601d8062a537026c04791f124523abc2cf8e450d121a1c340831f060e0ae415d82b11b9208c4743821d16022a644d88a6b0ca204e413a91cfa39e19c294ccec10ac63ca294bd24d01014a5640686dea3cf479c1345289811e4a4c04d85db25114a4e06780c71d8a0eb46ff52898136023c121929304d21cf43599288a52708747435291843a3a72708cf2d075a3842947c5e101354a3614c91eca51739ac2b18e78a5131ca410381c71d0d4a1e8b887c2a50b153c8fcc62923f21f0a941c5631db54a0614c83070622176c136527f80de01640e586bf24fb081c38f927b901a1caa921d2430e4149e602c86bea4ef461479a5275814601fc939c6e710161b72938c6810bae31da937c0390d86019c0fa86d3002e1acc3bd836095fb175c57e526d8196031c6da526b87a60f5c794523b8f061b1e05186c70de11b0e38e87250d661b0c3698781247549a637580a2a4cf0aac1875265a46e090c34192391cda3b6c76f8dcd07ae181c6c28c7902be498e05186e70dd61acc35d86d30efe48ee91d8066a4c31fec3bf525d8e4a1edc3c0525b8d0236ac63c820104d1496602c805b1d79495603782430d061a0492a83cd0c0e36ac6c28c79040209a439e86b30dce1c7405186bf02be39aa92ac6831d8a3cb435f83d70e4a1b0c3c0836106ca0cbc21e8f3b246b0f84280521983ea47fe0e182188d7f072c0fa408f813647fc90c86bf1d6606849318ed5039647ac738808f049a01643418dd1019a3bd48c28efd246a1adc38f9264a46b496c3c583ad24b11afe90c809323fe026c759824d00b2392c0cb92631daa072c6e88175246a39c40f980e10e461afc37f8123027205f47155219832e47fc0398eb3013649849318ed5241202fc92a921924b949560e5824d00b24954932c1f50ac63bba92ad1eb1ce2496c12680590d061c8439286bb0d861bac3c080a303163bf48c292551de9498e1289208a4c31a04036806f1ce23b548ba825124bf00c410c525da4b6)) (q (ReplayFast.packedGroup 6 0x6b6070806d09aa045c0c286330c7a138c26c84df0d762e8c5cf81ad08ca12644e88061173509ae08b8193017a02ec05786830c7e18cc340863d1cd6483c0cc82af1d6e3b3413592e909823b041d38ebd08d600d422582191d5e0b44975c2f1173d4ba617892d884d7066476692a10176483c75b81931cd601b40c280bd015e015434092e91da217fc30292eb1d5e085410d8eb30196090413552ed8d062ed417c8c1ea5d7066476680bb022e483c75b81931cd61a0c319863d05a206a460f84df08d63072974c1991d9a02ec90786991d6d4b7e02a92dea5cf0b4418152e5a44a1d02781c039007e3c0c70448eb817602bc34081c3039623aa781c3b71e054b8e02a8068a5c310f428184f6a5bf00f403152dd807201f296dc55d0c0537fe123823d1dd105e601c803b1bfe05e47125251849e3b928edc05524a21edc39281f30026001c8ed525180aa1b6438092508fdb0f643f65243a48607e296cc68325af0bb45d052d587aa3952969cee9053e392a908c0190146484435a47318f6e1cc2966d2cd1d054b4602e81a308b604ba966c2d11dc91de63fd87788f071d943c15273a4e6028a962c6e90145484e16880a32426058a234c3f508d21b9a961ced505a23ba295fc881063548fe91286e0a41301bc10251c185da0c52489c8150eb3203c3ac48cb8fc61cba372c7970eca1b92371c7b70dc52206400876a8d8f1b1c3cb46cd8d9a1e7a3abd1c10ead2006401880090371bbc05147a79ce647ac726479b8f4e1efc40d4729901e1e6a272c275051d07fe0ff929f09ca220446591eb1c9a015c77486830d02064c0b88175006200cc0768e091c5a01ac063804100fa1b7c36e880d10161ba439f87291226086405f823b04a60e9c1348f131e12181c1e98f0d014646140c78f0e922738240358ee91dae08f410381cb1d6d23ae10c8ed6919747ac3448687258a23ac0ba823891930c4434088ca89cb4a7c3408e731192139418888cba57e4822272c1ff253e39cc46488eb0d121a1c118929f1ce623242728e7103fe094c7358e8300b2244c12086830d020be417e869911963a0491f927da30a39f25fac68117e923262728e71253e39cc12081ff053239ac02c82b51192094c7418e7104821a0c340891305da0bf434c8e81230a39f4488923e92273a0c73886830d0a1a1c34086991d02461473e861b0c0e31f2464c0591cda48e40e5927d23d9139694f8e731cd6244c27282b511912fd695f8c2691d71a049618a9889cb07fc440891306220ad416384e491031a24343868100ee01cc11a888091931a0c3408195033206bc7208e81053e2fd426c8bfe89cb0164738929f1ce609040ff86830d0223ac96688c911962fd48ff871d10161cf413380c3019e030473e84e5230a4b3e74186991d014b36475929f05f239ca475d29f1ce607fc34486870d022a644758ba9053e39040968031043208c2489c1ff0d121a1c340891315324b2e046823892274a7c7358e711ce607fc48980cb1b81244e95f829904820bb448951ff80b21a048ff491380b21a0448982670e821fec39091ffa3da07cc8ff8e6ca5870be454152bf85f21a041768bbca5732fd42688bdca38b0c548e28756a4130bc45d441ff83fe482410d92c925723b52904c21b259205d474548efa39a0a320ffce7103fe4a7c73986810d0623bc05d80bf1cce087473682531d061a6474084fd241231f413081bb184d48263428687080e186a477c68103fe23bc10d82151cda087473342cf8c0a17ea110c65b09b61a7a0ffd29f257e3ba411092bf1ce6086c9648ed703fe0b3c3ab88130e8a087490491df84ea0a32110d2bf23be0a64965821b25923b5c749822125854b2603a868125914b2e95d819d061d477e14c92bf1ce64aec8ef52bf85f24afa964c217042a00c405d9174a57f0b3c3ab88130ffa0bb434092bf056a0aec95e8cd4a57f1a045de82c9182a4af63288670859f4afc16782d904f609d41768681257a1a0459e82b117790b3e1678e67043a39c2167c2f9059d4ae60fe81751d1638141108e8e859f0b3c17382ed0d024ae415882bf17794ae68f58681258a2c4c5de82c9058e30544f086512592087411092b8a5931a04146874d0ee6202433992c7891a2f72962c63f0c660aba95fc2d505ae09ec13a81ff24134afc6ea92091b814b0e0ba8e08a57f1a0c95f8e7300ea47ac726819302e205d40768e091c5a031409c92c2a3d7066c8f552c3a582015403186d310161c748f68eb6a58300e401d8e0902f238b295fd2bb257e065c18552bf8d024af615a82bf16254aee12a808ea57305d47025209833a023c12a9208a56f09ec17c82d4a56b1a0412a83df256718542ff4811902620448ea52b184ea0b54957c75710261ff433844fb89f63702272c3c507c60f7c1f284e523d2033c7a58f3b098239f2272c15f09ca3a02956c68125354aae1ef80c0a55308f411f8eaea54f0f9427e52a3865e0062950c3d51d79499e0d09266a53f023c12a868124124a7605e929b8c0616042ff519d80ba06848ce52938d0217ec3018605078a09aa8cec2ab0259383613a8e0c8e47467402c86ed0e46028c2f481faa51f028c908872aa513202c3944e8b9d164a7c70052838a1a119a913c07704a21a0410a82190436070c91352819c2200e403f526f80b247b494181f8a4b7490c8f652338ff6) (q (ReplayFast.packedGroup 6 0x498c7908f0f262e47c491e53179eaa3b3412483d700da01540e593018ac623aa790d26300da06241688f20a4c7031406693009e433d541248f211e6a0f5c02a80a30dce202c36e8efd24c64c747a583ad262e386a98ec6850d0e1a041f486070c36178463e531b826e04ca98cc025096e3d549868f3507ae01b47718ecd049a158c98e93191e1e062498d531d896e032c77e531b9e42498c79a4f219e6a0dbc1b98f2107523d2a98cc1ad00aa1a0403b825123ea3b3410c830f0616086c12681c305320c440f9871d10161cf41338efca62f087c96e531586e64c4c2ea83f6a6270dcc02a836509ae0fd2789c09b1e254bc602a8f3725e23c92987c05523d9009603681ad00aa1a0c3408025096e4c3403c83e326160e9c79a8ee3064e0cdc790803f06de4c3c7a583ad1c3603148fd823b1dfa3b3410f81cb040a019c988d2250e5947ee03c83e30d061a041d3802b23f617fa987c06d00aa03341e4930f04760954787818925f14c3e1e480cd0d0217fc30186050aba0fdc8c492fea61b12dc25e8f40a5e70f1c02a832f25e54bfe02a92f386e60d82977d1ed0e3a1b0c951c80b0aba1cf490a85fa9d4f0154766824b25ee3a9a702c0cb018a3812069c68100ee086401480d2a3f701e498640d38d121a1c340807701a60852012c15f02c247ec01280b704aa4a8c7874025804a4bca90ac60504d9009634082d125463b8c0148025043147ee0af806d00aa4bbc90a83e9261e08ec12a825323f63b5c1898ee9018a00e410f9273a4e601f290ad2ef00da1a0c343868125fe01e41f183a7064e0cdc1e1807b261e08ec12a91fb242a3c1a987d2ff07c64ab297fd2ef09823c2412a920ea5df1304341868105a24bfc0148025005602dc05c821925dd4a8e03681ad0d121a1c34082d11dc601dc1298215261608647668f410386092c753803d25463d2c1ef80d2a547015406683c701461ba440686b525463cd2902d20501454c3620480c0a5ff130416892ff1db64c2c79440d38182034c11c530b80ee1a041298219006a1a0c1f183a6a613157447552ff85a213040af806d035a01541ea930907d203541ef92b31dba4bfc03c80c50072030403f823b24e54c261ea84c100da06b434186870d023a7403c83e3074e00d4193833707864c24068930b0182094c76f4e9d80aa3cec0668e9ca5670f7c340825325654c2e0369215819a0dcc90a53098d0208ec12082191da93a761b98ec104963a7497bc0a3007a4bda983cf550896398a982ced7260747fc77153019c360eb47a551fb9e1e3c3470484c123f54bfe7718e011dbe13041d68edca5fb398c78980e105a205a2378c6f101454bee9288ed704923c4a97cc0a325ef1b9c40586d300cd4bd609c8124a4a3091c92852f1807e0dbc03352ef874e3b7296cc80b25ab1e4c1fb438f848e0b4400a801702d20e3c104526380aa498a935d26b1e6e0f3c7a152478dce028a8fdc3ad1e1147966ff82411dad478672080a2835b06540d64f03839623aa720d1e504d90c4e1ea8f0684d709ac126824f1d6d09ae768824b1e2506be2b186be835b06640d68193030a01547208e451cbe01b40d792d504d6398c12683130ac63952135c1ad032639040cc8e5f017a1a0405d8e4525aa06bc036818500aa180c2ae826b11d608fc72548eba3f607d2189c1f50e4a1edc37780a304d7032c72541af817602bc34081c30396086472341ad8c7e18cc08b826b062623ac173829f055e3c0c8f081991dfa038414f824b017a02ec05780550d0206b416881af03f207cc2ae81c30c0608648ffc6991dc906be0c286830e4a1edc380812909b6137c97681af17dd4786135831311d60a7c08b863f0c660b9c1578f030496015406591ff23c206647aa806d04961a049238ee305a24bc45d45247830a02f405d80af0d061a0410c8215006a086c1d391e907a63d028f0c05504960a7c06591ff1e0601b40c98185017602bc0d686990d024784966821b042947fe05e80bb0d02180c2ff855d0c0a0cd619a81f89e07092c0c980bd017602bc34092ef23fe1c74405873d0d323a0c2ff86051ce2032c13641ad8d0606b45d048eb83264bd4739826b11d6045c05d819925e60c4c02a92f70352491c78992d301963c0a923c1931ce601b44758117030a0f64969824d00aa032c05186e70dd6202c3fd873d0e4209b40fa86050baa15749234f03847e02f405d86810c0617fc2ae860503ea0cd68cf826c8627064c05d92d903320c4c9078e72862702ec08b92d925e609ac97a92f7062608fc969431391d601b40c280bd0176015434083131e1a03341e580a30dd61fec390833503e90c4e97b82a1053a23ac07080551e0607d439287b70f024be478483d106254be605e80af0d061a041d38f07064e112c1ea83669e0702f405d8681066b15743018f130ac63c1a199c51b232d0c4e036818500aa1bbc36080a301963c0c18980190ed20ccc19a87f5901e1fd431452f791d603840c2805525ee07cc39287b70e0204a42258f06a5ef08fc77452f58176483a979d20f1e1d4b6613581170326015431f863305ce092c14f82af11924b64977806d03323bf406592f1830a02f405d92f103f21c943db86ef0146179c9568f54a5e302f405d86810aba17843018f548dc71b8c39252ef83323a0296cc29f25b2045c319863d09aa0bb426f846b173d) (ReplayFast.packedGroup 6 0xb4474e4025804a1ddc04044698d064612040d255011e11a40408f06a637028c9228124a4ab11a492a8eef252308fc75e5255810249542348f07066b06b402a868104aa0c2c18785ff0c060c4414c86050aba3bbc19a8ebc88d311a404080252522023c932c68324c94c26340823b0bfe1854762823f1de94a46234925525213c9605186e70dd6202c3fd86d30efe3c941af52918102009434192ad04aa49968c28f0c88d30dcc1e48683004a06b492a84fd0a06140421e808100da015479f8f131e3e49940af846901454996319863b0ae649949484f3f86e60f2402a8f3f047609541298ed71d6e072c8c4835f064e0cbc9708f08a3131a043bd878110161edc3c9872507f607d4302855d0bf13cfe1e486810bfe180c302855d23113b261eb8683035a140421e84fd00aa3b24193832f25c24a6479f8364a5c31a0c340929780f20e9a764c3d70d0606b4280843d09fa01541af836706ea158c764529187ae49c48c4c36523120fea234c3d708d14a063c983f4a4ab020401283e524aa023c7835255810200941f283dd24aa023c7865255804a0f941ee86850d0e186c0408f13250209241b983e1078a01b40ae80550c7618cc340857324aa167c78180a302be48fc2ed8c7ca4ab06b402a8ef125324952781c6eb0ff61dfc373880b0f260dcc02a8683065e4bcc1af8563087a3acc27b86071e054a0601283e507ba1a14343861b06e6020478983e1078a02fc059815d0c7618cc34085731c3a085410d8f3102be48fc932c563263a3aca91fd27118f13cc678f806d00aa4c8c778860723cd3c7e121824d1d65387602a8ed51d5e158c9324081804a02043bbc0cd0196095e34191851de9020612b808100f21a0c340802507c20e9c19b8f17064e4c9c01f805506f2019c36a880d0eee13441a340819c3a009412b80810792052e03c86830d020f841d38337064e00cc015918502953c6e1ba836f1e3d052e123806d035a01547628f1b039600fc1b780670da6202c358871d003247b406d80e1053238e472d814b025938763418025035a095c1f084fd0a0210f403c8681074e0cdc1938081048e0624036805501461b9c375880b0ff61e4c3bf8e1d1d7a095c03c86830d0200941f083a7066e06b427e83270a0210f4040824700da062402a80a30dce202c3c986eb0ff61dfc70e86dd0a063d4472a845b25023cc41be83f49c3b015470e835f06ea0dbc78f850d1e35095e0128257241a3ca40128257241a0f1c91ec683264d483634183cf07924c8212bc257265547ee02a93089ea30624036923c9e7f0dd41b98f3f0a1a3cea7a3c60707ed3c9600480669e07140c1fd425784ae0204123806d0312015425e8ec11dc34a6478142578102091c036818900aa028c374880d0e560b4412b8ec11de2072c948820484af0204123806d0312015405186eb0ff61dfc374880d0e561c34373880b0f2607f41738025035a1a0c340838f1c3a3a64770850109fa095c21e835f06ce0dd42ae85f90c2a14447a34ee1835a015434186811d32140427e843d06be0d9c1ba855d0c063d342868f509d330f741f28f4c9c3b0154341837306be4b841fa40818312009403686830d02483403c83e1074e00d419b8e991d724c2c10b821b01023cdc7778f17079a00fc7089297265102061eb83c91e4a3874978803f247e020275cc6831db60f248c28ede9d331a0c0d683e10a0210f403c8681074e0cdc193802b05ce0154770930b04d6028c37386eb10161fec369877f25e23ae474c8ebc9d7301541af836706de158c75c4ee18d0606b41f084fd0a0601e434083a7066e0c9c02a8edb1db23b841b7877b0efe202c3fd87930dd60fd40518edf047647ec928520d804a1a0c906931b079a0f4c990d1851e753b860d680550d06140427e843d06be0dd41b98ee0a6374834012932126364cae25e8f289d3301dc37587fb0e421b9c405873d0da6093c0d680550d023bbc994821b042e00c40e181f31d320a6414f92df1caa04dc0965329849e1a0c1348607264f4614796531b80ee093c036818900aa028c37587fb0e421dfc373880b0da606b434093231d824a640fa81f90386005c0038299053e08641b380631cae02dc21e931aa64701b402a80a30dd61fec3bf81ad0d060cbc9919325017e140427e843d06be0dd41b98ec99d921434762532580ee1ba440686b50dce202c38a86d300da015434082150432086c010803103863a1c01e801900c6079c06d8137051204547125323865e01dc02a80a30dd61fec3bf81ad0d061a042b18367087a140405f8219038623aa980c05526014c86127806d0312015405186eb0ff61dfc76e8eaf1db606b402a8683065e158c1b392f3087a3b7c1ee8500a41b009493186831e864c841e3920ca6430b9c135818900da015405186e710161b4c79b8eab835a1a0c755837506e63d447a683dd0a1a13f2755c05500ce00f47555263a62e4c64931531f853e476a98cd3191e523b6c1e392b31e594c661e783c91dba4acc79d53178482092c759526387ca062403680550d02028c37587fb0efe1c849318edb261b486412992daa43301543408ebd1db601dc1299218a4c71a0c0d683e50a0210f427e80550d023a74197836706be15741ba83730c06094c770cedf0a1a3b8274ecedd25663a7291ec0e11e430a7c35d4025804a12dc9868f352632)))) (q (q (ReplayFast.packedGroup 6 0x1c343bd93231d6d1dee37587fb0e420f7c02a86810d7e15743bbc6150bf10cd66ff80e700d23b1478681cb03121dec10e8ea0802b039c034802500da015419a83df25664c2476b818901461ddc374836f101a3b64386878b075200541c88e9c866b039c03486811d8a3b7c786824b00ee094c10c82150312070c10d877a81cf039c04780e700d24ad477a40e79dde3ba40c4806d00aa039c780824f01461bac3fd877f00d23c0477a83e707ba3b22073cee9031201b402a931701461ba4406870d1dd206240348ef5004a01b495992c302cd01a603483c501420f241e68f37066a039c1e683c9078e3cdc99383c5004a1a0c3408f071e5201e41d3930b1d720cdc1688f1706f24bda074c2d1053e2e82073c3c9079a3cdc34083c50bfe094c76d85f9004a1a0c78382d118c60fb42c38c3081030bb4136406981ce0fa434286870102186c034802501d1393634c8ecc8ef701b402a80a30dd61fec390802523d207cc14c92e881d318ec3198f370ae61dea073c0691ddd020603480811dde039c948833481cf06b412a830f053201b402a83e51d7a3cd411f818b244e028c92d8eda810301a499c80691e0e01a477785d3004a01b402a86830d02090405186e9101a1c3404082d118c205a400980e901ce393462f852d0cb2159c3fa87d09c9b47ec75e408180da01540348eef0482028c37587fb0e42020470ecedb0d024c32040c02500da015434080b3017e0f949998ebd1e0e092c05186e70dd6202c3fd873d0e4202042ae85fb0c0a479c136821b25d2085414c91ed1db5020675e80550d7e4862034c3e9004a1a0c31d86330d0a1a1c34080810c3601a404d85730ef61b5c7598563013b175c6c1406987d21a1434380810c360274012806d00aa18ec319826b0ae601a405181891e261dec77440698c6618ec2b9826b07d21a14343861b06e606b434186e70dd6202c3fd86d30efe1c8492a843d0a020f9c3bd930700ba01a23bdc6070dad01a621e81ad00aa3b44983806700d2001c09b81f3053204ca1f3cee91e021a6477e4081813a0dcc01286830d02174c04082e704aa17fc301857f0afa0c246804081813a06b4341808103124ccc28084fd087a140c79f4081813a0dcc03681ad00aa1a040408dff01461b9c37486eb101620343fd86d30e1a1dfc39083e705a23adc99091ed00ce01a42ae8299001204dc301835f016e10f409081331c990206040877b262e08fc75b477b810202741b9806d00aa1a0405187772616094c96d93308eef01b402a80a30dd61fec39086e9101a1c34373880b0e7a1b4c01286811d5e3b5c99080670aba001400385f902d207cc30282e904d902067748ed52616094c93180811df90f9e012806d00aa4cd2137cefd0896392a0a6c32f0eed02761b983e9004a18ec31986850d0e027430d857304de05340c48f130dae181c1f38ee88daf1a0c3408d890bc236121f3c0551d66495c2b186c2829b0274047809d04de05340fe806d00aa028c319863b0ae60fa434286870c360dcc36b83e71d9a3adc76883e105a23c0c94c923e8daf07f413783e7263a3ada1f3c06d00aa028c374880d0e1a1b9c40586d3004a057499080670ac6001478992cd02d109be1358f1f0135053634386890d0202fc059815d07d20dcc04e826f042a08e410d806d00aa028c373880b0da61e4c0a686d707ce3cc475546d786e60ec41fb860725e109be319863b0ae61a14343861b1c3a3b920a6ceb31d1e3c040e29300813b02fc1b981ad00aa1a041f2814d013a062c9998ecd1dfa0c2c1878311053209bc9778ee284df02fc0598681043208540e1821b243d05361f280bf00da06b402a8e93061e0a640a68ecd1dfa08fc051925b254505360a681fd04de4aa41228eb284df05340d680bf1d260c3c14c830b06220f8c1b9806d00aa028c37587fb0efe1c8413786d7261e3b0236bc06d00aa028c37587fb0efe1ba4406878b0dce202c3c98373004a1a0419792f3072e0d7c2ae843d0bf64a4c302820107f6140c627426f817e0154778832f06be112c9338e4a829b02fc0d68e9306160c441f180b306e601b402a86811d4e086410a80310386086c951814d047e3b04743803d00ce1b4c36b880b0ff61dec3a092f304de0b3e2ae82ce829b02e403681ad00aa3bc4747832f007a019c369880b0ef61ac41af8019087a112c21f80db1c963be4715814d025d4a8e34080bf01660dcc0d6830b06223a9c10a821b00aa028c37587fb0e4247a492bc1ad017e0c3c14c80b324ae3aca753c0550d023b54757823f01464c8495186e69d270f941b9806d1d263a9c78752f78b2e30c2749c3e3017e0dcc036805501023adc7748e93047e4bda040c37300da0154340931701461b9c9988081101615743c985fb0c0a136c1fd533d87be3cb299dc3e507be3d2a3bbc0a30eee1ba2627c68318b6136c627533983123c1a99bc32f07214cd60b4800500cd4cce0c4818b1e1d4cc637587fb0efe1ba4406870d25e64bfc00a8f08a487490c051532f848a47b2996d2651e1d4cae7a586991e990e3e1c78390a65320343c5525580aa0dcc92a532787963cd2991c2d102cd4c8602a80a30dce202c3698067000e23aa98ec6991da149561af8365064e0cbc97092991e851dde406878b0721020602a86e90dd620343fd870d0efe0d7c00ac189004a01b400a832f02d2) (ReplayFast.packedGroup 6 0x20246fc01507ca052c1ef8069078a02fc7388e7b1cfa39e412080808fe301547318ee51da2063414f920709b91bfe3418075035a05c407680d723d600540ff805500e20f4c2cf8eaf1c4e391c09c829f02461bfc3f186ed014603143f6c1751c011dee00a814b0d0601d40d6817101da035c8f580551dca3d5426e806f0fda1bfc3f186ed0ef6028a3f0c51108cd1df63418075035a05c406b91eb002a052c73193071da20a7c35d877b818a482a392c06f0d751c8e05f80b3002a07fc0d686830d020f7474c83e11cfa3cec0b8859f0062086476f4713878a00540ff8055046a01bc05186eb0ff61bf426e859f1d82395c26b8e3489bb01547318e3f09ae3b4211ac3c5017e02cc02a82351d5e391c038829f014649149184083802a39e2012c0bf0d0202cc34181ad02e200c410c80ed01ae47ac00a81ff01060f84012818d1cc6395c2cf8e46804b494406683c5002a07fc02a80250e2601bc05186eb0ff61bf43bd80550ac6398c71f84d7853e48a2012c0cd078a02fc0598055004a3d0c76082351cae137471a4083a3d618cc31d8573017e1a040598683035a05c4018821924a203b406b8373019a0f1400a81ff00aa18f40a5846b0e46135c982806f01461b9c40586dd0f260fdc1fa8503189e080404187250baa482a392c68309b6354a391c0150296494402a8f551dc63b3472f8e3b09bb01bc0e5829f02721c8a26bd25106e6033400a81ff00aa1374389806f01461b9c375880b0ff61e4c3bf83f5262a135c7318f211da11c4e77285631d5d137692880cd00aa47fc03784dc8ddf005496744dd81461b9c375880b0ff61e4c3bf931287cf028c96c86e6866b112c97a8e38863304e4031431386be095e90b86d282cf00540d686830d0239cc76b807502cd08d600a81ad0d061a0473d8edd02cf497c0b8414b831a064472f91eb1d010206038837300aa1a0401280a30aba1b9c2fd880b0c0a4b52012c05500e248ec9794015a53e005406680cb004a0202073c3190ee21dcc3f89168812b1fc43b987710635020612b83e6804b00540658eef01ce0f7c00a80cb035a38143418025019a020477482d111be3acc1d68ef1012e024c0368055065e025436b8ba125a60b1c09989ef025a10f403080d706be05a490d877c812b06b407383df002a033406580811dd20b440128eb3012602540b340e7802a01a606680cb1de90056034808f002a01a434083c504aa4a6a034c01500d2039c189932c81cf1bbc341918501ce052c79a40e781ce0b440128683002a137462d92a1046a06ec36b4235804a027c050816780da015414c91ed0e4a1edc389816682971bbc19a80e7002a1a0c1ea814b230a3c3a0a5c01507aa0f3c034802505a208d40a5920c846b07f434486830d0e3d041d682351c36087c54846ef81ce01a47868f2d002a01a41e783d51e76052c7a543359dd2039c19a8eee8daf4ba49764335802a01a41e783d51de2052c77e40e7802a1a0c07387ed066a11a41eb927688d31a0c8f94335802a1fb40348f4d1e960f5c91e40e7802a027476d83d51d723b8a04ed30b2631020677a8ed504a6034a00ac015011e1a0400a825500d206b40738081047a027476283df0bfe1814185831100da01542348ecd0316478204ec0e7010208f40d6801504aa0c3c14c830b062201a403680550d0247b4392871d0f6e202c377873d014609b40c58605267617fa040c01504aa039c03492b5035a0c3c14c830b062201543408edf00ee47d410c8ec50436070c11f921e802b01a419a80e700da015400a826b01461b9c37486eb101620343fd86d30e7a1c343958721013a1b5c783802500d209ac19a806d0d061a041688c6102d2004c102821f1c2202043bdc7e11da10206034833500da00941688169000a035c34188df035a01548f686bf00c60a640408137025a4bf236bc09d1e0e027475e809d00d20cd40368055002a09ac05186e710161cf407380250dae06bc79b80818d061a042f085db0102318236bc09d1db506be03b80a30dce202c39e8681248623ac14c81c325d2085c10d8266813b01a419a806d00aa005413580a30dd61fec39086e9101a1c3404e86d705a23adc0d78f128daf00940368166813b18cc00a863b0ae609ac034833501ce009403680550d061a0404e8eb71dae3c4c03b85631b0623ac0e185d7042e086c8f3409d804a01a400a877b066a01b402a826b01461bac3fd877f013a3b4475786d71d92393236bc0bf07b64c941978ec0813b009403480150c6618ec2b9833500da015413580a30dd61fec39086e710161cf407386811c3a01dc04e860523ce09b410d92e9042e0a640e181f2813b18cc31d8573004a1a0c3408e870ac6027436b4e87804a01a43bd806d00aa028c374880d0f161b9c40586d325e20ea499b8f429c3b1a0c772926f0ac60be462f477b8c6618ec2b986830d0a1a1c3408ec50c363d342b1809d1b090056034833500da1a0400a933d0ef637fc70e8e871d6e072c8fd87769d0f01b402a80a30dd22034386802526453876034833500da01543bd8dff01461bac3fd87210dce202c39e8015267a039c01286811d8a3c340e591ed23f60a642fc92e924291dee0348335002a3c1c0348335002a4cf4073806d00aa090405186eb0ff61c8470e4335831249949994015802a0cd46ff802500da015405186e9101a)) (q (ReplayFast.packedGroup 6 0x1032102c8cb0e2107fe3db876283eb1d943c841af90161c2a0bcd1ed040248b2051c3df077d01a60348015014637820b3c06b018e088c021807c814700546ea807102e605d48f580150d0637446de926d1b6a36e41208057031a01040bc807d0dbe20343748167014637941e891851bd905e600a821b043e4b246e640e9832a030204ed28f041101a603480151b8101a60348083802a3752034c0151bc200546e4806d03124c5c0348683013a461434286870c3606bc07483d3035a05e402c83d30d06461400a863f0c6648dc6f280a30c0e1bac3fd877f010603440fa82af1b7a0a7c1768baa83eb005434191851bca01641e98199029e37740e0832f0ac60d8428883711bd106be3419185262e0624036831101d20f4c0d68179802a372491b8de500b2052e05186071c8103a600a8df0813b01a4074408180b207d2034c0810d0201a4129929c81031a1c344868100d201dc1298215043208e4068802903fa4c5c0c4806d013a03041ef83e524b206b4129868100ee085410d80151b9213ec91b81af059e479a034c069017a1a0405d929a80d300546f0814b02f206b43419185262e062403680151b92020427d8ded00b2072c1e88069029e203438f876103fe4a3436b41ff80ba0b440c4806d002a0c449738299025a035c0b487110fc61cbc102821d1b8906b600a8dd082f300546e641718dda028a0b3c3c71d29052e98b818900da00546e48de51b9a374402c80cf078e0b440e580a30dd22034386872b040a087c6da817d1b72036c0b140ed87ba0302074c0151be21a646f640838d0e0efa040c63f0c660abc00a86831b9236f46ea84fb01d101a63c5872b0e1a130400a838f1ba900963f186f6802b005495d920f002b00540d680550d061a040128e731dd21e9c03a91eb02e2237c018803301ae03b40408f09074e3c1c05f83c507c60f6c1f0816704324bec7898f0f00de063c03480a28103009475b8071002a00943d38e730d0601d40d6817101da38b409c88df2582480436a880d0dbe05d403f8e0880d3015437386eb10161fec3c986fd00d2396c19a8f4a80d30dcc7a340258d0601a400a81ad00aa0094049809f02960f8428092e11bfe10f4193833723d6116c73b8e791e3600fc1898066804b4c5c341806900f200540d680251dde39e475e80cb23d605c40768e04804b01a498b80810d021a0c03c81ad010605c401983a7004a0f6c1f0932a81074c5c040801500aa3a0c7388e6b25160f5c065808325c20cdc73b836f26421b0c00781f481070f8437740818d0200540d6805507c64c2c9708033066e45d473b8e711cf239ac91c8e6d007e0dbc06580670da6202c373871d01461afc1e4855d0eee39f2034c081002a1a0c343808300d2052c8c28175077d01a6034808104d6020c3418075035a05c407688df23d63844034826b0102020c11a817907a20f4c1e384691e9905e696480710d0601d40d6817101da035c46f91eb00aa028c37386eb10161fec36986fd09ba09bc0ff81791c8a0c6471241ff80e2015405186eb0ff61c84373880b0e7a086c00a81ff04d2175447581f9038a0a7c721426f80aa392c71584d71d6508d63418075035a05c407680d723d61bfc3f8408180d20054135808123d608d40a58dff004a1c8a11ac06904d602043418075035a05c407680d7006218cc8f588df0c7a0bf4627806904d6020403a91eb11be1a0c0d681710062035c07682fd24d601543bd80a30dd61fec37e86b300d209ac04091eb0ef61a0c03a81ad02e2035c46f926b046a09bc964821b0e251dee31e863308d618ec2b980711e86395c7a0929908962572389c6330c7615cc02a877d23d2479c2b1927105d2490a137cef125a6392c13780710d7508d6040807523d6237c34181ad02e200c406b80ed05fa49ac02a823526061dec0378ee085fb1a0405f82190e250206319863b0ae649ac00a86830d0a1a1c7418e7b1cd6158c040814b230a186c17e923e8103158c03880151ce2032c02a88eb038a399a034c0690102020c03a91eb035a237c341817101da4c5c75e8dff1c0b39547028e32810301a404091eb1bfe237c3418075035a05c40769317255a094c11a8e119d82395c71a8e05853e04e48ed4dff802a06b434186330c7a052c627c5010fc213f246fc1751c0908d619783cf00e24c5c3418075035a05c407680d723d6015405186e70dd21bac405880d0ff61b4c35a86fd0e4208d446f86b39c8a389435992f491bf1a0c03a81ad02e203b406b91eb00aa072c00c803b1c3e0a7c8f642358d0601d40d6817101da47ac7138e47189e3aba040c069002a39ec19783cf002a39c412080cb035a1a0c73592ad04a639b40e5808109fa08d42888e7e846b1a0c0d684fd0a06140421e801500aa0dd41af918924f9020600a8e6b255a094c73681cb079e01c412080cb00aa1a040a580a311d61b9c2ae880b0bf21e4c30286151cfa0dcc1fb4069802a06b402a86830d0202cc05f83c507be0f94034814b11be47ac0b8803101da086411a80811e5239547198071007604e48f142359bfe479476a4081817e1a040598683035a237c0b88031043203b406b91eb002a0f940a583df00d20f1402a9317046a01bc05186e710161b4c70880811d82395c6278e349c2301a47628e5b1c72313e09c920081030f1498b801507ca052c1ef8069017e) (q (ReplayFast.packedGroup 6 0x4e409f90ac803307d400c4ee381aa03448014ee1822a060a757c0431d5d200e02488029dbf170c2dc4edd8752400276dc6b50da93b6603186d5252a1dfa76bc05726350b3e11e8267059e482276ac5cd0ab53b4611e81c7043a081a757c22300fa49341344e818c0e09b2731c19b01e604d2726c19d04a20c12721d1af0ed5264610085d72221263617c91d8931314942a7497d8ad225c638987c292871494942490d8d4e1a5a474c421099122962eb869c90f7250c74089910c921a0c452887b1cc61a5a43dc5d110f62624474898d0fbe1ce47578e43121a06ec4b848e9914a1a0c74089910d4719243518dbc914b3a044c8806d00d601bc17282e310f62294474827505b21d741c78e4d045226340f0858912f93b362df86969cc71a947314ec98a9a1d943ed4ec58d461a5a760c2910c4a154275ec73b05193ae61d08e049d6f1ffc95e4e81a57a1ffc3ac8e4312e23a044744eb385da0b5a757c06b00de259a753c6510a720e842638ea70b6d3aae35486969d4f174c26a869a9d4309cc17882a485b70b6c34b4e9d8742133274cc75b235e139274ac4d509913a4e2eb85a49d1f021c1df4e878a7216da740c06d00de0b5c17681bb121939fe1d084c69cfb0d341e14e778c96135a739c6ab0d2d39c619e854c9ccf14f429d80369cc7390c4b84e5f80e201bc2d24e5b8caa19cc72bc881062d39560dc81ab01813936035806f05be0b94486887b12cf0984113494392ce13444a14e4b8e7208a2723c27505b126262e185cd131225f4722c07100de38ea721c4d31285390640087da9c7f20043394e3b8a4e169a71cc0590f0249849019269001e020271ac695077938ce91592969c5b033406280cb204538ae1b0825700cd03b60cc80d501d9389e29f85b69c4b031c02287969c3f3874891837b223538761b78375223d13ce2798e1b8842131a708c5d1078138260c6829f02451f4e065824503961f4a702c42109da131a5fac5c117e937fe36980669be301b402c824b031248126f6c51d0d2d37a601e806688d3151c2344de59bca0f2c1ea914c9bcb45741e491509bc31e0c1af424780de091c909409d80de091c168809c9bbb11040924dd9838a4b7c8b981f29bab00e403f41a180ba06840604dd1834604b26e6c5c30b79372690186ee81d3017407448df8072237a6e2c5250aa1370633f84b082c70b440c481629b7b172434b4c4f834a313a3dbc1c7040e1edc0f54db98a7e16f26dac32906bd17c62f880c089bb068402e84dc8f8f1f1c1a947fb87ca1fea627c25523252fd629c85bc92bb16fc2de48eb835e059246fc7a700c5232e13a82d291930a343a387690629204e8fb81fa864f203c0688326901f186430b8696901b19fc256480b824a1be43794803886e04223fdc2550c011fe622d81328fef04243f9c0250d791fc60e5921d03e61fbe14c83048fa7087c01c87d28fcb489403347e38c9a192416642338b8a08c2117c2330d2a08ba3eec25506151f5e2e186968fab0c4418246298d9e18a23e9c2072622018a3e7d31100cd1f263a683168f8f0cec19c86468f7f062c3b047bd84aa0c323dcc74f0e891ede38c872c8f6b08fc3ccc0c70086088c3cc47af8e3e4a5472847a78daa1e9694a807e864f0c9c206479fa4ba0d82137c19104dd05e602c81788f3301ac927479780d649ca3c8c05911d51e2e02c92428f13195c95846c380b61b0a3c3c24b1ea11e161e492fe8eff01ac96e477d848a49fa27dc01509f5019e02a806680c70154031406580aa01920b1c06d02c507ce02c81f2840f01bc103416580da05920b4c06d02d10d8e02d836286c3016c1b0407d80d601f21c9c07107250d7e02d835e86cf016c1b3436580b60d920fbc05903ed07ee02c81fa83f301640fc412980ae04a2092c0570249049e02b81268247015c091439180e20e421cac071072901fe035807e841301bc104439780e20e5a3bdc8030fed1dde40187d28ee7200c3d2477190061e123a9c8030ea51d9640187c68e6b203c39a46b98ff61ae23b1c7fb0f5d1c663fd87188ec3202c92346b190161ac23afc80b0f111d363b987708e7b1dcc3af473b8ee61d3239cc7730e751c263b987088e5f1efc3de472b8f7e1e7a391c7ef0fb91c863f787d48e3b1fbc3c3471b8fde1f22362c8130d891c5e40987d68e27204c3e747118eca1ee2386c7650f2d1c2e3db87e48dff1edc38d441f8fc6107a37ec7e30f691ad640686b48def203438b46298ff218a2362c7f30c51107e3cc841e80331b1400c46c18d82006235ec6bd00311ae635c80188d6b1ad400c46b18d620062377c059265d1bb6070805724411bae4648bf48dd301dc8d646e781aa463a14bc64d052d16e634085b8843301dc10c421180ee0842109c0770425085603b8214842f01dc10b44c98d0613222dec6810b79132e34184ca899b1a0c26644c78d06131a096c05d025904ce02e8132826b017409a413180ba04c2097c05d025d156e325855a8b771a042dd45b78d0216da36fc0151bd91afe00a8de88d6700546ee4689802a3762342c0151b79138e00a8db889bb095495544d78b9a1a5a0a4c05d032a053c09640eb832a01740a480ea88d3151401b43a78e960e3e3f78738866b032c90043278772461a18cc2dd04610c4e17082fd8ba208c2167d24b0e5509be26f84e30d7509ae30a82358a36) (ReplayFast.packedGroup 6 0xf40e29127019608fc818886100c6376416382b90da6458c90e8080a063442411f80b5014e04dc0e0817d06221e64818505ba0a60dd41b7877f07e20da4948802b003616044c7905b25b241768a292052295416e1ba836925aa158c76391092402186434b815524e5414e94893030efe0fc41b492d50172029c8a98f2f081a0554939880ea097160420650498fa649cc73947bba4e639cc0e0477f87e20da494880b9014e1dfc83e840d260638bc2c689830a161eec3b8837f06862542717c675100e1cbc285477f87e21dfa3e9c0b5014e4bc23bfc37525aa0da41b785ed075a465c84345ed8056006c32583531c5d0eb605c80a7081a481490087d3209e41e42b1824d07ae181405b8029075a41cc19785ed0b3a167c10c905c875b413c83080cb20f2093405b8029075a203c7fe82e50422417410f92790dc61dfa3e9c3a9076e203c82487d3210a3bc60ad92728fa702dc01482e5042249cc09b815b20ce401477887d320bd41268258ff505ca416c82980b7005208442dd9049043e167c43e52a982ae4aa2986d29126054aa61b4929109610fc697f83f106d24a44253837d017202d495453058d2e060498652db8d2e39dc98752a989fe4aa21f8d2ff06f20df496d836907e204dc96a9291016a029c93981c1064a39dc982530f8b924b0c4cb897f0a4e1e8433a53058056006c2588353227d0fc697f92db07e24c1492b837d087a056c02e90bf20fe43a401d80d925be1b4c36a86f9252a04940c390d302ea4c3603f902ea613194434d5307874216da982c15524ad4bfe94892ff2607123c2418950a5ff4b6c7ee815b25fd4c0626184fca5ff4b6c7ee8fab00ba3e4c1f583f106d24a4405a80a7095e10f40e0831f1f8e063414f824b0f0e3e740ba81731ece3df403580d90d754bd62e8808d07854b6e1f792db25e94bf614f8316a5f70c7c0e04fa58b3615747dd8fa525ef071492652f589a6252a979c369094d4bc60ad81c0a5df0bb48ea52dba5b60dac1b983711faa4bb61b49196a5d30cbc1c84f43830e3d0a973c0b5004e1d5296ec02b00364b6296dc02b00360da496cc58d06a54b5605c80b50d0613f436f52d3910a22c40f08982a59f14942a651f3a3e619d2966c1e10aa538ae00b80071c554b0e2e485c313254b061bc90b2a5774aec1b9837920e14aee7be836b1ef54ad62ca895ea567047408c9210a56300ac00d855906a54ab62e78696a5533fac1b99158a5474b7c36981f10ec1232613988c8a5430dc41be8faaa53b4a74237848312494a76495847112ad4a461659290a5373af44c452999fda158c7ee5293a5ca09a28b1c0b500ba43148a9829f0ac644e43de9162a5230b24947c0b5251b029c0e05285817202d402e84ff250a13f223dd28d08f6255c248892488f711ec23f892aa51b214c4248477109d4a2e02e8feb1f32110c7ef51a58cb2176c8d252858842119a93fc02700360b8c08a51f783f647dc094527da396228a93bd2010d2d49ce05a80a705be0702900c0b9014e4802938c80f081949be2698940a4db255c2698936a4d70bc48e19267862a49963a6881ca4c71d1c147525f9072477c41f525b8242231a92cc85324af134c42652559186494626988baa49f163c1a952058172029c902524d847e1e42361c6c3010146fe0c38189237d1f960e28795849a02023c7c3f50fca1e523bcc3c7068f0e441a387790f191c2e12180c724d117b61c985ed0e161e3a925c4c102d1491e0c380e10251491602b818f1035490e1cc84f2a47f395c33a523d8842188430e84c9098e05741c682d52312168291dc15d071a132a91cc085077d48de38b87449d83057416a47a18ffe1f142a6479d86861e7421d86230c4e15448f0828e8f3b1e743d0871b0e763b02918c343245b149c2a6522b884211aa04dc681013609542fd522987420f02913c68d07360efa764c5d70a4e3b242d052218baa14b42d042fd85ca0bf290fc2f1062d486603c80771b7148563b287eaa41b149c2a78ebd9d7a1f32148c747052108de03980770b9e08da905c07900ea132a903c32f2421481630a840ca403185c20651ffa2e21a728f5c07900ee2fd4039802f003a170c8f551fb8ba61a728fac4a108c947ce3ff874709c947b6246810723a143562e490d4a3d70f041df840106a547962a791e18e361d2a8ecc07300ea060a8a6c0b3015e01e403a914d09fe132a8dad1af23bd46c617c8308a35b1ffc3a391dea1ab01e40398407077d425684a829f21a9464e33191b49dc30b7c039802d003a01d416382bf1dc115be2b78646a31f080416c85a323131c8c3ae516b8a4e153a8a8c65722a145768d88816a2a30a9433986cf10110b6e32682daa29b01e403a911188421332846c64d2395408e32b827b05d246fa7aac1d303aa191a7a8c06f047a206a7a6c51109fd3d2e02c81c50d613d1e1e9832f0ac60d9a7a1c0e11dad3d0603883d10ec13cfe125819124d13cee0e281e69e6f196434e4f35832e0302798c3af0d2d3cb618f91149e5303840c38057258a49a435d86b524660d6c0fd4f21862e1da43b58747100245aa78fcd8709a2352a78dc4d11b19204640887fc9e2f13446804f0f8aa63c368bc86709e1301742314f078a4e1542781ce410b453c063058efd8d96201277cce5722d93bd62e6859a9de3417c2cf908c9ddf401409e8fee9dd3))))) (q (q (q (ReplayFast.packedGroup 6 0x421a2d7d0851ef9144e1da9186895f3cbc1bd8f1488573cac1bc8f1487e312bc1f8842b118216bc0bf8512a297072c3c8514783c20a4c2a9d1e10aa5144e1b4836f06ea4554289914b228d45567d28f1ca2970dd41b780150d2e0ed428a9148a28f0dd41b78373002a0da47a2914520974ac434b45af895e0fc421588c10a26005402e85af20960dec1be913d217a3cac09e90e702aa05fc34b91210ba20eec41a82232059412e00a836922a60de4825913ea26b091493c45af87e212bc21588c10a2a16ba86bc261106942264808261129541764cb826112393fb606590d7203600f41118ed89f8707f48b345af8a2600548ac8f3306f60df48a085af22a9144e7e18fed20ba144c892505da2420df48914fed86e60dd48948513224d3f0e7e1837306ea145c28f91609f873f0c882851321013f0e7f6823f20ba032c874813d06fa3f0c0c6931e9f871a9435680b7016a3f0c1868811057221827f6c23f20ba032c35680b7016a3fb409e837d1bb20a6414f830d1f85417602e90bf21820df428990bc9fdb145c8ac4fc3a262144c89a48c188560fc4257836911823f0c7f690891fba3f6c1bb905d1f9d42264608fc306d242247f2836b20ba3f52844c8c11f860da41b8836d1fa6417628b904a9023204495e504b82aa15527f6c4af07e210ac28a88c08e7f1bdc39f4fe78b961a5a1abc23f038a088c3cb807d06ae1b8491980809faf379c7e8cddb06da375a7e1c0b9016a017431e86330d06119c2804f61816e00a410d82111f463d7410e8f609f47087c1118fa29f67257c482826110e13e96015801b0c960d4a460cfeb1fbe3c24945837106da3f9c7eb88c10d1a1a3c35686a9120a257c7e183b704c208e443848c19fbe3fac1b68fd706e23f9c36f8deb0b5f05fc1da869688570fc428d904b07e212bc1b4842b0b5e1b7c7f3836b02b23f5c958851d1fd916be28883f08aab4ac47f6450f8792143c7d9806f0b9a17247d2450f816e00a428782130b7e17042d78fa500e23f42287c5cf0b9608b47d2806b1ec91156013801b0c9a0452215d04b1fbe00ac013905d0aaa143c22a842a8aab19fc257815906d210f4256450fa09619fc1f88fdf0a1e12bc0ac8ddb0d660da4013801b1182258422c927f022a254434b82952562191c7e785550686260a460d05d20963f7c2578fab00ba3e4c23688c105420a7c836c8110cdd23060ac80b7016a009c00d88c11f8e045415882bf061923061738159017202d402e80270036140422c8115052a0abc45d84d11181417682584af02b20fc47ef867f09da0da4256504b87e2412c1b783790a3614448aa504b87e212bc288801506d200ac00d904b06e6147482e81570c3e0d4a82ec51b228d412e015801b22820d4c0ac851d0c3f17347f643f187e24a4495084ae8aeb02e4053904a87e341b41f8929112ee0da405c80a71276122482e8faf0c3e3f541b583431fca15d44b6461f87e24a444bb893b091241747d7805d1f2e41b419e86750ffe1ff439491710876103c30f844912ae119c335914b0d3d15d620692050aea4a644b7505d87e24a444bb893b091241b41b4837320ba00ac00d83530172029c2c6840d12e6442433a88050af61b2c4b785630c1141761b7837306d202e4053914521fa4174844840ca0db0fc49488977095e0da405c80a720da24ec24492a91fba44fc1bc834322a649bc4b6506d87e212bc836929112ee0da405c80b70056006c49d835309124a842c6857b12e6448c303860122b54a861b49190a0db0fc425783690056006c1a980b9014e0da4948906d24df1634206506d92ee0da48c8906d22a5420688192a122011dfe874837d21cd12be84084af0efe41f495d8e3120a2138c05a80a724de49cc0e0904120c60c4419287b50d2e0eec7ff526f895e1dfc83e8f7d06fa056c83f5081895e3df43bf907d06fa41fc28890808eff12bc840851507e212bc1f483690172029c9488977081a16342c0896d12de1dfc836c48912751dfe94889770ca619bc402871d06fe0d0c49d44af895e0dd41b783f106d21dfc83685ed09c60eb2844c5630b0225ba836c37506e602d4053805d20764154843908903820c7c15a906d22970a7c4615089858e1f4a3bfc4af06ea0dcc3bf4f858af60d4a3bfc77f2116146c844477f8a2a144484344af9f0a12bc9379290895f0fc47c284af0efe49bc1b4914b1f020dc48cb8f82a2973dd402e92051f0e158c0ad896f0cce15cc32084668eff1dfc9378853092a25da3bfd26f22963e0a257cf8506d21dfc937929108f612bc7c152f180d601c47ab83b11efd4b667ba823f1eed073e0e781cd0d894b5633792b38d8a1ff2937c5110a2a42167c183711f011dfe7c2805d1ee20fc40ad8f8306e2110c7c0851512ad0fc6281877f252242141f88f8302b6452e1b484b087e3421428192910efe0da41f891911fb94216281930ca0b7190431a846687e30da4948919107e1414e11187969fdb009c00d908d02290fc605c80a706d21dfc1f8840d240a4a449818fed1f5e158c2c0926e87e30fc494892a926063f92071c23f00a64b1440d924d0d6a480c2b2856101c603940f986c525661ff433788608eff0da4948877f23220fc482983751c5e416a83cd3290e3d41ce125931ea0bf020414c9162a0b7414c1ba877f07e20da494880b9014e416c206910921d6) (ReplayFast.packedGroup 6 0xa8402fc0430a12038c02f851b1f01017e021867f07e2131428480e309c6112c0c783d508da0d5c2d783b70762017c82a45af8a36400a1abc4e3031e146c1ab44e380ba146c81d40e38a12138c26283691f4a0cf4021846d07e20174071844b1ee20eb481d40e38a12138c1f884c507aa0da47d2833d008611b402e85af0cfe0eb481d9055031e1a2480183b100bf420c197906500e2001611f80cb00a60014934813700be49840718367002607bc35d468989c60da47d2846d067a0eb41abd065018a00e482a805306ae410a2d7c3d500ba3e047b892f107520edc0c78f7f1eae3dd402992051f0e3ddc7a392610e1514261f884c507aa010c1b483730a12140c8cb4509a5e23dcc96c805d1ee2063c02985090aaa033c7bb45558d8e0fe2284c3f31eea071496c805d1ee2063c3c88605017202dc2ae85db0c023e1a262c3691f4a0cf4021846d07e202d405386b30b5e131483e867f0a12140c1f7815b038249cc19292da8a133df42aa867f00ba40e40c783cb019a41441b480530a1249a437892250e3248cc386868907f218142cd855d0102071482046898a92410401e81c525be07b40f9813705120a6414f82cd063e41aa33ec1c503e51556828823f20c5142603580711ffe0ec483d44c58d660cf4021846d07e213541b480b9016e02d402e92b102b2155493f85090cfa1ab435484ad0d1238144748eb9098a0ec418585ff08d608e432786670cd600a405b8219128a19d44cb891d11ee265444282ed132125163ff88050eb21ca4390896b1326188c296843b1289264e2b38e250bc2264a4b5c8791216239c4c388c712d308048b34689808605641b483f109aa1acc2aa867d095a1424354833d08da0174344896912d624e432886710ffe201439487210876103c311846b0cce2594712c5db0acd1b36366867492970174320863508d51a261b480430d6605642aa867d0d1213444a8468986d2010c359802b003614240ac85550d521ab4013811506a6194433884d10ffa252c48091710af60ac44a088bb0cf3176c1788f368b5f010c28d83690d66010c1f8805d0752142481c907b031e0f443598509076e3ffc33f8f7d00d6017481c905100a612c42538137087a0014831450982b2464433e8554861b132c26089548543055c2aa851d0cf212c2069c6550ce5010e1f884d51e12017402185af01a614241ea82a11f823f947cb8faf019e08fc225882b248a3e9c90181c503e60a6414f8fcb0d120c342904689816a029c0aa92fa8543142426a8f0906d210fc7c18f090541142626a8f0900ba3f6c7ee8f930a1211044ab82a18a4219ec0aa8961092a213a069c4d51e12017406982a106fa42f409e844102aa213a150d08100ba454c89190bf019a0f2c11f818f0efe00f4029817d20a640ba069c4d51e1201741ea837506e644248629127031e112c0658fa321d620ac09b805f038a40c4926852106aa19ec071404387e20da402e8043002a1a24150836f06ea4554069903d216e05fc28940d387e20a84225836900860054344836f06ea38948aa84d51e12034c8339077076a41148c382e5030221c4111900481a7112c0c7836906ea0dbc8aa801509aa3c2405c805302fe203c4af80d31c3a032c7d1805f21ca0c9c1ab902a9c4b455426a8f0900ba415c85190fd02fe112c71242a187e2010c344801509aa3c241b4805d0542440c828909f1d760dec220817f21f238964078e2485430fc40218689002a01741508e53217e40e41bd817f0a2642ca150c3f100861a2400a84d51e120da415090631c3e448c776817f076a110434b86191c4b034c4af42a187e2063c0218689002a0da405c80b700a600a411f82a1027a41fc797817f230e0ed489f832707563844817914f0b860f441098e251d17087c88942a1847e010c06583f1031e1a2426a8f0923b64c7c14c82a1053a3a2c220884f05960b0c4b091cf112d3a2e00a907f1e5e44cc0bf830d0d2e055418f88430c2e174486b885c861b02dc05a86ad06191a2600a84d51e120da405c80a7081a3a2c7eb907f1e5e1a227ebc36909aa3c2474580b9014e103400a836f22aa203c0bf83ac9f470f54029818f089620ac002c0cb047e1d8476b86d3000a018a745c36908f6421c23b847d011f0b2c4bb404380860fc426a8f0906d2023c7458f8382aa11ea745c3691bce1afc05c80a7081a1a260bf880e811f010c1f884d51e1202dc02e802902fe023c7e08fdd1f2e112c34485d10b860ee443882131f463db2344cde70d7e461a047c3f1011e010a0d6c0b9016e00ac970920f00d1023e0bf80b9005606b430a815508aa203c970808f00d106b626a817f1e1202dc02e8029035a1acc6ed8fbd1f26110428f86970ba2170c1dc887104263e8c7b341ad86d213540bf8f09087e0db44af80d31fae3eec0d6867b12c2122449b41ad8d123c2405b80290d2e17442e183b910e2084c7d18f6481a70fa405c80b7016a3e941da83b7047221c47c1869701a63a2c0d64f838cf61ab44b0890522d23bf495e404387e21354784836900ba014c2718f771efa36dc7b88f751f060f540c7844b047e0db47bd83b5210a2414843840712be0edc13282611eae1e5c0218f72a10f0da405c80a7081a255c302848f256a2582842c0b9014e23042068323101d2306356917c8b5f16bc460907f06fa41f2460c37506e6)) (q (ReplayFast.packedGroup 6 0x19bc87386571bb1084e021800506d2084c21b919700860014109843708561acc28e833308f71a5c19183f107850cce0dd8043000a084c21b867f02b60ccc09c886108da210c42685c910ba19d43ff88090f8a1d3423d88350953098418d447b8b9e171442a923110b50cce02e92c12179084e3598369016e00a419983ad1c3e12a428a8f0908f60ee430b85cd0ba2170c10981bb1f6612bc43b886d068611c489f44afa11211c4745902e88f712a43598333118211ea254c33306d202e40539201081a11ec30c832309510eb605c80a702b60eb428d904908190cce1b48333095d12a6359869688f700ec3598369016e02d402e84551c3e032c257847b217e440c09c80d9066a1b4c36a86f9252a382489984a9230e05dc86987ef0dd912a635980b9014e103430c930488f7032c01d86b306d202e4053805d027e0dec85990f901b20cd436986d50df24a5423d840d0c321a5c03f8181205111ee02e90b30d66461c28a81772282433c0c58ddc88ab146c3e94437886e0df41bd913c886f44fc1bc915287e31f4c28e83eb83021a5a10fc18d20e5023e05c80a724e1010e0028043011e3f7402e8f9301b2376c359836902b6087c3e99273064a0fac93b8fda87d71f4c02e8f93063e3f1c0c68fab1f7a08fc14f80cf07d61aec3c3806b1f3a05d47b343eb82b649cc6ed86b307d60fb44b985c908a9087e0478fdd0a3601747c985111fbe063c7ed83cb01b206ec7d5821f1f3a01b41f88fbd019e1e1c35d92231f8d0fc67d5823f1f79087e7ed8fab00a605d47b3806b0082032403f86dd1f7a08fc3b0408f86d2087c21b8fcf25621224241805d1f2604ec06c83f11ece01040478f9d030e049437d929500fe031c7de408f88da376c35981770d2e0c9404784d51e12213c0da929c811f02d40538fdf0a2e023c0e043f19f5601747c983b1076e3f647ed8071078e3ef411f80cf1dae061c254421f80ba3e4c09d821f07e23d9c23d84a982ea3e7223dc21f00ba3e4c09d80d9030e049437d86f524360fc47b3810902ca01247e783b11fb213047ef83bb1bb61acc05c80b503021a5c28b84fc87e301747c980d925ce3e740c3880b0989087e236805d126e118c276929102b324ec24789508087001402e8f9301b23eac1b4804302b23f6c10f8fdd0276110423883771fbe3f3c28b83f108f63f1c70486fb0dea12a2262c041021112a602e8f9301b2060408480411ecd11ee19180b7016a0c2a1f8cddb0d66412a10fc15b087a05ce1b4880c82b3010c02e8f930a2a146c7ef84411fb9010e02182cb02b23f7421e92f282b311dc23e805fa52225da021c369087a11ec2548fdc800b010c976800500be010c1f880b700ba014c014850302e6056427186b31f9e3e4c7be851b098a063c7ed817d07963d9c035804501923ef411f85550f2e181c10d821f1fc23ed42d6821289c705641b4805d09c613ec7bd8f91031e146c2628fd302fa19fc7b280c90a1d13ee28d832906d6138c1ea8159017202dc02984fb0a12063c22584c502fa3dac7df85750f060d9c2ae85631fd21844300457580d608fc06386f08a1301747c8836b1f2913ee95d8f8089c7135405c80b500ba00ac013863d0c661a0c34292e122ea11ac22584fb12a90566013801b0c9a36dc0ac811486af3bf43044173800a017c0218fab1f520dac28d8fac800b010c1b4800502e60de41ab90512202056428d8dc086af010c1ab851b25da010a1abc35702e60de4002805f00860da483e842b02b219fc2588015098b05fc6f644559d5641221abc00506ae072c0e280b7005217442e1821321b10ece369806286af010c33f817306f200140218369075a439c890817306f20174002836900860eb485e803f08da0fc426a80cb047e172477a855d0af6020438f9203252a0d5c92283d11bca0ecc728902c875b146c9004357906620bc33a87ff0b861f64722883082e7001402f83f100ba41c485990f9031e05cc89e80cd07960eb488d823f06ae07cc14c829f23de44aa1d6d0f9038a43821abd0f9047e014c919926900d605f4814417380be0014021907102b20da41d68dc081c7201433a400582e601841b9836f07e20f5402f804308da01741ab90b521f641d40c7844b0cfe038c415800486af0d5c1d6c51b00850d5e0b9813700860d561b48dc082e70fc41b4804300be0dbc1b9835508da05cc0ac904f06ae12747d1906082e70fc41b4804300be0dbc1b983550896213c0b98dc1080e038c83a4357802a17b41d6907482e70fc41b4804300be0dbc1b9835508960f5405c80a708aa103483a805f06de0dcc1b483f100860d5422584d5109e252c00a835702e51156427818f08da140c24d8861109a19d43ff87290876105c209812509d61c44381435788aa11b433f84c50d9a21821aac01508da135405c80a700ba393c85a90370cfe05644308355081a19d428c87ff0e520d5c262c15908da009c00d8115095a213414a894b0cce10ec207864686af187c2cd435582b2017484e84070c2a42e42b1857510b10a8614c878a800b438c88e81c5000905ce33f83691daa166a071c37306de017c87d843d21c607141f8837306de017c02e90b5031e010c33f90fb07aa11b40b9817d21a238b488e806d000b00141aa924c80bf010c1f884d506d2017402f81590cfe12b4071863d0c6611aa071c3690086) (q (ReplayFast.packedGroup 6 0x23c00a8041000904a619287d280830324020807b06e60da47d280d9256207b41aa867f095a10f401580b925c214742888f31064605dc8e5807f059a1b8414c9249248e04a40c78fa083db0fa41b492b1077d06fe90487311ea1049e14c8e4c811f056c00a407d926e0d644a0405f912e0d6445140158086049c1b98375002a00148939109027203640658335047e1b4c37c921d1c1243ac89c8dd9038a0c7c82f4015802a010c09380050272036428a8f0900fa0ea41db805f109e112c047407d802a14547848005024e04e4021836f06ea43f48a48fa31c39017e0028015037e145478485030086049c1ba813901b20ea41db808f031e0f54225807d00be20ac48287030e2219d427588090e9a0c5c18d82f105e6032c137408f8086001401d8375221a40cc8af912900d60cbc19a86d31e9643b202fc44b0425005600281270272010c0f6801509aa112c7848213109d005602181ed00be049c1ba800502720dcc06c929110c2142c3e0874d045a005488482c7123a449c19a86d30df2382418b401586d20dd41b79155002a023a116c323123a0c5c47b82e9057223420f6c005024e04e4021836f06ea03640f68e1d21fa0cd436986f900fa382440841ed86d202e405381ed25ba10320f6c005024e04e4021837306de0dd41b4805d228a07b423184d51c5e214c884802b00360d4c16382b90af6230c8b1896e83db010c093837306ea0dbc8a283690056006c0f683590896113433788070e5e0d4c285857b12dd07b600281270272010c1b9803b06ea03644ab8675100e1cbc28584c500f9049e09381590086049c1b6837103da3f4c002813b06d208b4186802b0036493a186c1b510c108b60938005027612240da884c83db0014093813b0086110c0f681b502b1084e165896082b34a440ac8483091225da0f6c05d109e118c28a88532522123c4304127800a036410981271fca010c1e481ed045a0da41b5830d1fa908b605a800501b2084c02181271fca0f241168fcb03da02dc3f78043024e3f9400280d904260f240f680b5014e070497f82b9118508b61168faf00a6092c14f818d2482033c7e0422d80d601b47b681751f3d07b67d78053063e3f047e5823f019e0a7c0c69241103e0adc41141278426379c35f804306d202e40538437081a049c355832324ed049e002821301b207b47b6804109c610f409386fb252a01fc0638fc0824f3ebc05b80b51c1208b409344e3808602d41098437017207b47b684e309fe3faa271c00500820364021844b00fa255c262c6fb0dea134c08441ed9bce1afc1b481ec886f14547848feb08960cce0da884e8427379c35f8043000a0da405a80a7026e084c7ea836b1fca0ccc0e0851f0a2a3c247f5844b126e041c1a1889712b217348e54333864a0c8c0dd9276842704dc6f386bf016a029c10981c124e60c9434b836925610c9e31b8645055d084e1b48de70d7e084c19283232095084e1b48043000a04dc1098fe5061b0c3495880431fca0f246f38faf0d7e001406c86970cf6145c3548fc11e123fac11f80cf031e112c4af882b12c2181c35d829f06110c361e48faf01b202dc05a8053005206040bb82e51eda3e7c108806b008203240c38fb7048a072c1238f29045b1fbc7e542139bce1afc1d483b51fc6084c28a91871e123fac2258177061a3e7a109c3b5017202d405387bb081907b605c8181064d01f60c7844b0249010e021800500ba084c116807d1dd2448c1be9121076e4084062803b03da1b5403141ed818a00ec3d2407d845a0da41098fa5000a010c01d86b30056006c065807d02720ccc1db9081047e0cd436a86f70efe07146ec829907760d4c2a481ed0512060434b83250cf60b340da858d0d5d0cce03e80d90272032c01d80b7016a018c36986d50df24a547f6823f1c1201fc8129019063e1fbc6ec407d819600ec02e90bf06fa04fc85e80630daa4a541db900b00fa088c84b422d86d2084c00280430076017433f8333027201848549097086e42bc262900b045a05d406d908e898b017409c909f02b600ec257c223038a08fc3cc8e5106221b8438c92331e7607cc1448299059908b602e909f047e0da43598fa5075a42f40298175045a423c917806d031205c41e383b1217508b602e909f047e1acc05b8053005205d4847806d0312058c85383b1042242ec10d822d078e47a418883f0886f017484f86b3212e071411f8fa5063e12bc14c81f30e3e4a54728900b07760fc2199c043000a084c33f815b08da00ec02e8333019a018c36986f9098a10dc85480d91c123cb488a87d3095e144414c9125031e048a262c03b00ba427c87880d900ba427c066815b103e014c03186d30df213148798241031a1d841e38fed076243fa262c05d213e0c7c25787d305321444091818f220910de0668861103e00ec02e823f066a1b4c36a86d90df2487437b8743086e0a6432b866f100a2024390874d095e13140e2808109c642bc06c8f4b0a5e159c18b8e8089c7487411f81c50102207c02e8053053e138c2b3852f0a4a3d2c0f580db0446423c0ba900a89c73a041e682ef0ec1131602e909721b6036470444af816e02d4182c31f060910de02e883b1bb207cc15a82b1212e004c42188391c123c82199c04306d21acc1098fa5075a19fc0ad886108da0cf4880912106fe08fc065871d100a) (ReplayFast.packedGroup 6 0x1f2440e4e3f85e22f52717c005125538b613988ee9c57199c2b94e2585ba08e270fd29707b60f0a70ec6511c7d37b61748ef89bcb001449a48fd800a23f26eec2f11df1376600289309b8300c40198219017e4a5a4acc0bb017a25620cec251033a0c2a6b9c15d1c8d008e0198023022934562678c989a271924352869696274afc33749958cba0bc434e49938cae19c24c8c1a70181263607d815d030525f620386a90c3500a62968653005125ae8dc88ca92cb0bb495e91b31195257e27291cd2579256610c8035252d1136329844d2441255644f878f8f1e205a4a5c4850912341a4a2d1bb0d3924862ed91dc921b0bc4589450f8ca2143c3ed48a98fb2228e3f48608913f19642ed869a90e321c46a6488f99a6176c66648718bb6351a421d1af052520c62eb85e11a2920be2eb85e11b2d20ae2eb85e11a91208623c848f19b1207e2128646901b367426c8d8a901713446b947ef8c923b123f2c64912191f4e269889c8f83391c8dc91de8f7b0d642b345a98a5a17842d447bb8bae07b23dac2ed18e90cd619a8d188f5f100425185208f4b45c43bf47a18bae47723cbc72310321a723cac3510ab51e3e40092bc8eff176c79b477986a20f0a385c2ed1c191c0e002888e8df739048eb46f78906121468846e98ca245ea371c3431e0d1b467208e928d8f001449046c3890612142378cf48d670be495b868992261a72342c5db236119ee241848516a518f6066878e8c67124c91f461f8cba263230cc5c31d4d091e0c48246813b062404e43ad835a0eb230bc6591c4917f619587788bf7016479f43558caa0d522fcc18b249517b601e8f3a8b5f06647a6426f878e09ba0b9c19f02e516b617891c28aeb06943de451780da01c473d8e7900de39b4735930b1d0618ec31985168acb1704743423785c208da2acc5b30dd115562b183828a8701b40378e468a3b0f9412980c08a2f158c2b9887a8a2b0784114450f900219c2284ce4503c2392c3ef44e38a12138c2e488af0ba2218c13081bb1119142644f84d3112913f644d84d1112913ee72288a889c701ac03784e3115e172c2df85c710c622a44508e450fbe1ce411344e38b8622a4271887b09f639142bd88a089f71f7c39c806b00de089c2e8886289c7170c45480710baa48843ec87e90c151316250846288f7007c0198352889b390433944378c1e3bf433a43f181960e0a1dac32906c50ebe1f182530b6a17f21c1ce2b0d850d56239841108a50cd62ed85d71a25084e01c82128667071412581f28647150c01b41ed8ca207b2186c6ab0c3509be19583908427031476c417387c24c020acc0f3233904a62e18545073e16da080c2e50d523f9a047c5f9017e17ea03ec5251312176c4be405f8ca614943d086708087010c49d8479126d010e242847312ad00a69598670802b158c3ca400580ba0da40028043002a00a403e837500760dbc1b990a3216e43141db900f215a031402f9205219a158c84d8e510dc61f9202fc05d00520054021800500fa0dd41b990c500be1454865405f80fa0dd402e8373218a0dbc85b83b51cba1a1426a8f09214642b41db900f018a0ea4861803b230e426c111805f05ca05dc25788712126132c2c283590982259202fc05d00fa0dd4851836f216e426c0e284d51e120dcc86290ad047e0ea4861832f007604dc19a805f0da501f602e86851b763e5c1b8836d1f2a3e441da83b71eb23e340ac85151e123e6421f807d12c21a9434b8f8904460b94438407d80ba3e5c24a83328053017400a868500860da403e8101011e36ec7c583ad02521f4c01483111f1a3e2434b87b507763d62047c36906de023c02e86850172029c938836906de05cc047805d0d0a00a41dd81290d2d05ce1b4836f011e017434280b9014e49c41b9805d214240343e9909906221ed4855410180fa3bc2047c05d1f4a393a03ec51b002a010c1b48029256200540478369008600a47d2805d0d0a3e540028f8d1f163e240e2851d0d2e011c067802b003606047ac822306a639442a486e10e3207aa02fc053243a02042ae835900fa20ac35882c30202017a047c36900860054014800500760dcc33f805d21423e9428e9099038a42ac065823f011e17242ac859b0776157480687af0101023e065805d2142056c342869706460fc4257900c80530174284836f06e642d200ac08f002a0d5428d8015011e0d540b9805d0a2200a4020c6310c5611aa014c015011e00a41aa81730a22252c33f81ad06d202e405b80410b9217342e1859b0cce17fc2b940418a3a11ea014c3690056006c7c281ad002a19fc1b48fa5011e00a4020812924e61a5c2e485590b35010600a851d06d211b4020833d000a04e41c1871d100a3e941d68fad0cfe010c95882130d2e1594337895105c6041c458402986d206b400a8fa5075a19fc020808f08da02dc014886110b2194c33787ff10121d1c3a684b10a3a4ac434b832307e2210c17282e3106a084492f831b043a088c80f422d89924a5a109c941020e49f20f6c6d10d3501061b4808f002a3704020804306e60da40478015000a147428883c91f4a19fc0f685c907760ebc2ac859b1ebe3dbc7ae8f631ed215740c781c5019e08fc038879083db19fc0d683c90d2e0c8c1f882e505c605dc7af8f5d1ec60b347b08f5b008e0714067823f0532208479440418086)))) (q (q (ReplayFast.packedGroup 6 0x91a057c0af145d47fe2478c2ca3fb445c86e821d221d47d665182ed1899479607b8646903f19ac40f51cd9572121455950f185020a0c01b4287850a0a1a154c2a90c8d120e5608af309062b42143c287006d3f667ec8a0f092633727ecc48d090a28526aecc2b05f22f02248cfd91aba124469e42d785da1a7c48982d6a1b3436487844198832137c8e451cb89aa1e3a8c8c08d077d461e176868905ad3f5e17692ea9f6b3f5c5f04cc39f6a324c651848319853ed67da8489090a32228aac99522aa1a728bec9c309be27028b1d163216145e617682d2a2c704e47e5516198360be45d8515f85e245561768baca29305ac266514185da0b4c48986a081e30bb446b40ef81de03c432350818ca242024c8c1b1132144a60ab818292d7477c176896aa24f09d41398ba2a24b238c26d88dca24346b495e511d85ca08c204ec1cb0139444e176877ea1ff10a42644b07960e0be458c4b8396c6134c5c1478f8f1e4c2287ec2f123b943c68788ca2a1b3436423990d9091a280287dc1b521b7436c239848d146543e62408a2aa1b3325424089fe946f436451b848b08ea33d2879cd5114b211d46b850f1995a11d45064e339c660efa819d033102943b632890eb88663c32873d0e7091212344d150e7956612544d24ce399c612242468a1a99c7338c24a8a28a1cb0bc440850e38912125451050e1a1c211cc24689a6a1c32b0c24089a4a1b734942408a2887570eac34b447188e2122c4e050d99a5228b423f8ce6946f287c2388a36a1af2b4456e84751369434e2a9828c9ba3119c6e88460a1a32ef450481211951433e1b78142a18b07f485b50bb8cb235aa85bc38d0b4d42ce57f81e1172142be29385a0a15310041c550a784c2424a84ec4d116f142661788314a12f1944337904b1011424e2eb8f01238d423e19e805ea10f13445bb47bd8baa1ef2842cb0303c22e5a451c7c51145394626a8e50a10709847c250818cb619745f64e3387c238ca83fd2650d3941ee17887c91329104e20984191a51150633386470647150419150778f1e3e1a836c65120d9038e071854ea0eb134c696507389b62042783c479090a2b0a75ecebd1e0d4196139865d0ef5418e2e483c2a0c3364c2698d448ebf033c16746dd8ebe1b72071c71b01c506fe11e81be9ea3195c7a8505f8cde45e48b547e7a3fe1f9a37ec1710dfa13aa6bcd05f1af11e76083879ca0bf134469d505d84c2499a56fcadf09a22b1a82bc5d70f2d35062698d40a0ab09cc829c107051d413e35c83d30f1a0e42825c74d0951412626784d315891e5e3cb8afd8a4e168a421c5e115f908a60f0884304514116087808b03053f7e2698fdea063134c8184fad89a63eb2821c1e12419025604a860e81cf0984073502fa05e0c5281dc3172073390c147503789a62d7a819c7c5245940c62678d2a904319544104d39815a13fa697cd2f1a7112462488ce6a05f1b2c3b6502d8846191a815c5d71f0140a61c6833d077940962eb8994a0431964677501f84c2182a80cc1070525402e2eb82611f013fb67bf8efd23ad3fa60e386b90e5a48227f3c5d70c113f667ec8d5c9ec31214244848d14293c0e781867097df13442698bee9e9b3d347b047798b9a022c3bc4fe38a5a17842d14fdf899e336a7ecc487091634227ebcc0309062f427dfc5d706111b36366843a9f6f09cc32b82a29f6b3ed464c467b8cf62d4c5c1848316c519ee7db867b091e2d0a7dbcb4909122d627dac48f19053ece5eb8489178d3e9626984d1195d35765228a1f090628b2424cfa516e2133c5ab48218a5a175479847d3800a2122361c7d3112511de6ae86c3104211da7d6c4cf1a6135767d98fad1ab93ece68f8d3d08fa33727d6c473091233aa7d4ccdd09a233da7d2cb7116b124e626984cf1271357668484711ab93e8e139802888ef34a423b8ce6947b28f42688a2c9f4314f42ad4f9f9c5e134c3634f9d8a5a17542d140af892611e42478a10814b029405781c0945f28bc240849519d528be50a847d145d3e6632b865517653e5682e88849f27060c06881c09c3f387c1e04f8d84c20c527c3c5d726110d5e1ab91c69f0b499c34e4f8389be4c227c0cf0125793dfe2ed86089efb08743054f7b89be1a6a421c8430e6d3dde2eb85a10c3a1a727bacf751a5f134c2678d2e9eeb35dc69c4f7383c23b5e3288ed6919309840f088c89daf3b5c95e4f71825a11aa7b7d1790cdd3db613c828e9ed714b47984f698cce191a7b3c2f11bba141418b926523853d962f08e5d23fa3cda7b1cbd5099e2f5a364c6c90ce13c36786922c9a2b345464b4f619a66133c69e4f5f9a56133c69a46fb8df639726aac4111aa935de26884d31aed3d762878e5c9eb3178432c869a9ea309cc96a4f4d89a613446bd4f3f88064bd25b8c4d109a62dc23cec48b0f393cc61ac847d1e6219ca79dc7130ff93cc640287210acd3cb60f08f298a4a3c868f28e6c9deb0784778c5250ca645ea774c2730cc21b1276cc52d0bc21ef276bc7ff0e8e0a34312917a9d8b478414946e98a4e1ba2753c4d319853a2e2698d9c9c5b0784716916c91df09cc47786729d0f134c65d4e838cd604ac8fa4e81880e14822a8c1e10a4a09cc75e85509cf7194c3384e7983c239b6139828c9cd707841494e5d8a5a17842d04e5187d21482725c15d11d1391e2f08f368f93) (ReplayFast.packedGroup 6 0x182490a854c9d83319c17c8bfa9c5f07f44654dff8e4220621d2c3a5098d36f6305819105fe25ca65dc77f250e26224bbc1df23bd25ce06783cb23d125be39192dc915322a42d047b98cba1ee21f8c23f07e125b665d84d31935258e32e915d238524ee02a92f886430f3c197835e83ab085410881d50b6d0c76190831d0d2d24e629c85b8921324243b4492b8196019a46cc59725ea3e52429c65523a5010e021815b0086048e09188529027165c42e41238cda12aa021c8d9017202d427f829100ba214c3288043238e1ff48b8926d09b608849459159221a432c81f89390496112447780d9031a04e409181cf1025010e021885291b3009c00d81550229116694884588c9f4adc250c75908df1da46aa44598522193c237848508b2010c48082910c9e11bc242846d0cd63c2426a90e5117511be22c88d90c9e11bc250896109aa19ac46888f70b5a49946aa464f8c9e214a250c9610cd6199c2508f0891b34a4448e464f88b2193c3cfc93b0521193e148864f0ce620243a6831709a623643cf88bb0cd60bb446e479f92561e7a46cc29109a6193c33988090e9a236418b495784f63b023cfc79f05720a4492889570c9e19cc3fe91710b5907c60f8856891b30ba446c49578522116449dc4d312011e7e22c928e8d870f5c0e2879e88b3214c22c80430d8524e602e910d053e432a484c75911851b0e05c8459016a13fc361829110a6242433482b70cda0174013801b022a12ac88690cb1fd64564845813911de2162484c4d3117641b417c88d8918709d416a46c38d860a4442984590c9e24ac89282750366230c249890923a124ae26d82909213041c49b48f18a0e1822477c56303d9238e3fa8751054d214e94888529187136c427489d8eb20b4a22cc29108b206cc92b44598522227422c8f0909aa199c327862b035a04dc24986730ffa49cc19291710d2e134c4a0889f1eb24b0a44ec66510a70a442a5c4d312a11166333866b0cca1164250c98f11622544013801b1bca12844308115020e234405b80b511ee0c3c27282f90e8a413483591710ac63cda22cc6c3052219ac928864f08da0a4433987ff0eb2199c429854b12720b7c22c862b035a23a40ae92b711e21aac6de485388da19cc3ff8747000a250449784a120aa21622a5c4c50bb646c446c44c589a60a4602e8e2f12ee0a444ab854b12de238c4b98909113a23bc33588c304e6176c95e80050f1e1ffc49584d50e8e13144299053127524264b182bf1211258e717897711c625cc2a5896f0ca619c43fe9171056219e446148ef9c5e25dc47189730a9625bc32986710ffa45c4148895700ba24ec477846b09aa227a477c29112ae1084268896291c700142cb892a8d9f3bf43384291852225bc2a5c0050b0e24aa148c291118638bc4bb8655000a19c449587fd0b2225b429282b1113a24ec20888e308a309d43624291852238bc4bb86550242214c16180050ce2227449587ff04e616443a3896d051e017c21c893a85230014148846d0d9e38bc4bb86550cde1ffc40287fd0f8a1b2c3d188ef127610441aa845107aa152c49585970b0e16444b9896f12da158c4c48609007a18f22a5c005125611b4717897700ba0ae416183870b22230c44e8f891f2225b42a58f5091df38bc148843d095520b601e8f4b1bfd0a6e1e4863c852338bc4bb805d052242fc21e8042852338bc4bb843d00860a44161889d0572230c13982c7121238bc09b800512561b3c4bb8655105a01747cb88ef22a20bbc2c38b1312de032c1ae824485231b3c717897710a6120402e8853016a029c0e0831f06220afc15a90b1113a230c856829b04960a4481e810712751e661ea85fa852303ec0be8141201e1c143cc82908d9f4bac71789770caa10f415c82c31186227413982a70d9e20240218672a5d701747178977087a214c24084ab21453b6e76d80669c5f166471752e784f60ba415152dd95fa4a8e0fe8230a53b033c0df446f887a010c4a8846f12ed01f632c807ca45316fc94e4e11811a38423f8c5c3245112be06284ae848b01649514203848a1fc20bcc20302f149762b18f4724ba07e23cfc5630f3e00527a1c06d1e854aae06a92aaa5b717448c052d99cae19c281cd0391aa94b5626c91c2a58302ec05e85fea5770bb47c250bb80e601e41e04fdf80ea01e42664fa99fbe3ea240fc287103d14f613a82ed244503e631b863901f10a1629e828503ad3ed632890ba93a30bb44e844f3898e1334279819f01813ece7d98fb4a56b064c3aa52b3809e0452816c66b20592516176894523bd4ac61008eb2844b080411252a982ee4a8627688e8a46f48dc2d1529f843a0c5294ec5ef0b714a6610e88caa50b134c579524b80f2492a93fc1fd1d6549f617882ed14e149e617682d4a4ef4a7c03452719542134c553526f87ba13fa2d4c2010b5143fe0b690fea4cf0804169525f833604ba927c19b01e604b2925c337006d47fe8ff8c330912310a8ffc48523fd491e06c8124a48b12144f55241a5c201a27d9cfb3091e458a911c749051912fe3ac87f5097e0b5285dc65b2175483e9428f088c07095430152058cba3a826aac2ed062d0e761ce83bc8827104c6aa8d328f7339b43dc8ea0a40305ac264516397862f1c2428bd0a0df458c837515f840225aa6aed15f1ab93a9e1768b9a945f3a9c651424781b6)) (q (ReplayFast.packedGroup 6 0xc74800532386e60dd4801850d20094c6e8b981f8a61707cc8b992e2a5a305449685303834604ba731d20700b63fe4067803d00ce1b4c90b921d1fea08fc0e28fe503e6402414c83e507c6401c8008f410642063c0c5843d1fde398c7f8528f9dc63d5c903803d24a5499600981f2a4a70334033520786e63d5a8a5c21d04d11e4602c86f10f2207d400b8396876701bc8a5400383f21e2c90e8003076547d62b183d724c248cc1b09145802e00527f2c0cf049a0dcc2aa431d87523ff2185c30b1ff606247f881b902e50c2e0c28df51be60c741854fd982a63d5c1ba90049fab05240798ff1031247bc7fd4f618ac60ca41eb83668fc31a6480345719d32230a235c7e108d515be2b8856e9447288c7ea83732289288e1b5836f1fc912462488fd91ec212542478a229a6b12342498d34a367172c3d647b58f6a332a8bdd17b17720be4611517b85e20bb45d250e1a51e0bc41768ba6a0ff49f453982f9151126ae5db82f91841121e4d58486a07b108473f43f78e1a0fda278c4f11e8940e603e8db68dcb1b941fb49d193a2274a810cb0f14fa07845fd500f85da0bc45d14ea785e23a9a774c65b20413b263a691c09d4345b48d991669a7b033c8924d29a4ca16b2510c2752071254e1e7920685b71aac16d494f9ede48b24a4c3c3077e0cf41c68ec88fa301dc03c8bf48f5b0b8411847ab85da41fc6aa47998c9219345cb93031aa11dd61b98e968ec715cc2cd44f186e63cba24bc0cd01963bca0e6c1c5039a0a3223bc1c503ed0cc632b92531cd909de312828c80fb10d423b846d0c92193403e89bf16aa2d8c24a8b430b2e161c5b0833116b901f623b864b0d261924348807d144a28b47b992cb134901f603e813f092619243258d4500fa140c23b86930d22370c0f092cb090d01f6236849700fa11dc3248d3d1446192c69a8f7304ee403a24bd30b126d01f623b807d092e192451692bd10121d340dd89ff1aaa27aa24bc4770c9204ec09f84f11b76125c15a82ab23ea374a278c13f027611dc07d84950ca24af43fe874f0ec606ec2788ea119051d8e3258cdf1ee6023455944f18d26060c6dd8db302b2371c6e18dcf1ba64b0c19944978c92193481e407d88ee11b4324859700fa28845168a2b0b0e289c198d325257901f603e864b1a42192469484771ee6438413bc6930d224b2a03ec5870276165c1b4827700fa194495e87fd0e9e0cc45ed8ea122f50cc695e87fd22e2192c1988d4317b219e40dd8c9a86634af408180fd08da14949928949129a1dd203ec10301fa192c32489531a8a354424b8d4b17c2253c3d583310d6207740f7807c8663149432c85db0fa215343e187131dd20cc42b342778b2e19242c3810301fa0da432584f112a635146a884971a96253c2ed87ad0ec6196429282770d6a1f442a682b50f861f3465191710e261d348d48317113e159c3cc85688fa3149432c8329065a185c3e887c50fea0a2c4c442778c92192c6a28277263513c623685870b2e192c3158631257a1ff48b884f11a7e4c8c6a144f188da4c342cb85870d261a447b984f1159608c40fe8c4712ca45ee0dd8c9c8eeb4af43ff87c50ffa19442a6917b05160774362832d0ee913c695e9325159e4af43fe91710c5e18ac348863108c21354278878f1eb2174c6a685b9041a3952992c7fd22e218ac3189323913e135423051f9a3f215324b1c1e1253511de4b18476a643071498fc23f010111de236862b0c9218c40a78467036a11da98ec14f1b754c6e0ee929aa63310d469a5301879618f268fc5251dd1258e236862b0c62258c0a7846692c710d40da89630c924c0468f8d290b0e348c73d87fd22e2141444f4d1f886a347a98bd3171e2a0dd46eb531786da0dec6ed4963836a11b431586490c62165c23b896308cd4b6632b92d892c719244b181b31985258e318864908ee18ac236846109aa04ac7d9811706221924661864d0cf609cc4b153159a8a1bdc6c9530f89124c3a989cd030dee337a988c759256d4c3e2478d34949b273c0f08a4c948712142468a4292c70bc44b1530d81f61a4c8ec530b8c5618c402e8466a60b12345185303820e2962529ca53020e2e42980c6491ab635c20a5c0cf02954bfe33482aea5f309d410082d8a5e714fc2dc4f038a5a175478152a3a546459a40fc81f006d4bc65558ccd040230920f3c0cb047a071c01e821d04ce1cfc0f35257a4ae4b7a976c6830d2d4bae91884891edd4b9617c827b05a54b762eb85a28bff0f942ff52298a7e48a2961c71f252a059a955c40707794a4e2f78e26a52301dc12992aaa51f309417c8bba8aab0f5c2aa528b818a019a8e2d16705d24712939c7530ee60a943138452a4cb499490f46cf83461402307c6cf0c1d17fe12a85fe824b0384092526d81c2059292fcf550421495e9728266a4a3092c3b05215865e0f3c1b051e9807201928e8c38d098d460e13d82d4a2bb068c099414b8486052a892c1c7043a0b3a872c06f047a08748f450d785ca171468950cb8346460a7c9c1951f2542c6079925e80230044845c0170f2124e62e08938a0d7015c02c82a68633172c18c504da4921ae420d9246a07f032c9498066a07b06ec16647ef8d061fba4d5d00f135612144d2448795a22bcc24389b4a01f124c2468ac69f23438486b47b189d6059490d87b09f131a042e187e49dfb) (q (ReplayFast.packedGroup 6 0x4c7f7818f1ffe112c38880310022158c80480f700de01c47fb900104a603e62da821881ef004c7f78711031e3ffc22580d7017a1aec14c80f6802338e4008836681270f24771401580263fbc7fa8015053e3fec14c8ff90126053200acff901263ffc013802d017a03e47fc9327002a40240098fef030e01b47ff871101ae1aec21e844b0886401c802816987ca16ba07cc3c50792422a049d327002a40247fa801302ba03e47f781871ffe1c4406b80bd017e09541298ffb1fee0b44049822d02d20f541e484b3200e400c28092a7084a4a0a00ac09d1ffe0f5c7fa856300263fbc0c3806d00ae1c4440d86f124061e0c11780151eae005c00383670242478a117cfff07ae004c7f781870e2201b47fa85630f1508b60098fef00da061c06b871100ae484a0a6c0bd061d03de14f8ffb04aa0c1207ac92b000e07ca049c70f2466072c032c29f03e5004e7ff8013012640247fa806504a63fdc7fc82551ff61bbc14c80f31fe20b449938ff3045e087493e912480cb004c04990091fea01640798ff104aa3fec1298ff705a2072c7fc932700ca02fc036871101ae00cc38f923324f6486c934820902d20f3c2ce80f48127024c7fc40f589664a5c80040939fea4c9c049900707b23d5c032805901e63fc4036871124d2498440d9203017a3ffc2b180150f16005c003829906ce478c21e81370265024e8cf93271eae019402c80f31fe201b43889269017a3ffc2b191f50f160dd414c90051fb21fe2032c013017e02ac0798ff101ee1c44013802d0126062c0c490071ff6313c8048f571ff23fd47ff85551fca0dd41b79003200a3ff422d83a9099a1b3a009cfff002640240168027017a01940608ff50e22030c77192070aaa3d5a009c02d004e02f403280c10186004c7fd8ff500b203cc7f8806d01ee03d43888df51be60a842ce82ab200208b40a6932b0c8e16cc1878ff70532072c377871f246649ec99492690412057c997414d817a004c0a68ffa845b37cc6fa80bd01ea03dc0098ffb05420aac800855d045a3ffa155c5b1029a191a150c06500263fec07b80f51bea37cc2b78602845b00b401380bd00ca03040618ff50e220f3c771920707063d5a0a6c2ad061d01967ff82a120063fd404e80651fee0f1402c80f31fe201b4388822d20120f941f190072002062c260814c845b072c1e280f31fe21c4400a85630e4e0ecc3c1818b045a401c19783e120010a8604e80651fee0f1405680131ff63fd40798ff10e2200b426e83dd1ffe4024803856303160eca04ecf5701963fe2032c0131ff601941558fd480cb0f147fa805901e63fc40368711103649a4378920324c207d40329009013a0f6c7ff90030ac64514116c7851ead02760798ff11fea00c410c9001078a01b438880590de207d42ce8fff065e0e4a032c3c500620f941f18fff200e4004260832f1ec1004e7fa805901e63fc4036871101ae00c40c480650fc247dc9178013078a0f941f186f11ffe401c80081f5098217e419782d105420e5a009d1f7245e01943f080f31fe206247fa806d01ee03d43888031017a37d46f980130aba3ffc1168ff7043202742ce85b5200e40041ea84c10f2108b60c4871101ae00cc0e582d1076644d40b483cf0e3e12cc800927b252e1674104409d843216cc2da8647099a117a009c02d004e02f406091f7245e01943f080f31fe206247fa80d7006600c4995822d013a4004996821923323fdc2598012813b01941168fff0fc203cc7f8806d0e2206247fa805901ea03dc0168027017a030499586f103ea47dc91780d700620cbc04e82191fee0b4425e8168813b016405e8df51be616741cb84b308be191c2d9809c88bf117c280422d80ca1f840798ff100da1c440c48ff500b200cc07b802d004e02f4060932b0de207d48fb922f01ae00c4803822d200213042fc82d11fee0864997c59d072e0cbc7ff422d9fe208b4996c0590b3a16d404ec09d1fed4cae7ff83c92006102430051f780ca1f840798ff103123fd402c806d0e2205c48fb83c91ffd47de03280f31fe2062403687111fea01643f08171005a009c05e83c521173b8c06047e1804e00b405e80c3032603041ef900280cb009c01680bd2012019406181930182400c1ee87e08543167410c8ff680cb40240798ff103123fd402c806d0e22467c934926100ca10f47ff856321160d9a032c7e1233e3ffc7fa856300b203cc7f8806d0e220624934922524c20a848ae81371fb201947ab42a19fea158c0798ff100da1c440c482a0a33f0f5c7ff4f619ec20e5a3c3c5c31c4d1c467fa8701847e3fe2135c7110e4d065e1e6824f24d1064e0668f56817b02f47ff406580ca00241b040bd84d602f480183c91fea064c0cc81971eae3fc48038ffb019a112c3c346ed853e0cca05ecf57017a065c7fd40bd817a09ae0ca8fee817b02f405486ed233e47dc804838904d51bb67fa829f0dda1c049018ff5053e0ccc7f9532781963d5a376c19503263fbc3768ff0876b0ed47fe51f7832a3bba8cfc199032e401c34c8ffa846b0e2411a41fb819a24ea009c2d102d100360c68057053e003493486bb2466004c0fd400d801a003c8fb423b8c0e033c11d82511fea3fdc7f99135233e452a992c53f1dbd479607a91e4a2e745cc0335257825a3fba3eac23d043a1f5492b4f618b3a08627a3cf471ec2) (ReplayFast.packedGroup 6 0xc2e0388952860b08047ce42d18b46462416941359cce04d2156cfd717650aae2e19306855300d4108821704a604a2150c5470139095e2e48eaa84ab1a0476642519cda46ec4ca42458be617c211dc67502821c1c4034235a05e182a117c401078508b60cf875484130d642b6420594460de47ee42038a7e14e42cd41cb9572133c55b41a18a4a3bf20c9c15d05a213341c68f6482d30b84141810d052d053e1d3828c829b175430441358b9e156a093c5d3127103de97292b7040e08140b240f5867a0e3470840d785f209ec090848122a1035695b82f902ba3a5483640c384024b9205ec33d1e7d027e2938f50813b0e846e640998ba24642049c459241d005e1e581910ec1004e12a8f34801f0b7c739400d93a20bc417c89e680073fd4380800d1ffe024c001400d9fea004c18f8f57017a3fcc0e28003018602ac00980170da648740f98299001e3fe43ea8ff7010200347f780991c9a09140c38ff0801f3fcc0e280170da648740f980130006030c7ab8055026a1d8418f806f00da003c7fb8ff1024e07ca04cc00d1fde000c0618f5700de01b404c8ff71fe2049c8ed4017802e3fca009cff3001a3fbc7fd80031fea0a7c199921d0da6004a00bc00300274a3c7ff400d9ffe3fe47fa823f002610f404f86d3242e487404e800d02d2020400b8362801b004c21e809f0da6485c04e8ff91fea08fc90e800d20060f241af801703e60a640a4409d813e1b4c7fa8013087a3d5c1b98375200640140b4845b013a401a04fcf570006030c00680bd013e04b409b8fd925c5027e7ab8ff91fea004c21e80030532027c803845b200a0dd406a8ff2813f08fc7ab800307aa3b8c90380f701ea00246f08726813b0f5490b80031eae0d941b98ee28027003405e80128007000c7ff4011807e0de49294003801a02f4001809f01ae004421e8013829e04ba001cff5013a400c0b48ff9047e3d5c993800d017a0e0c1ba900500260a640018fef02a204b2001c003002605347fd8f571ff23fd411f809d200605a4993838306ea401405e818f200e4c8c0ad92fa826b0a6400680bd026e047492b4013800602748018f571ff24c9c7fa823f02d2004c804838306de3ff409a819324ba3b720c9c137001a02f421e811f032504d67fa809d200605a47ab8ff9047e07e490e86d30e4e1e0c001932707060dd4802800d017a018c0048367087a04d47f7818f200e0f742d7413582a204ba001cff5013a400c0b48ff9047e3d5c993800d017a035c008843d026a04bc14c8137000505a62b18168802300441e781a12001004604e90031ff23fd411f9327002205a20d0c09d20063d5c0d0836f0639068604e90031ff23fd411f8f57264e15540b440d7813a400c06b81698026402206bcf571ff23fd47f7809d200608fc99380bd0aaa0f5c0088375087a112c80290070a1a49ba04ecff91fea08fc7ab9327017a3f9406b8373079240241c1855d013a3fdc03b8253018201747f78169034201c441390010b2e0eba0d0c0550ec249a449d8f250da648cc00392e3024207ca0b4c18d045a3fea04ecff51eae3fe411f83c9264e0dcc1c1855d1fca402406b800d039605a47fd8255040608b47f781a100ea01e47f8900103160cbc80392d10c0602742ce872d0f1a08240af8396845b37d46f98187031e3fc480387fb0c2618440bb869684073fd40e5806f07923d5c1b98ff9047e4c9c02a800d017a1d849348f250da648cc21e92e303e604dc090819282d33fd40e5806f07923d5c1b98ff9047e4c9c02a800d017a05a43b092691e4a1b4c919843d25c607cc09b829f032704bc7f7416987923d5c1b98ff91fea08fc993800d017a06347f7814d03e61c9c90e86d312564b8c0048137025e10f46f0414d831a3fbc14c8fd481f308f48a540f786e6494a076c6ff0db103a623b803d22e5035e7ff8ff31cc63d5a06ac03d0186019a04ec23f264e003405e922524664b8c07a81371dde0a64096402d8a72156a009c0131ff100560a9812f025a115c22e82a8802702748029327002600b47fb86d3002a3fd204ec0d50c2a0f7c11a402d9eae00b4033803d1fe500b61ba8ffe802b003405e921d0dde0a640a48fef053e3fec12a831f0405004e7ab80d50c2a0f7c05e8df300ee094c94880e9000a3fbc7ff8015200a3bbc22192e304ae004a00ac3890759004e1909001075e15741d483b4801b3ffc00a8ff1001a0f541e783c9200e400480184c323090036013802d017a03dc803800d013a40241f280c11dc6003404e900901f203dc803814d02d23fd47ff80131fde015c38892071eae3fe479280d70f021e0c90186db01ea047497140d79ffe3fd4903802d004e027480480f7200e3fe47ab83f10aba004c7f7871100ae05a4006814d01f23c940c68ffb0ff6184405e83e501820c841859000813b3fe47ff8ff501ee401c0068027005a03b47ab8fe5200500360b48ff51ffe004c7f78711013a035c8048563001a3fec1288ff91fee08ec89a90030e4e1e0c7a340d782d23fd40098fef0e22035c12a82531ff63fdc0c6829f0e4905a67ff80131fde110c802843d1fea03dc80380151fe2009c01681691eae40240c980ed20063f947fc41938a2202fc0b684f8829b009c01680bd0186064c06083dd200503de7fa80f71ff103e6018806f00e23fdc07c90008023158c00840f7a64e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2c1f48f7e8f3f01743cf90a29cab42a4049c093008500ae15c802a898b194c739402b800a131401582cb126900ae2628e55005613142c68005125a3dcc05cce4110d100ae00284c50172029c015801b05861c0c731892d06a63dcc43492f5036a1032739c5d5086d398e00284c5116e02dc49986570af619c449787fd1cb745c433c4e5585861c0a463cf0f12f5131616584c512a2395446386570ce24afc05b4e55898a39042cb908910d939362e792a29c830b94713c08d0ba208e2463c1b524a92316462805f118d24762398e5a922f0ba418b490b81962c4a482c29f1df113160da84c49203127c251804291fb14941ac854d12e2185a412c40105211e7e2b190be83f70aac3208e7e816f1e7c48b88fd016e241424c8e26816f240448b8e41123a194433987fd22e223f472a88fd1216240448b8e41123a209472684e709d2181400280b9016e01742ae85db12421804731844b214a3e6c1c38389049642e40fd90c89cc700148838fe104960e1c1c4914322ae07ee01f81fa9217240448b8605017202dc02e8e63121615742ed860122b6112c866490b9216161c47e4e639202245c720891d0ca219cc3fe917111fa395644f8e4c92032404720891c9203245c2368e27120a11cc4804e4d8b0e242a720c59911f9389e47e805d1e12416c26a8e270b322472713c39912aa242a1ccc3991c55245e71389169c730cf421d4e278b2e23f2704c5b70b7a094c92f4dff83221bf26bac5d907da1822569cf0715a611cc56343cd8d1614820a5c3cd0295252e6cf894b1a7534de6ba84d11a6d37d667f84d119c937ce78b8ce69bc3454c303912299ef0be4614481fa05a207a674c6830c8e109e2148427006d08be2e8822e972b06642904b938a7227464e885f0971b19c43ff87d9086e08742d14b878ca6175473d8b7f1de210dc40291250d96033c3044b7f8ca63c0a5bbc653086d2dae02387b696bf20bc6cd4b4f88e643e228ec0770a391efe03687be967b475c7208f9c856f0abc15b9302965312242428ab889df108423243a3874613ba4f2cb29167a279423989d8967b11d42468bec9653275c5e9848117c113be27784ca960b0e843c3490982ba2422535c5d3055513e627c8316946f1884931490992120c5a09ecf79027a40d2511c2ed11030c5c44092bc93a317dc71349cb85e20bb4582495d85d2460a4a9c275241924ee11e87b6870b0e1482d490d85da41b2455c2ed1185229e17c822091470be48e146138cb2184a032c24b00c9209e2e68e7c8ff70f3c97447f98b924aaa3f3c68121ad1f8606291e88fab00e494547c78b9638923d7c6a50f5d1ea62df92928f4b19547984791818e3aba2d8c5b1146d136e67484db19ed04960c381248f17492491992651c11063602b818d103508161028a2306ea0dc41b68fd2840b08143c5837b06ee3f6a3c5d13d06fa3f3a102c205227d0d362e68401069a0ef2380c6a91d01115e6aa888108ad1bfe0bd83be8dbf0ba4346423b824208ea308c2f912410e662e9878e8417082c81b8b7e8417082c2888399172a06ec59e84d50dfe2e4c2c2858f0b320aec5c68b87169e47bc047890d234a176c308837122751a3613d9192886f3c043384399841613544088b2905da1e2a1a4c5db0611082e36f86a5172a1ab459e86ff17260d241058b4f0732125421b826114d61a3c34692ca8733272c36f86a5172a1ab459e92bd10121d3415c890d062d082e200820a86931bfc5c986df0d4a2e543568b3d257a20243a683490c0e470459443498d4a2e543568b3d0f4a0c22105c6df0d5a2cf43528b950dfe2e4c1058a6b04c24af45948ec91011082e97a86df0d1a229c455834f06922d7c2688b77232243fc1cc80371caa082c17e46df8f161c0436f8b5f03762cf43c887a585da2ca23c8c6ff17261e442e887a48f231bfc5c987910c9246043d2c0e714d51e4634190868f1706ec59e4701972a194438086708b6b176c32c85b48dbf06d436f4711823e046c90846df87d214844e5846d0dbe2dac24d871117291b7e0dd8b3d0f162e5432486df14d61bfc5c981bb167a2ca41768f8d0ece45c4889858517191b7e2e891810d061b7c26f8b768f171c048b747818c964ab237fc5950dfe2e52392c453028a1c243d446ff8dfe1aa4740846d0e2306ec59e91c70e0320243a68d5516511bfe2ca8b950dfe2d7c2398b6b09da421a37fc595172a471c3ff87c50b1a165c2c08b87169e2e34292854d06862d7a102c20522a51b3e1a9804d077d1aee35d8daf0bc236c235dc5d70bb636b2309c52d0bc215a2279c4f30746030427ac4f524011846292889f1bfe185a2fcc5d7114648b22f8c5bd0b6e094c30045b58fce18220d0c5db034116c62d8847d21c516c62d88481091a33622d8ca0f08e628422d7c04f06a515b629b8f688ab714141768a8a8a0b1f243bf45018f4a1f0a27cd1bd054513762ed8f80805b170401644c384f61fd223bc8110a0a48fa13bc1e10f8a1d1c13b854e88bf148c30e91fb0b71117604e86411d3911668e38425884a202222bc493238d10963a68d5487c346b48e343dba36a1f6a1e2c625216d0ed61768220876711a44ae43ad88b642c21d3cc4d09a631b21cbcd5109a6367a1c1c3091bc90d9622d915c86c709d48694023809e008c1a9432382260434191431d809e1f1a187c5d715f9) (ReplayFast.packedGroup 6 0x11b4002818f0896256c49b86530ce61ffc3fe87290e9e03c40838897056222fc97388dc81e3134427587b324c236d41af8415087503a628191011f5604e4828817d2036037601c863c812f115404b83c9079614448824097a2020f54288910a80bb0254008846d01ba194c33988070e0e017404b8f8b213e00ac00280b5014e05040e086b70076140c14d90a081bb017404b8f8b213e0044236802b000a02d40538123100e070435b87070a0642840a083c9007618f204bc0f1012e0284074804301ba02dc04a801108da001409188070e0e050401d80670da648740fc902311cd048e021809501720044236802b016a029c069895b09320702078c02b016a029c0e080dd01d2010c05b80950172004423680050932256c4a080d30caa1ff43d1835507e22c4a074c0dd012a02e4021801108da00ac05a80a7028a1c240e088090932034c4ad40dd812a004423686530ce6201c383802b000a02d4053805d0282051401d80dd03821adc288850306c1037600880b50056029c04a846d0ca619cc4038707028a050401d85610382144435b87fd0ffe02e4002805d00a60e1c07490c7216a0f5419490ab047e24ac06586d3242e1efc6da9091088a05d40e787f5201a037403586b081d302d401580a7012a004423686530ce6201c3838145028200ec0e08503000a0a6a04ac02b016a029c0e080110172010c0788095005621840748951020a03fc08388b1056223443308833000a02d402e80530932258420881210246427c7c5835b0d6e42840668edb0a6209f447141238022010c05c80f1012a00ac430895101d2041c45882b111a212644b081210822140c082866108da001405a805d02461c9435b851106c342f498090c08247004402180b901e20254015886112a203a408388b1056223440f781210822041407f8661106611b4002805d00a60d6c2b086b50daa048c929892b071242aa091c2b111a2051438284c311ed025605c8095002103c604a898e81d302e4008846d005602dc05a80e905221264251886112a2258420886b701e2234409081410e0a1c1c394876f08760cf446c831a81e3004407482910a2202d401586b701721264251896112a22184236802700360ac408a88b101e21c140a081470236048c828844b20b1048e4198005024641f40668833000a16441c3898320e241041a0882c82470d6c2259069019620b482340f18e8e139447b40e98172004428180e9093e152a074c02b0246004205cc0b9058a193400882e301d200ac0d68257096103a60088005008624bc05c82c5126a11b405b82b1116e45b43fe91710cf224ca05cc005002219fc01582cd00ba1b1c25884ad09a219ac49484ed2455010e0028043023d025616289008087001404a85d90aba16041c180430ba6175c715853f0b0e24c2021c587008502562c38011087a19b401584ac808719b400280f1016d004600280b7008602541c180e9125e047c00883e906c2249432a860f04c202e21b0c0050732047a074c0b7000a010c04a8383005616642c38859131e00441f4836112b619548b784810c1e2014403825d04ca1b2c397860901d2142c38140e980ba03a47ee844b1f2d03a602e8785220642fc874812101d11e1602e85550896428a381cfeb221a15548ac450b87d21354285882486c33c2426a8361016d0e0e49985871315047e2c28587126900460028043023e00441c183990bb3161c492439980ba3c2482d84d507310e0e05b895b1e1213541b0c81105da239a08fc57b0b2224ba008c0b70cda0014008811f01e303c41c1411f80220e2c19e85870caa19c440286cb0ffe1f14021802b000a017442c887b12f6231c240854d0c1618242958529019e0d847ee8faf1f2e0f2408f92f686c30174029803d24a63b6c369811b242e1e1485f40118022195433888090e9a010c01585d306c20e2c19e858710b212044678de10ba602dc33887ff0eb21f14021800500ba014c2c3887b12f621e446389870a9a171429186250a5614a42dc88e70d8607f416c8faf2146242c070803d1db50d863368095005600143e9859b1bb214fc2b9866911ae035c45b40118caa19c43ff87c5008600ac002879f0fa624b4240916b1e1a1c0c2ec8de106520d8436187831f5e442436d80108e0719c4404874d119e1c0a3cfc38b067a3c342c3897a8e0719c43ff87d9000a24b44348f0d01ea42ba04ac043000a16042cb892e80871e7c02180b70e06204c4c185970a4a265c72088851f2a0252409c5990e05025646780950ed20fa43e28e7107151c0e3cf8043000a379449682c505761c0c45b82732536078405c479f808616442c78de48087010c409879f10ee0014329867110121d3446780b892ff164442a48778b22194c02188130f3e19c4404874d119e390443b48cf895202da409c043000a165c2c6892c8f3f0014499859112fd010e731881300861e7c72a80b71cf6010c15888cf0ffa45c44ca4e7385d24a7c8b34e55856202dc73d87fd22e200142cb8995116d010e73d88070e5e423c0028e5512661c0c7b9886925ea0fa420382910086124c28584d51e111e7e73d8e6310261ff48b8802b016a029c84782b10f3e4a941c5479f816e001445b86c7091a1e7c09089251e1213542d648138056204c3e94e639cf6201436587ff0f8a14942a4866d0aba18142a6833d0b36)) (q (ReplayFast.packedGroup 6 0x5740fe81f909910b068e387ff0ffa1d648b886b717860be495b91c302ba13544748cd901ae0b0450746b7a38e1ffc3ac84d30d620be495b92e50f4205740fe81bb08ba3412358c1bb178d18466878bc905f218443d091dd1a1634342e98b048bfb158408f84f30bfa2f3c77c8c908bfb471c3d091dd12421ffc3fe88090ba61d643a7874d0ca217f42fb92e521324b9c130877c8bef2f345828bca8ac3047c6168c3b0bee134c61985610c7b06ec279460f8bae25ba2fecc8d160a323a2fbc48d23fe17660da89e88ac31e848ee89211872174c5828c36823f37cc08f85410229152e5e1848d13a9045628e811505f2195c33787ff0eb2460c2a58cdb096e187a2a5c27b0cae19bc3ff875905a607f43fe91712362174c2688cff0d0a229467d932519f9045608a8c2c8a8306ec0a0411f823e0b0c7208df3257a20243a6851d0a8213442468a12823f37cc33a88090e9a390428e854109a233fc643811f186115066728c83156614c613090988a3b2f0c2688bc48a1717d42fb80c089e73a9c5d78ea705f2306210bcf55042d12f61008afc893f1b7c8b38ab5040233c2234c4bd1c7511563e1871715f9006600c8390888b080471d442784ea410a20ad2b503050fee0f08362835b20243a687ff0eb230cc6838c89035a2f1a0b0cc351a22322c0b08bc887e3344464592d917910016002851c8767001467443a5800a207a1ccc00509e50e2600283b2826b001409a4383800a1502191c005064509160028244802700140094361800a399a1afc00525210d6e00289908653001492542db800a43c2143c005050d0b1e0028c4e818300140604037800a00da14dc58514310a468dc8e78851717f4304427d89a6341a11dc1fd05f907e622e840f1a32149c26141cf885e130a0d6c2e922ce0c540fe826105fa2ae20b0c2e925b1057e2698c32828f1d2c38d8988828306cc248412f8dee340a093c2df1f11048e1f4838d1c69047e17486570ce21ffc40487590e9a459c18a81fd04c20bf455b411589a230c2081c15f02c24842078c6cf234d03a63f4901e8173001421383a5006d02de32380b5800a11a2053c1fd024d025e2e1917f1cfd02562e28696802347940974005800a0b2400840938a5a1ef202ec3290d85010e240823a8023010c002805d071200440dd84b080bb017400281bb0125010e02e8043014e224a021c0950086025c00282b5117602d42368005058e20ec08391f3116902d61c5833d0b22161c46240a7800a134c0dd8290812f025402180970b22161c1c5833d0cae19c43ff87470f8a09cc0028e41058e029c73c92cf10f1029e05a893c812f010c04a80970cae19c43ff846d0e8e0e1c053893d1cf2390443640a78cae19c43ff85870b2e1d1c139800525ea0b1c05380b5a0a62152053c657000a0c4473c888310f220d408384d123a621d45c391a710f9025602e80971306025472092d2812f164402140958086017400282b511a20da408f898f1e5222c202ec2bf0009010e7cf81bb000900ae08391d2804f04740c891508037172416d401183660016015801108da010c05c8095000a216432986730ffe1f1400d884f004e2134208805d1072025c3fa828b131225fa04bc02b000a010c42c80b90a4a25fa02ec00500560254008846d016e010c42c86530ce620243a682b11076245c41f402780560014426802705c61934002802b0036213c04a801108da02dc02188590ca619cc40286cb0ffe1ca433680b9035a104426884ab0876214419e840125ea469c12b883510b62174029c5d5203d009e002802b0036213c04a801108da20e4429883e803700ac00280b90022126492c4005802211b402180950172029c24c8123100e1c1c3ff874700ba009c090801b11760ac444980050206051c01e8292800b025c05b801108da010c04a80b9014e126409188090e9a006c02e8027024222ec1588893062e1ffc3a381cd00ca487436987270e1a1c7c18d88291282046c32a87fd0f46201439085030056001405a805312561ad420d835b0a5e113c35b8fdb019e0f2c30b83fa80370174013811b0242025432a801b002211b402180b70172029c24c812310121d3440387070ffe1ca43fe8097000a014c20880e9020a03c4171814103f2073c032871f04fa1ad408a8271052d09f6158882283f3010c05c8011014e126405b846d012a395c09141158a5e1fd2078c0b7000a00442368095012e010c05c80a70932048c3fe87ff0e52201c38388090e9a009c02e812101d2041c04a801108da02dc22c888881d319540fc8146804f00442368043012a02e4053849902461ffc3a3893701e2225c08384e511b9006e008846d0086025405b80b9014e126409188090e9a025c02e802b004e006c08a80e905624bf445f40e9812a010c02e80b90022029c24c801b0056009c08a81410ca603ec23680b70246201c383814710121d343ff87290ffa025c002812101d207e648e84110496073c21d81f3063600fc0e0d21d0da624aa0a0c95b0562496a091c67301a6194c4ad40f1812e017404a801108da02dc1588905117d029e05a802b2519025e01580b5014e070405c80110712025a074c2b11175037612e84c4812f004402e8097000a03a407881230272140c288910b20b205f406e901c824714447d840f18022017404b80b90932140c05b80950086) (q (ReplayFast.packedGroup 6 0x37b47b385311525029616180a48647471c3ff87d90ca21e842eb909322f641fc57e826320be09841009124814b029433385870cda047c19181bb238e1ffc40487c50e9a11a43c288d111af2ea44738a8291a348c441fc8d114ed11a68e387ff084611a446c84d109ea1dbe65a8ded18c1108e8e387fd22e219448bd84230f421dba234c7590f8a48c446b432389121254873872519c6275c4f582010cae0be482b40a585860afc2c3866d09621244333811f08d2108441f868305c60294326864706460a5a234c8c511761c2432b866f0ffe20243e287590fb21d3447b8f75246211a42548c1a91ef25b47508c67099e317246ec6510cda279433788090e9a23745d488e7977a238e13091c091bb194433689e50cde1ffc3ec9097173205845dc48d9989237b464f48d7912620e2468d00b176111a613d896904020b642348c96919f2ec42548a76918f2a845468ac30dbe2692462c709118a35dc1008672918b34bc10088bf9882133c62148bb97de3d8a1f8c6570cde201436587ff0fb2417c29387a10bae424c96e82f907e122de6248d2505f21a3245ac26115dd108e8bd842291632f745858a7725f22e7244ecbfb09a62f6207ec0fd112f1d3c0909193054e071412580810e3e1ad4299841b0d89224e2eb90fc911330042698bde910b353456780c31895220e6d28da110fb178487e44f589da13d243cc4d30f7d21de5678969189521d65a78d27091a28d2429c853090a124c4eb485990ea21645eb4875890a11e45e9486d980212145ef4869961e12145854861890a11cc5b2485d93be0bc4502485b847e40fa42cc47317c521561058b33163e29944b48b0c9067194c419485393ba12345eb4851993a123450346c397fa12145ed45c79a6a1b0a007c5c70c96003a427c1e112d520ee41d89d2909b2ffc2698bdc89eb13d421090ff1ee120fe32282831ba120e641c8aa0907728244d080c313cd20e660d80c3193d20d6336858d025d20ce32a865717cd20b65ed84d317f920a66d28c0915ee31cc3d98cc8904b082c53680c31655208e5548cc70186308a40fcbb917f6277c22b8ba49027227440a47d38ca21a723dfcd9b1982300457887b318d51ef617887968f670804750479f944a348406b8c448f13195c13991ec8f0b2ee422c8ba48edf37b4638472f9a86134c6c84725892a12245124709a0922b7a2d2c20125f248ec2d24705948634ec2498a2a8c2318446a4470389aa474237bc5cf047110261718eaa87ff10241ff80c087c3471c404874d0ffe1d6417683e1253247022b0c561260a3482367cc9b09a232c2363c4cf20e91b0e51f848514491ade65e84d3193913d621084f483ab07542dd40a9815234e227fc4ff033e1332339c4d109a6316a31ec74104d1136e26d8b7c8c3f134c5b0461189a236122fecd9709a635222fbcb6109a62e022eccca109a633022b0c48108e62892277d1df1c86470226dc4d316b5108e4528cc68707108c1c144d9968613445a343f19a7a18220fcd1b70415057e1788880823f04bc08f81bb022b04bc08a811f9a12134c6734115822a06d416641158c9a045409782e3023e06b4680414189da13ba097c1f9025e050408a812f03f20fc426c81b302bd0f6621080d482bf187c26a91c70ffa45c40af83d91f51057e32b815f0d06006c26d88a714222d140158cd889b7285406b8cea89b307e461984d318590fc60fc8bc309a62f1a1ecc3f111d107e60dd812e82bf136c26c84df19d504be0fc865709e604540af83d9025e15846618c890c3e19cc83984d509b21ffc6428c870eb2255c47445618ac233748398cd91a52135426c864f1c96336a2b0c459090a12441618b491d6e1d1c3ac8e7925ca2ae40fe851d8b964472097ccdf191604bc22c43d982be045427983d903f1118e0f09222885b1d1c73c43d98a0609ec0da842d13fa320c24680d722da187c8ee9151004e1ffc1ec811909a21d643d89182885b11642368d2909aa1c02160c4d10df9057e0fc8c2d0582057a1f8c4b1249e118a160cc191bba12342ec402b891a00aa0fcc115173619445d782c103f22c240da8bc30a9600ac4ea42c1a2c611620fcc2e30c9a14740d6c68304ad0586100830e822b045468e8c3d17a20be432e8d1119ce047c0fc8d00823f13446734115835a047c08a8cdf178633945a182f9257a1e2476b8f7312be46c440887ff031612dc0ee80db0bbe175c3ac80f6822b06b408f81610582045413d83f108e6194421a8433085a47e429391cf0cf62d142a0ceb904150fc617c8651238e41b43ff87fd09aa1d643a792b725ca05740fe84c9081e130c292852707e238b43be8fb687e311741054115823e06b4160827b0ca204542688435239e2d1a160c11f035a2f3c584851d058210d44af42c189a62f1c31e87a1124247742e985f682c3047c0d68b4b12be058408381b3142d06b608f8c2d17362c6c32e8273239e134c08385d91865047e08f81ad1a2234745e88c3d19ce197417c81f985821cf40fc42c1903a1a743bf88a50ba6345c5828d1a83f30be432e92b725ca05740fe84d31a124a8422e8cf51a3610444528527098620520d6c1f90a8213cc0d68bc325b2320a0d6c11f03f2121427983f1058206b495e42c1836a16c475c90ed19c507e62b0811f0bfa18441608bcf0ca2471c17c87ff20da1d6426a92b725ca) (ReplayFast.packedGroup 6 0x27e4029899e813f289c515805316fe2694021c1fd062500962cb802501320da42c8809322da1ff43a780a5013e010c46b409f812602940a288830087195c4a78439008500960498099014a0da42cb859122da201436587fd0e9e1b7c07e8025013d03f61708a8d1896014c623409fa2da1ff43a786df188e00a4138829701f6010a012c28922da1ff43a786570c4e1074835802510f634fc82f8423129d00960a28d430cae04848b687fd0e9e189c15381ef20d6106c20e87ff0fb2417c4a78e450096010c35e80250215026604980fd0822165c07f85870b2207448b688050d96027c0a683e90131027e4e4809f148d02668b688050d961ffc3ec852d00a648847a8838d0132266a0e8ca511f46273207fc59701fa024c2c3916d0ffe1d1c82a87fd0e9e1b7c1b48b2b028a2c9a07ec587012645b440287210ffe1f643a3865706d2165c07e8a27145626fc29681f10baa488426282731cda46dc7a885690ace09940e28047083a112418582ef22a103f68b687fd0e9e195c07f814510f603f45ae4145824245b43fe874f0dbe201c38388050d961c8432b852d03e2014c5bf85d5029a15a40f792090e5a010c0a292250076494a07fc121240a2d82049cf990cde1ffc3e281d101fe2ec45d79231177215ec5d78bb31f3219bc40287211776024c2c68bbe81ff19b407f80a5059903fe3368f990cde1ffc0e884ad100a1b2c39087c501fe321464a8ca7246214b4652873f05121634655814d0baa07a42b383731f4d03fe7cc866f03a21ff43d188050e4203fc4ff8a0713fa085e20881058a5a00a41ac856b053a0d5207fcf990cde1ff43ff81d105ee193433684ad100e1c1c3d1874f100a1c8439481210d7e0c842f1841106aa016c492887b191a0b8c720892901f603fc0828297184a4bc432282710c720a0c3468897042e04c484a4929a19e10ea492cf990cde1ffc2968359098630622f1cc9d1942024c64143218b1a048433787fd0f461ffc3e2832106aa178c64692311989178e1ac812e8643326c64e8c830a4e178479842f78cda0b320e8c58705ee2ecc5d8841106d23e6433788050d961c845dd852d06ba00a42cb8bbf16fe1754262814d047a07442b480cf03e61c9c38684d307e90bde2c383691f3219bc40286cb0e421ffc3ec8597124a140c17b8ca7195614b42ea9221098a05342b383c70642033c8c542f78b2e3e642c8866f0ffe0bdc64e8cc50822149c2618c2485ef19bc3ff852d0bc624a417b8c9b0822130c61142f78cde2014390852d0baa15a402c86cb029a13140678b7f06ba1ff43a7905f170e439417b868c925319bc3ff8ca10822130c614473f94021e2459941e98a5a07c45bf85d5098a05340e38b8d019e099c39f81e8924b165c35b85910cda12ac7cc866f100a1b2c3ff87c50bb205341f489250715178e29689ff1416281420885e2881319342044925867a48b44b64829905219ba48ecad512d2314a436c86d15e9242e17486328bc7130c5c3435d8a5a178c1ae856683e314b42f281f0920b176c80f449f8ffa1d3c3ff87590f66127c4d149019516014c61d48f795b625a462c48e795aa014c6b148d984762dfa07ec7ff0e8e1ff473680fd236d235e5238d5f0dbe31ba468cd67149e1b7c63b48b7860e020a453cc09180a301c0498be4825f19b409748858d061f5a3d8c40720c51c4602b871081cb0394826455580aa3b6a257c039095d0c2e02d830a891f198c939448383161ec21ccc421073109361268554846f123c2414135846e04d2049c65f012521b67398c7090531ffc3ec87c50f7f149c916879f867a15323c2cc071ee62a0a07ec0470e9e09cc83580fc8a9b0bf48628e108a5326c45418ad90dbe2a6219fc33f0a5215323b7cb111712224c59c448fa39a2ca42478ac68e0b1c14246848913f91c164ff8495190511a665f845789a6327a191c5d1010e08e2052ce410af6160405240d7869e0146045805081ab4584178900f08ae2e72057d17b1df1029606a82b301aa06cc06a80a5015e06d46ad80d6815f029433683230ca2161c08f846909a2122405788290cde4a8497587ff02ba304c9888c7c88d34abc234432381ae19b4436858719863d9c4a540d58562029432880d510ea19bc3ff87590e0a11a426981bb06451c1632888750cde1ffc3ac846910521c145df845917551c163118c7d1bda334a311c66f0ffa13d413d8ddd185113d62938f0d085e1b1206ac2bf014a194433887ff0eb2199c06a846909a2188c27a80ae8c4712342198a551e1a292a234c88517bd035632886710ffe1d6438280d50645108e025889686472bc46cd8c01018631aa06bc7bf01ab134c6508bdf1a9a2b3c3d98c4a815f362465b8bf718c61ecc57340a585620b0c0528587015e19b408f81bb0ca2035c33788090e9a0c8c46b80d70646194433788090e9a1ffc39487590f8a108c46c834309a215343b78623087603ec17182970c8a035461385311531035e23e849513da27644d38a31146609ec17c82010bae149c16840af814a161c336811f015e194433787fd0e9e1ffc3ec87c508d20c4406b884d113a424c187923120be087453b40d78f0a1e7c2698d5918d2035c520479f916e28a23c2c3f10f421e7c2698ec088d3194433788090e9a1ff48b8832308d22ffc4f08bbd08ae2ea2234c469197e32a44538c2688d3)))) (q (q (ReplayFast.packedGroup 6 0x182c72f80cf078e016c4778dff0f41074655780c3185105a632b866f0ffe1d6441c887909a632f43428c20828b2a846508c9d060a306a09ac6570cde1ff48b888050d961c843ff87d90cda086c0a281d102d2173c17186f70f5a02240fe8135076213447028cb71f3a32ca0e8c657194223fc4818c9d21261e847c3830103e225cc0a641458b221abc25882e30d7e1e020a1c3ef029904c687087a081ff15ec64e40af8b1a009672080af004a04c40a18145014a03fa0a2c6570cde1ffc3a3876f20aa224c52541438cae19bc3ff8759104504c605780250262224c32b86228263149c05780250cae19bc4a787ff085e130c1f88c28823709ec58c410584022cf2057ce410cae041433787ff0eb202bc4114105804a195c33787ff0f8a48c42cb812e81ff224c44140dda2da1ff432b827309e9009606e80a5004a03fc8b687ff0eb221f45658969188d03fe32b866f01c71ffc021c7591071009606e80a50086009443e8d3e81bb195c33787ff10121d1c3a68e41243e02ea049ce79012502ee64d8aa11cf22cc204fc9ad12d227ca049c04b1c8a149c32b8273236e07747a8906b065a037c36086bd0e62107c25c84bb215e38ec4ae82492411010e32b866f0ffe1f643e287bf1935009632b88288033006417b80a5004a2ef44f08be9181a45bc40286cb0086390454189050b1a304a021c2f7004a0064171864d1c822a0c95c884d0d06095c46e8c12804b0bdc0528833003219bc3fe9171004a024c17b8025014a20cc00c866f0ffa1e8c8b8809f01760374527858d00850376419866f0ffa1e8c3a781210dbe0d542c880ff187102ee05290d1199a0d541ac8591191d027e64f8d470b1a027a049cd6719521634049409f8cf23532012c2f7014a20cc00c866f10121d343fe874f0ffe390405d802501c6037404f866d106619bc3ff88090e9a038c3fe87a30e9e04841aa811f01ff0d6446840e38eb2359c56c8d610a4a038c7398c5681bb006417b80a5106619bc3ff87fd0e9e02ec20880dd149e292429284c313ed037600c82f7014a20cc33787fd0e9e390405d80250b2e20cc33787fd0e9e1b7c404874d0a5212a463e40258cde00943ff40bb9452327c69286df1891027e50d8a4f14920d0c02f40938cf235b2021c67914a900966668ca9198e149420884c3184d0066049801900860bdc05288330cde2014365809f1c82163405d88330cde20143658143004a303c8538a80804b14b4012409f85ee0294419866f0ffa1e8c40287210ffe1f14021866d003212b404f8e41025e03749188be5180a10448e484d50e02227206ec8330cde1ff43d188050e421ffc3e289d7117222f45e98bd917b629dc82f8527067e1e941ac81e303b617942b581f30e3e1ad420e811b08a5027e419812f114e4bac04f40bb979629d40298bce813f2f0c5e98bdb10422f7a04ccb0b17b23dcc53b40438032024c8b687ff0eb2010c04c82f7014a390404f80bb112623da05dd16d0ffa1e8c3a788050e4202ec4498a510dbe31e205dc4110cae041204fd16d100a1b2c24f8901186d02662c68e4105ee0294021809322da1ff43d1874f100a1c843ff87590cae006441a92eb11ae085c48e4043812645b4404874d100a1b2c3368019095a0bdc05280990086027c090859b0176037407f8d4909522b2a07fc52d10561e9206ecce1028a339205dc2890436173c3d681fd01ba04c409980310176086206ed09b215a428c7cb81c5047e17b406587150e3248743a0808116fe09a204cc58d05ee3904052809322da1ff43a787ff0eb2006441a88c712d231146238c3f0a4e00962f087a48033165c07f80930132029401281d10b2220cc33788050d96050c00c80dc82872fac5f3805314f103766048a7f00a6301200cc8330cde134440286cb0e421ffc3ec87fd06d2417c293894f1c8a0d041a284f5039210e406e8019212e303a00cc35d00a623345d5820104fe00642d340dd8cde20243a688050e4226745428a8114e246a41ae80dd04fe15540a141d18132165c05288330cde1ffc3ec80250b220bf407e81fd18123e74602414390121d34403870723521c440a1410b94fa06b453d40ff81260264052802517b620cc33788050d96165c5ef805311b229da04cc0250cea1ffc04c89d9161a2f4c0838a3723a62e7a04cc655004a02644db80ff0b22277a07fc6750ffe1f6407e8f73133902662c88099082219542cb80930cea20243a6802501fe042c60484a914fd042e0858a5b212e2c52085c02b1ee629c207fc6750ffe1f64394808d09a603f45888bfb020e38e411740fd8a4e1e7c4a740998caa009458580990b222f6204cc6750ffe1f64293894f1ee60cf42a68a76804b009404c80930b2e224c51a4099812645b440286cb004a02640528597008616448b688050d9603f46b18d5f11b2239a07ed16d100a1b2c3ff87d90eb21ff432b8527129e0cf42a688f709ea09ec62a8053151d010e6938d2300a62dfc0218ac2813300948b687ff0e8e195c04c905501fa16445b340fd8fb21d64293894f067a153442a4099804a45b43ff87d916aa02642c88d208133195c293894f1ee60cf42a68ac2804b024c8b688050d96026405280250b2e027c208859122da1ffc32b80fd148e149c26189f481fb45b43ff86570a5a130c4f9852d22da201436587ff0fb2195c4a7833d0a9a) (ReplayFast.packedGroup 6 0x38c021820b00d2152423481e30cae19c43ff87471cda20243a687591ce602ea034c1db0cae01a433888090e9a010c049891718e1024e049804300d2039432b867110121d3405284d3122e31a2052c6570ce220243a687ff0eb21f14052816882232bbc2698acc81cb006409b8043012601a410583310cae19c4404874d0ffe1d6443686570ce21ffc3ac87fd0e9e09cc8e78331008e41ac7b981dd10fe2a64174895d22ce4b9c36482a5237e08f4103877d0e5a1494072845081fb0be43bf40bb8cae19c4404874d0ffe1d641988273239e011c174916712760c52049c0430cae006417280690ce21ffc3a38759012602340c1815d12ba06d40f1409381f604440fc40698086006403481b5197d01a622b804383b6390403480430cae19c43fe9171204a195c33887ff0eb221dc2698c6b12d22bc2034c58d01260b8c00c8111036a010c72086570ce21ffc3ac806901fa134c05d40fd8cae19c43fe829704e213d2049c019008639040da86570ce21ffc3ac813700d2134c04980bb98ce25a457540938cae43ac0494069803206d40218e410cae19c43ff87591ece0862021c0190586076c00c804301fa04dc03480bb0cae19c43ff87d90236134c5538cc1184215ec1828cbc8237195c33887ff0fb215ec0a240bb8cae02ec33887fd09ea25b207ec019036a19b402180fd02363e9417286830d5e1e0208dcca111b203fa07ec019036a006432b81370ce21ffc3ec80bb1d0e43ac07e40bb966209cc32b86710ffa1d3c83587ff0e8e2cc464d8c99239e39b408d80ba8087163402140bd9f4a3452021c0bd0cae00640da867100d21ffc3fe896d09ea010a05ec58d0032195c0da86710ffe25b43ec87c50cda03f491680bd198508665638969188507a6786833d0ce207a43ff42179ebe40c440541f39c8a42bc71d82491fd107c64308b5508f22d62049c0930cae19c43ff87d90ffa03f406e827b0f6613d453140dd963a134c59140938cae417c4a7804b0ce21ffc3ec8e450a4e1ff43a787590e8e09cc8db81dd1ea203748358093083610743fb41e98fb215320edc1b50031074617c87a0820b23ac37940e38586006205dc6570cde1ffc3ec874701fa134c05d409f89a62cc200cc019013e038c96389e081c7027c071815f1411027e00c809f020a07444ef89d709122754429866d13ca13444ed92a1080205d441341d1820a027c00c90ed13ad041600c848d092a027c3368bb113ca214c2a5810503a215e45ed41d1a57a1ff48b887ff0fb2178472e8f5906120e3425a8e051c7d041604f801910a64af43fe91710ffe1f64328846d17b2149c78681d10f3e0414354840b0a4213540528f5917b5074695e87ff17b21944786833d0a4e1f642a68098813f038c72086570032074433887ff0ffa1d648b8809f03b612240f489690b2227a20f4d0e7132a17842bc89ae813f006472080e303a2195c33887ff0eb21f140f48433245a027a0f4ce4101c6074432b86710ffe1d640edc9a512d227aa0e8c0e31c824af43ff87591075038e0af80e2835b19c4404874d243d038e00c848d1c82195c0718670826b16442d8411b808e19c43ff87d90a4e391478681dd0fea037c19687f31005042e4df848513890356293879f1e1901a6139811a80a717341a5839c8033006402980690cea1ff48b882f7014a30346098bbd22262ea2034c58d0032014c72087850416193417192b9035a2132029c01905ee02940298e41238e1ff48b880d500d2429c83f87a0820b20fc5ef406980d22eaa06aca73177e2eec0828b9880d3303c1768e4680a7163400c82f700a6390405280d509a201a470e87da80d3140c171864d04ae042c183868300d22fcc5d0838d0b51035653b8bdb17b22e7433a82010ffe1f640e8405385ee029400c80d503b6009433a880510121b2c3a6813509a629f4600805317f9076e17b82e31c4d03562c680191c820bdc05280250cea1ffc40f87d901aa134c53e8bfd174608040e8c5e115f903564eb8bd701aa18ca09ac8cf17bd04c633a87ff0f8a227404c916b01c3134c81040af8ca61b22012cbb709a62ec200cc135004a04c432b866f10121d343fe91710032390405780a503d2074407081db0a620ba43bf8afa81c3140c32b866f0ffa1d3c8b887ff0eb210f46d58c7d04f60ba44ae85ad21fa0a942f480e109a2120a0f4c6570cde20243a681f103d237b463e41f1959a12a46a641e983d20ba426988b5062907a62548a9883c731242698c6883b719e463b41d19a9a19e46a34135826200946698911121e282432b866f0ffa45c440286cb003210f409a80a5199a327c0e88503111e1dfc44f8f7f1f020bfc18080cf07960b020e8c4d3197d04d61058789193d04c62c68019004a390405780a5026204d4171864d04ae0c1c3758082826b04d432b866f10121d343ff87590f8a05a432b866f0ffe1d642698f7507b231a20b4cacd1a8e31247398988826b29246c7890b18e104c605780a5004a333464f858d0cae19bc3ff87c5198e149496781cf184d02be7208657004a19bc404874d0ffe1d643a3820b04e60a3405781311ce627dc82a8c48826326c482a8acc815f082c5049055193d00966ee8657015e19bc3ff8759004a006421e82f7014a04d40b485031072074409884d1100a1b2c39087ff0fb2195c29685d5089a07c40a685670ad2)) (q (ReplayFast.packedGroup 6 0xe842f8404f809e0afc019857b0ca219c4404874d0ffa45c440286cb0ffe1d6402f8e4120fe0384053830881c341fc3bf8a9722ce2a0202fc261203e470484c85db174d013e019802d0c9a013c17182970c8a18e414082831c8214e434083510651013e15f82c5006615ec32886710ffa45c440286cb0ffe1ca43ac802d067a14e42e085910d020b0c07d8295009e0434382805f03ae42340fe86af0a0603844aa877f1efe13cc1ec83ed09a210ec2078411082e18642418415256e307a070cc2525ca2eea02fc7d1069600da019c2bf058a0cac02f80190d7635740198db11b5e36a466b8c17190214b47b286591e6e1e5c40a87590986257420784b903263632019c32b057e017c00c82c50d760c1c6ae808f0066038486f821b06d20a24089911921ee3f34132803d01da019a089c2c5057e0a2466a8cd1199619643cb911903ce3f32070c0191aba1aec12a811301c2073c57f8dad040230446d6865d0f79073e63d8a9d0bb61dfc8d1901e822733446658bc1156230ac2ed877f197609ec40a88190eb21b2c7be82d280bf390402f40ad85da0bc45d5405f858a0cac01982bf0586017c6ae80ad0cb2038452c8da9182e354464082a70a4a134c13d8d9f1d7235c48c984110c51038632c877f0bb6205440c86cb0f8a182c0708525259e044c1308a9d15a2073c543411399462f040e78c2a81c32be480f8cca815b33446d78c1115fe352c63d826109a613448e2926b1b32361c0fe84d5080243fc8d381fb013a0a841a782f680bf0b141958033057e0b0c171864d015a0cdc8bd90e100be0cf408991a6815b194433887ff015a038487083d900be1494268842f082a130c1788c1e81c3194433882e30c9a038419a86af23d6184402f833d068e022c16d817d052d0386404874d0ffa45c43bf81d501c20c541308a8081c3426413089af01c22b2c2468dec83ab214420f84d1196502b68bd88810d9d02ae05580ad03a90cde4088309066313542e981fa8657161c0194313803233545e08ab1018630aa12ac019062611346d48af91816332c82e8994843327bc102c4d113d504b657884d3159d044e34084010655014643a90f280670b142cd8e4100a2095417182c3058a0afc01982970c7e045418382e30c9a044c00c8d5d0a260a0c32186390c8a15cc960812d040a11ac25642059ba210ca089c2830502190c17191d906ba0e841dc40338c9a0a54089810d0b5e00bc19c833724ee0e0c019856f095a16c400c83070552357419d91fd160101467208255057e014400c82c5060e04546ae82050a360cc2102c019060e04546ae821880a30814171829723b2014416d4205840a0a5407d82bf058a045417182550586193418383bb095a0cc46ae82ad07b210441f843bb860e03ec29f86810cce191c20784531aba0eec19844538a7e0fc48bb4205852a03ec15f82c50586193408a8453095a0812229c3070a7e1a043338647081e08646ae83f1a2f60f641f883430d99113666582f11815105696b8bb486270c4c6d443bb8a320cd21dcc2e305b6013420a4255858a0afc161849109621afc357864d060e0454171908d066a00646ae90f5222e43747e584af204e0ee41dd82548893091430d442387b245ec1a190e11aba00348bd92cf0ca212547b741db8a8e076a198c44908460cc2224d12b1f8a0dd489744338b620c82211c37b06da3f1a0edc0b505ee01dc0ed441f9942328c4908c9c861710742698b5f105e0c2a098cd4f0262313220ec82b10e10bbe2a282a905dd02b605580ad0c010bde04780b50b6616ac05882f6855b0ab417c8fd71839106e989930f2629102e2eb8d5087e3357424483d9a2c20bb41788b9c873b006435d8cd1132a30421aec5c31b9a077c2db4329805a17041948e08868f10042e183c2867744dc887859f22750cd634087d6864344e47e583732265095612a8fca85b70b6c154832086633f2c1b7913286571abc3eb43218c860bbc16d43138bae369a185c5db1b290c063b286250a9d0bfe2698a2c85ef15140ed919b0c010bbe1cf8dcc85d7134c6cc42e19b0213446a242a79e36354214ec0eb08d5095689c8379225d086610c825506de0de48984219a25a3f141b9912a806b439c568848b136900ce19d8033006a0aa410c427197c209a62698c0284ab3f1c1b58fc8849320c419a423d8b8a3892117c12f143d08661948dcc83f31aac12a40ed81da17b20efc2530421076e2dc85bb00f202d20b4c03b0072000a0a2c1c525864c7a0a0c65b1db104c61008ad08257366c2698d4c823719ac24e812b0281041679d867081cb1aa438084070ff22e5491a40e38a5a17847ac843f0acd038654884d1151902ee3e287d9245a40a485740a58ca2175c5c64099880e38cc38040699c762bf419583d3068d010e72e87031eb100a632a8f6a8033076c021884d03b600641618099008619b40148fb300d215e42c586c3111223642628261012729dc2698a7c8053010c33a87ff0e8e00a404984d30149024e58591df173900a602180990032390445d84b30cea1ffc3ac8747026e024c2698b0f1746449c27284310af600a45fe409394ee2ec45858b9d1162077c13a84e504020b4c06d8092814b2c3c8ef8ba28133006416180431c82029444e88690132038476b40a59c82010c098409382120bac0824069976e12145d8404383b6) (q (ReplayFast.packedGroup 6 0x984384423786960d4414342219d16353a07ac5f901ea22a2053c5c3014d073e0f081ce841f0d3c04587f083e3170c1d0802101160d741df8641019a1b9c73f41a7834e4b3a0e8c65f246225c476c41b18bae40cc34e41ab8a024b3a0d3c1a70f9506a617780f0834f1cac21d419fa50e4b3a054ce7f0556027474e80a9033e0012094c7fb20f21bba08cc5c31cfe0e8406b4115937e134c4e24069840201a2056c20f017102562028352805f1a0404a401d803a00bc08c401f9c82025c00c80ad003e4af43ff87c5022a0e84340861505561904291862f099a203c0bd8e710fe1045601380ad003e101c0d4410f835606e408a401f812e19b401382cd036a007a059c0b50555007e04b801f0cda02c601382cc803f02b404b80190a92170c2cb801f005e02c4059810f2175007e05680970032165c0d381b1022a009c2e1801e822b170c3478181077e01e4224401f822a007c0459045077e0e843aa4115812e00640568245025215241a980970032469c0d440ad812e19b401380ad059903c61d085c301e1043e1108352815b06d405640d7822a16da056c027012e19b41668e41015a08dc2c3809703524af43ff8747021e00641d0911102da453411b805f01ae02d2087c1f110b239e456940ad826e025c00c86810cda1abc056821b011a4b6c0ad8e190426379a056c1a9012e006411583d909a602b206bc10f01ad06a63848f731091025e0138096817343fc05c405f8b86017a04bc0970ba2023471240cd8b921aac8d54097812e06ec18881b304be033415181a9058a0b6c0e88092854706ec04b81b304be0a8c066c66d019a121c429810b04f6410a151c1bb012e06cc12f82df0cda15242cb812f0962194433787ff0f8a48b435585c90d7e1a5c6f3836f1e5d097e10586511ee626c4566802b153106a62fb8f730259042e085848d09262d6204bc1bb04be3b840d481b3012e14fc15186410b860e8473f8e9d02ea493c3f883bf0dce0e149374097836e06a40dd825f054e170c1d082ab013a142c002835f0be2025c265832b82ea489a190c5c307420aac194850b0be10a9e19080dd054e22ea194c3a102d6132a151c2a306433dcc38442a396e20a8c45d425f8376097a189ca9309a62a3212fc2df03f21814188866d0a92165c0d9823709623bdc7518ec71bce00f4257823f01963864136808b0e82489449582ef06a6052e12f8f2e819b052c06642ff88be153a115d1dd066241b20b7c995066216b2043d0d5080e1aa42e183a105fe469c1df804d010e08ac30d845d071205bc12240bb8ba602ea17fc5d107422214318862f098e1334155819f0be609141ff8e8e85ef09d427a42dba57a1ffc3e2916b0a4e201436587d9153629742eb902b25ba07743af8608858b4af43ff87590f8a3dcc105852722d602944128b1485872c747b98a8c85630aac73f85d323950a9e95e87ff0eb246c497285d303fa3b7a151cb6116ba1a1458e41f3871a07ca150cb311ee62a8214fc1fd22f10a5e0fe8964850717041414281853e0a02081c06d02050a2e3408e088173482c05c4283817e2e4a140c24b0f15097e1b78f1c84b30a2c8574255a3c24b3211bc66d0cf63dcc11b424d85be4bb2110c01d06b506fe0e681be83cf42745b040b78d0202da0ebc3610765075629f8572839f11548b5414b8926491208ec11d17da197c608411d8cc2198c6b5411986a642ea08ac3e50be1044e1f491a6804f0ac4013410d89a6319a076cc6b09a6312a073cc2109a6306a070c6c71a6d00ce7d68d78804f009c2c682bf01ce009c01982c501c23572073c033057e0c1c01385c901061022070c0190d0216fc204403381c20afc16280330032357401382c301ce36746368c0312ea364c522897901da2bcc8d981fd0eae4b92076c27b0cba030c100875b0eba1cf48e287970ea61c8c40e825f04b2179c8c982a51c76470c08e84b50df9039e72080e701c20afc16280330032357407683170ed21d9c3ac87d922e208840868c1518162a1c5f6852704024ac42d3815d099e0e348888bf8821b0c5c3b3917104421dac3a987690eb2197413d864f1a524b9497392d5132a0a940ae91bf09aa04640b2870f246644d42f0880d11d235ba076c2bf058a0b0c019801905fd039e15f82c5006600642698c4c81c30afc1628033003228ba066c9f1091a310a056d00f1355029e1d09239073100ce1628027058600cc2cb84908067009c2cb8032809f07f40ae845c8067009c2c0868105c60afc1628115060e009c161864d084612c44078320804f0b1415f8033004e00640278db119ae305c640857b0d76265440a875901860b8c7268b02809f0afc1628027009e390400c8d5d015a141405340ad803233545e083130bae197434440a7803230441ce8aff05e24172027c57b0065009e01982bf058a15ec02780271b5e335c60b8c810cb235543d587690ba61d647e18938804f0afc019857b0ca2013c1838591005a0cf41618027015a2202013c6710ffa1d3c8b888050e3a32446678bbf18522454505891923620be48e1827b092a009c151856306fe052c88a404f857e0b1402780330af60b0c0538d5d060e3904066850515fd033613080e7062a43bc7dc91150eda03341b986cb049a407a053cd5d0a7217045068cd1178230ac3bf827b102e1d4c8c98cad1946134465c805fa486) (ReplayFast.packedGroup 6 0x73e049820100ea02dc13a80a905f20ad413840b782221a0c32582df016b1a9c26b407580ea0b2483040a98bae0b4c168873d0c3a207445240a79a82363a03ac2df02221a0c0e787e501260e9c03a8427044101d605381cf036e01d203bc20f03e101d608882df0d061f940b6807500ee02a41558203041e02d203ac16d013a117432086430c5e18d41018075041e02da054c5d302220b7c34187e502da0e84049821b074e09d403b82530ab2077c1cc81d3015245241948637034a0adc20f82688153024c0f083f1076a0cc432c8942814f0b7c0888683039e1f9404983a70d5603348bf8fdf084e088415580a90be6185405342159b2a134c6a341cf8126078416485c3074e254c110412d973a134c5d14111804e212404981111e9a04b4070857b1ee6085a096c027109204447a680931dea085c2c682b5006622ec34284488223009c42480930436049c2c28f75118a16542c7830b039e085a05fc215017e4902049ce41012504360868c448127120c211870908aa0c4c34184910126025c564800f025a0be42498fbf0221124e14385d3083d124615a8422890b175c4788f8689070b242114183830607f46b944239c82108a23cc02701b911ae0138b5a88bf009c5c1445785d208ea211c42308aa0c4c511927088ab4a14568419384ea0bb432c85e10a5a3cdc16888150eb21fd4455840f0325114e32d865115b9108e720858524e21654211812d070a0c4a226c67f224505b60b684291d3902b617c82f101cd02262e282e5047208cc04480ac889319cc45f4441804e2122219c2ed0475108e57684d31595107e32e82f90d3a20543ac92e5009e4ada051c39b0146159220bc0172501104e4ac9174880b02d408c43b585d631ea11dc3b501f613943a28dfb0476232a1dac08d05ca24240c142eb880a0bac66882ed0512104c20b91df12d61d2c3a281fd0e3645c417e83b515fe1a5410082611b5a36bc22f858d0a9e368a20bc41305120bac6688e4115fe42cc1308da30b1a36ba209c2eb19a20bb418a87690eb2232c461815d03fa0bf457f8201083d0ed61758cd105da2e4420a8417062a1da41da87471b3213940da8412882f0bac66882ed17222bfc1308daf082e25ac706915f03fa057420fcdad08ba3c7a20bd0b30b1a368a1dac2eb19a20bb45c8841515fe140c3b487670e8e1d648b891df11960ed485982011ad6368c6d685390b1a017c7a6441585da02346aa87690e8e1d64272898d11850b1632582c485d7352c0dd82ea8827294c6a54405804e2e421ffc65b0bae3dea1f8d2190a150e26013820a86331b7403f409f813e2cda085c10b0b8e3dcc243427d8632324415f8b5104fa34743288c3b19ca00ac0d98a1c86330c641768c3a863309f44408d1c84fb339413e831918760aec5e7827b0712048c0dd8c91077606d450e43bba3260ee63a983b38ed60c5a1c4c6490d4a126c6fa83398d06381427692a90756148218cc2bb179e0be461d412f84e60bc481d4123824604ba153c64b0671048e1c4812283ab0be4168412383aa33b42c78cf319ea048c67792bd0ffa45c440286cb0632321415381bb19d50e76100923709c90c6618c8c2e871307542c68cec8633048c77481d519da09d41768319128a1a7440a881d0eb21d348bc91c103fa087455a85cf22390c660ea8ced024633bc2e985db0bc233cc678893903fa16244b28cf483ab048c6778c2f03aa0e1418c8cf2870b0bb42824319985e0754511859519e907562a48c850592047e15a811e828f07840a391de81d309dc07441238b0a048a097c0271689048e18c8cf3025e086c09185d3124e248c67a86511f020c243c786710482064440286cb0c1207544b94319825e15ec67681230ba617bc678857d19ea194418486710ffe1f6457e81fd063232140eac2ed185d04be55a8027168a15ec6768f730b0a33d2091c57b0b0a33d4091812f0cd20752091c58519ea048c1c2857b19d90e163748cf08247161467a8cf1004e2d142bd8ced03c22ad432892bd0ffe201478687d90d960cf42e8858119e6175c304860f024642ba1c1cc9305da30f21bfcb0f09a62c2a0b4c16900c50d7e8818441213d0d6e02d8071079e49a21a8c23f0cf9022e1df83bd01160d4a1a7c097003109a65f084d30376300a08ecbe104d20e841a78c170f5230442e186811d721aa404387f917da04748468a87067a2c5c5f08bad0822163460583610a4a11443e1434f84e20d3c1bf419f833e227a1a7c3111aba2eb40138b17069e13541a88270869f0d3c0138b1704ea450435081fd102a1d64455815d08ba0d6c60a827117c2175c10d84d117f2009c58b835f06a30d441bfc1bb178102ee20386a90b9202ec30d436183c237121afca8706be20543418bad0fb21d6413a820122f22bf45e08c0b05be1ab473b435f89aa13b4840869a86a32eb41a7831106be20541a89155182a3ae4840435f84ea1d643ec88ab22f205740fe845d182a16941adc2fd150d0d465e08bad1aba4554350908109aa48f21a7c5d30bae176c60a8b05182104f64ee82f1140504ee837813d027e04ec7c74347934226ec7b98a0486770f7c300433985be135a19bca4d13690cc6207811908250b6e3cd889e859b204c34e42c58d02170446042a79efe141c44f42a3a38e1ffc3ec87590f76175c26a85a4850f14e4155425f817a))))) (q (q (q (ReplayFast.packedGroup 6 0xbb466b411d936a29bc0838ad081c30b7401740dd804e030606080e1139a04744e08599137a04cc4e389bf068623f406e4133823a26fc0078599137a11c435289c101c227342bb89c90bb60d64099867f22b604b40474133938203844e689c322fa0b6c20c412d8a7202da095c6a5001d04760608649137e003c268849b0d4a0ce44e140e181c216544e740e18cda030607080c1139d046e4df89ff04a2275a08cc02716a5045654e82ed15610446325856c821b101c00740218bae1744010410b804e2c5207ac11d17f103b65b0909d01a72cac06985cd0d06192c5b084d3170223045118b3e81a72d8445688af171203d45b684730822195406987ff0ffa1f143ec81e70966042c10580ed0a4e45ac06a834506821b1453681c91656080425e827f209e169a085c1e7020a2cfc07a8b6d16c211cc59582ed045504160dd800e81eb2e2430f8b8116c2007c07a848d139a046c84e40f59712187c5c080f504fa161c5c781e71c0a3ae41c686fb041503d65b084890cea1ffc3e292310a82079a076cf0d0415039e2eb835681c326ec0dd811481bb16144e440cd8a06003a060ca23137102f675c800e81670b94046818305f902b632981050ad102a60658ed1007a1f3a053c2ed0611025629685e1040209ec0ea409387ca180a045c4ff09ed00961e4836b00490216260816480ff1f8406287a680ef0f940604075856a04ca012c0c90dca01fa010c527011a25241f480f4801f01d4019800f0b2a009c2fb400f80420a6400780250032117a03ac03300420a640078025003201d4045812a80eb025403b80750066024c01280210532003c00c89690eb646bc73c80850e5d025603b802100ea09ec00780250126042c821896c8117165411040858b2a418203bc58d0066008414c800f004a00642c7839680eb00cc01280210532003c00c80ed074e01d42c4810c80eb00840498025089200cc07685c90532003c00c83a70fde0b8c06e82732086078a019c03308f2003c012803300420a6400c83a70b1e00841398093004a00cc0f19043021900ce049821b004a0084019826105d2471405388c48067008413d8093004a003c08580ad01690096010803300ea00cc012800f021a16342bd80a88067009422482170882008432e800f017a0ba4049803303fa24e42e98251043a3e12019c021001e02f404991c504c216340194025801e00840498025017a1124174827b004e118c42440258042009403ac3a10b860be420f85d303f616ec26a81fd2386244c97240258042003c04980e702de009c40a842d01b9008601081cf0126009401080751112098445d800f010a09c400c801f074222742b2857b0ba62ddc03b4085810a161403b40858042024c096827512c6163c44e40258042003c0124077804220b203ac0210b1a227400f859504e1008600780930436033401380770042176407685f700ea17f40c9812b0b860e840454075804e17dc04980ed001e176403a812b22be07842bd872e80eb009c2fb809301da003c2ec853f0af6027439781fd109d008603b914d0126086c03a85c305de0e84059853f0af602741ae802103a6038404283bf012a1fc2070cb050bea14fc33485c307e20c840d181a5055d02ce03b80750742024c10d85c3004e003c045c0a9016602ac2cc83a10126086c17785c30116463420683df03f502ce0b685c3001e1abc05b81db041e02cc07040b78742170c155811901ae17c431884cb07be1bfc19a40a98742170c32585390b1e035c2f886af0996028c0bd833480eb024c03b8027001e02a4073810b00ea02dc0888585145e3dcc151896d0af2330a088c00f0d6d02de007809300ee02a40738027021608042ae8b7f057602da054c0770126009c13080a705da078c06e902b0bae0e9c074858f0219029e0498261004e0c543b4876d0ece1f6436591710efe0444053820b0402229431080a88223078c2eb8f77114a1834350838d0cb613542838e1b18a1029e18a87690eb2024c27788cb03c20804053857b042901de01980771e9a003c049821b04be009c42480bd0b1e085c0f084ef089101de00780930436097c01388491f023dcc2ed80768217003c23440e1801e024c4b6810d20c2136c176895f08ee4c641f040cd8126003c2ca858d004e16042cb80b312da043483084db08360f82059c09301660e9c1758147170502de00783a7145e0bac0c98b828167024c7b980dd0cf6116403a409f8af60ed203bc2170af6038203ac00f013d006e33082f10bb63e12007c2b5001e15ec088800f00362c142e98075012e01da00dc075012e006c05b80778166227200dc07500361aac04b800f0af61cbc2eb80a6803701d404b800f0222024c336868305be39dc086889d0166174c58280a70bae030c3978dfb0afe1ff420d91c6801f04448a680770d5603342e4917f001e0e840db82ab22920912007c11100ee01d4341801b001e024c10d866d0366042c33a87ff056a1d6404b810d113a030c0534077816e0ad403b41cf804e0dfa05bc1110c961a0c16f832509ad02d610080a880ef01d404b889d1dc202cc0888093043601da059c1110126043417c80750fa6107c40a80a70eb2030a03bc5d3061605b403b80b280eb01d4164845e80eb044434182df00ea192c05b80b5074d02de088868300ea003c05b8397039e088424982b50239) (ReplayFast.packedGroup 6 0x16c4328836901ba12cc786916b01aa02dc0258ac300d230fa070c08721b5037624484730246164406e800f036a158206ec00f21da43ea05dc1bb00310116022866d010e04d42b04087836a003a022c00f21f643b4293800f08da021c0468045017619540f440bb8042349a043c087004e02ea043c34f001e11b424086550ce23c343ff87fd067a1f148b880e501ba021c7b982b30cda2d5c1ff81d681bb2b3c1ff8ac481772d547b98ac2816f4af43fe9171100a1b2c39087ff0fb21f14007865508e60da42598f0d22d6038c02580bb016e175c12c40b78b0e352204bd16b041502260138b5c80c7003c004859900c6163c0044063811227dc10c89eb006600244f9809700c6126c4f681d10b0a27d2031c0090d4a192419c80b713da27e40e88062816f021c3e287e90bae407c0dd89e6811302244f9858d00121a9410c809d8a7215dc05b4089812e00cc044834313d5025e00680088113152401380c10012086c96682ef0f8a1fa44f584d113de049c07889e707d2101c8b489f8805f0b940174087a2d6009c0f080c080c715f44fa400980c6021c4fc80090bb627d429f85d305560862004c00913e627ec06e89fb01c2018c3fe9171012e27b47c189ef261213540444063801227cc07087fd22e2201436587ff0fb21f1404389f9012e27b44fd883d13ee149c2eb8f8722d60c3c305860909ce13a405281c7253900262c880e10ffa45c440286cb0e3a021c4fc809713da27ec3288841107a00cc23e809d13ee3e1c4528d7507fe039c84984e907e609043b086f10da607d40a387fb04de0e441c0800900c5051e42080e1100a1b2c04389f9006602744fb8d750ffa45c44fd8651114a025c4f6847d212609047c384e9107a039c1f9881b0e620ffc4f786830b9a175c007864b0ffe1f642d08e930a6a482480f88c113cd027629c859d006627ec04b89ed08fa03843fe87a3100a1b2c04389f9108208144f7828704560e8404e85d3050607b44f584ad09aa139c27484cb2162051c1ca878d1c8208440b781c306aa428c304860b06b20fcc926416f812e27b4225828106bd051e8a7844b2185021e2c6800f13e6021c0a389f681bb03744cf414781c202ec3ff40878b7e27cc07087fd22e2025c4f689fb01ba267c04389ef1f06174c4be40dd9ee60372070d2bd13f5025e07089f313f6025c4fb800f028e15e41a689f5071a3d720a3c09713ee03844f989fb019a16344fc89eb087a210441e80330912039c3dd87a121260fcc1f6819104820b0204bc00f13d63ae404b40e1804e27ec0608f731c82267a04bc4d113dd003600682c905760c1a041c1a30efd003604b86a50c920b2415d92db001a020a04bc0330b2a26cc16482bb0b0a26844ce89af01c2025c4d240e19cb61f0a04bc343259e16144d74033806609f40ea80e113fa051c50f82b5012d03860708a1f028f00cc10a40e1944627a2019c0dd01c2287c01992bd10121d3411789e91aaa0ad44fe403382de286c2e0864b01c2287c3408a0f006613445098eb91c8223044f485b113460f844fe40e18b1e19240a386a702de286c07089a313d20afc0608275023e258c14d414793fa083c17880270182212c423858f023e23242c28a190cf2149440b9065028e10bc507420f93fa083c4d18261004e03044f489a313fa13bc0f081b2841f0b940b78a1b0b8a1a04689800e82df083c2c78e4102dd08562ca827c82df268c01380c1023e085413e816f13d108562ca820f81ba083c13e858d143e047c95e8f73100a268c17285cb0b0225bc2f08a18841f287c107811f1ee639044d1420f943e152495e88050ffa1b2c8b88485142a06ec4fe90250365080e389856683e33b141b0407f807201fa051c5c10145079e3418412819303246ea4187830e49b20ebc0ed172d038e32c80e28133192c0eb403586d200d2022c5c901310096022802483c72434176820125621354933815d078a132a0efc6490d4a126c19c41db820e28820eac58d023d06ce08f81b30391070601e81c106a1073e6498261158106ce2c7800f039e140c72082b50af6163413e92bd0ffe20143fe87590d9645c40ea854304fa076c18480a726120bec47d8c8d09ba06cc7bf41db84fa174c2ed824912720a5c64641d598322a2c13084dd0af630da0e7c58d19ce09f461e82750c9617347208ac109a2340434188c119260e0c13080b52382346c3b48539013a1d6414f41c9834a047a0dbc2df0fc906962c6858f0af609f45e88bcb257a255440286cb034906ce06783cb082d06962ed8e4114ea407c7bf8baf0a0e1ac208fcc350366069408f8c8b05da06dc68886512242259436481fd043a147455d411f823e06de2ca81a5819a340c0d281bb1915069600781a5186906ce0138b4a834b09f417681a5157609848e082350ed6176c4008d0b257a161468841a585da09f410d81a51a22009c1848b4b0bbe175c890896516d6257a0d2c2ed0fce343401385851696342c13a8659222614b47b288170ef6064c25c8cf8834714942ed8815102e20643e287770d964b3c30b836b0c11060e33085db05e2420a0bdc161041501260f0852704ea08048ef87c11d7a1d2c3a28049071e1c8c6fd8515044a168c2d388cb018e093c1e9818924e905be0b081e107b505b60ae8570828f4b3c3e287e90f8645c42ed877f0342227c33c8dbc8267)) (q (ReplayFast.packedGroup 6 0x149c5a184d921da035453080a5042e09f425e81e30b92101c2e9830d165d046602780e701ea047c3288f73257a1ff47208abf15660bdc10b40f5809e039c00780f50a9206ec0cd801881eb06ec0138e4114c2082c2c6827d165e098426280f481cf003c0dd804f004e039c5978a231635039e02780e7023e3dcc720804f042e288c54f40e781ce0a642a481b30b1a09f4073802702320ad459741199636013c95e87fd22e2444c07ac57b1699039e2c6804f01ce057c0d240e781ce1ff48b8800f04fa0b142bd8c8d09e61dfa073c04f0a92264c0e4404f823230f4144804f020a324c13e82ed04762b040e791c109de1d9c0f080e722e2047c07e809e809f37cc08c800f1c822b042c6811f03c230f40dd8c9322be25ac385804f1a35031e063822304cd033607a8c1480d3390403481231abe2b5c0f080cd194e05c46b4826109de31520b8c5950246357c56b83b5004e3dcc5b4412395ae163c1da812300d1033606681bb1aad048e6918591024612242e68d230c96003c2688d530d06230462a83e1194d04d61e5819102e1040e72080ff820632742c280ff19362a846518f73026903fe07f8103845632842ed81030346328a0ffc0cf0796070a0b8c1ff0605040e11792bd100a1b2c3ff87590e8e0c241158ca112aa064414c88ff18360bec1278aa109ba3dfc13183cb004e070c0b88b31240648bc890895f04ea25dc1a881d9043a02b416c852f01b6040c0b2424f98364af43ff8759004e2cc4036c06d12bd068e0d1858f1935068e117822b1942081465181a30b32320a102c5db0a4a0a6495e80ad12aa13747788309100a0d4439086cb2466185c7bf83c9019e07d20d1c22b1942176c29288ff004e068c0418b31113e06441228ca3257a02b426e8f73100a092c36582051efd091615d822f849e326c1178c9d048a320c1158ca107b2020a127c2490b1e328a124c22b194208bc64e8bb10d0a306a117c585194615ec11742458b221664651822f803e326a115ce410b1a08ac2ca8ca28457009c1508c9a845339cc7364225857242c497f41ff83fe070a10cc2c31889085e5458027187a047c7b98b1a816f18bc32587628007000c05b418d8006063200bc003002d084600186fc832f000c0cb420f80064842102c00312e507ee0018f4a83eb000c2fd41e980060f9a0f3c0030d6905c6001817083bf000c96241d580061d820e1c003103506e600186b88353000c8f3419b853206ca0bfc08f06760f7c1d489d082df4bcc1da414f83c23c820a3c58f147104be2c28b7481e72de45738f731afd034e03684e48167053c8b240718cfe3f0200ac0f303363bb400a406f8cba1aca024c003009101ae007806b03762832035c06b147901b607d80b280d7002401380c100d626d40368a590b1a0cdc385896b22be05740fe845d14ad01b64da8027018209848e084ef0ece0cdc8b89113013d01ae176802704760302001c0031d6e3904097806d0e6a01c40a3800300d601bc0b7800f0a2a259c01384fd01a6101c2cb81a882df05bc3ac81d4825f1d6401381df00d6051c39a806f12ce1d640a383110b1a04ba036c759028e01b40378eb311c901c6038800302fe06e40014071800601c40dcd2bd03861ffa038c0030a1e06e40018147062201c495e87ff0eb204ba038c00300e2187431286710ffe1d642c6814700de45e4472407180e201bc2d341c3804e1d640e141df90c607562a1886683a323040074147820a051a0e1c20b0a8623b20dcc00300e201bc36892bc828f06e43ff8759028d06e695e800282ff143c7224147804e051a0b7c02710c5051e446854311a904be036806f11e63acc48c4003825e1ccc6fd81050006247c036806f1d6623e2097c0031c82221c082891f00d601bc4b389990b1a261428a81468007000c007409d820e04ba001c6490d4a000c3f392db00e201ac03786830a2e023470081d11c29000e035806f0006145c96487ec80070414013809d0b2605bc0da86a500061a540bf81e903e905fe34a81c2800705bc352809d094606e42008b95036a1ebc2c1887b0c9201b4035806f1a260fac0bb817f03ea40440018005020e405c2ed894c82df02744468863111607542c988ae813b1a9432481fb013a2234271889110c6344c445816f03aa22ba0b7c06d00d6101c0bb83eb202640541be8f5a813b06d40fa81e7020e05bc04e84d103be23820fdc4a5093602740f38894813b01b4037809d111a2264431888b03aa22bc2c688a109a2226c32d8eb305ae461c3ae84d50ba61c8c0fd84fa83ab01b4035806f12ce1ccc6fd8eb2813b1a94038806b00de07d408384d102de238443388d503aa163447989670e661c5c04e8e9311d907d6035806f108a20dc42085430eba0e3c28a896710ae163442f41e9820e05bc4338e7703a9079e036806f10de236c3e081e10b1e24fa0eac06b00de041c114816f11c9070e0e1886e83a337040f341c38b8639dc4a3893f00d601bc284416f9d32150a0a3c027116504d60138b30824f38dc71486071c7903c606084e500c5039e0d98b5281cb12640074077833201da071c36300c5038612a8e7881bb478496740b780b24942034c02716d1012e01381d6808b19b400780dd010e16c495e81bb100a436436580450ac21634720857910ea3e4420e901e808b021c02280e1257a1ffc3ec87c50cda) (q (ReplayFast.packedGroup 6 0x19c36a92950da606bc0128e850076059c01f403b9d0a4c340b38dfd01a205d473480db00763ab40b880a88077094c1d780771d7e3b2c0c58084804b125c03386d300aa08fc012803b00b237e471080d100e648740d781751cca036c02e8e8904a60ebc03b8e9b1d4a062c7a0405d8c921bbc0b182991d220c7c05840598c9201460e08299020a02c201dc0670daa4a54064402580ce1b5494a86d3243a03240be86491bf207140e0829901620c7c0274007806a004c24b807f002a009418882b5063e001c75a824104da1d0491287d500ce00ec01f4007847e09b43a09225246637a43ea8067000e00ec710804f81d605f46fb80651c0d00fe6fe817d1c45009601a8013092e01fc00a8025007a019c42d903f0db63b0c05083f6807b00ec01c803d1c4205f46fc4025892e192c324864d043600fc0278da9210a0092027c23f0c9219340eb864b257a3dcc3ff88091a8633243a3874d039a487c0e09019261500fe324864d03ae125c3258ec31d0a37a40f086db1a861c3426983fc804b192432681d70c9636a4012803f1256039c369814f243a14ac98f403f807600fc8a340258c9619246d4864d03ae14944c4814f0f9a305c39d82b90f320a4a009c0351bc6013c6eb801300a236dc6ed802502fa36ca028c013002a371c11f8059006a378c067807f00a211b40578799016e0f2c02e91dd032207a202ec04f00fe017205bc013015e1e64028846d009e01fc02e81ec815f056c0284079879a003a028c04f00fe00cc01a838a8027013c01a8691077a376c348804f006a0f0c03f8033002a378c2c386071bde0ebc6e583e300f2371c02c80cf079203440be80131b6e374c0ba82471b7d013e00a807f006619241c38de71bb602bc02780b701b2046421e8443021201446dd8261032a01d486c41199bce01f40be8db682131a4c3248691087a110c21f8f911b7637ac0688195000a08c206ccde71b86371c00a862b0d2619243488631047236cc11192c3090e3e441a8843d05320a7481c40b780fe00cc6ed83871bce02dc03e81551b6d02de6f38443263902be03f8ddb1b8e370c0e28015263e05143938db30f06046203fc015006a192c315864906d201fc6f18dc7019e08fc0578dd71b86166c0e2855d263e051438f87272466480c6d993290f060ec46ed80b71bbe0f241b8832f06b61fec1c983671bce13842ce843d1bd612b42ff81531ba606346dd40af806a01fc6f1836b1bb501fe01a807f015e3c641b78f2a815f00d403f83691e560dd47a2864b0c9200d42cd855d1e563b0c24b80151d3e4c840a28727243a385c3c186d307624b7c79c8137065e0f3c256843d06cd01fe1b98ebb002a0da401a864b0c92166c095855d06e60df424b836926421c7c919921d252a1b4c96f842b026e192c324864d08f6008c0b38e311c1e3cbc09c83b1095a394c793845b233a0f1c79981f51e09005601a8ef31b9e068c01a8ef31b9e125c0d286d3243a3ac432586930c921a44326813f002a05540358e8d038a003c0dd87e302fa0a6411c81f7066602bc1a34015806a3bcc6e78eb1092e04fc00a807f1c05005601a8ef31b9e3ac424b8087027e19240358e290076069436a86f50da606bc37c922500aa005472480d9021205640c3812502ea39ba0c3cef70c9210f425581750a2239bc77d84df030d0566239807c802b38a40ac90b1002a10f403e8ef682b338a40d78e6f01b603440ca91f11dce092c0c4801702c6065c77d8ed3000a3bfa09fc1a50daa4a5491286d300aa1a4c09b81b31c5204fc09c8ef71c9200548f88ee70496005c77d83650a220ad47c940158c5e18b40ac8015075a3b9c1e481f51df506ce0be8dd51c0506960d18de91d19068e1b98eec82e31674047412b8eea3a7a08cc3b1242a377a01ac00f0802192c324803302e2166c2ae80351bce3f446e18dcf076e36cc0b386e124664c846e340358c9619240b8859b0aba00cc08c8035025505c6324851b02e20544258419b8c92146c8ca41718c921b9c28d8041094d04ae77b8f2f06de3c741db8e19028a3b1a01ac0330d261924348837b06ea3c5477683b70472383c1118213026e00d208ccdc31d2e0dd475140f58816353a02ecdd71bb6370c02e8dc6818b032c0628e0281cf08fc98d892a812f32042eb8c7e809f371c6ed85631bdd00ce013810501ea025c64680e7012e338461b804f03b600ca027c2cb009d039e04b80f5169903561788504812f025c06a80e7151605c454f8119009e04ac0db417181aa039c2ad412b8d06072c1c281bb153d039e2ed86050aba0464027864901ce0b940178697011e3c4c15d804f059213ca073c12b009d035607380d5009e06cc4b1827505762e6a073c02701ce09f42ed86591636066c08fc261257503560b880d5023e009c796819b820a2cba0b8c04f0306085208cc5d101aa047c0828119004e2cbc58d8a6105da066c13e8261062a1da42e187d902f504660b8811883371a5434386a3009d05c62e8810502e22a7c2e18c8f208609d460c41718d0e013c34a81710d4609f20b8c5d102e2013c2c28abd0cb205c42e885c3157e175c3d58a8a82e303a40f0826109de175c2e18c3882bf176c07441198b9a047a07ac585009d039e2ca804e81ab163c0274097842a013e02780e7004e003c07a811f257a1ffc3e287590fb2046404b820b0ca2) (ReplayFast.packedGroup 6 0x13e3ac874701a500a6010810500a201740338029009e2a9457285d7014e2a42027c021020a3dcc658900b1af900a6014805100ba008495e87ff0e8e019c8ef8c612056008495e87ff0e8e019c8ef828900ba2a44130804e8053008402e8051020a4af43fe9171100a1b2c3ff87d90ca201b42bd8591006601cc552887315ca210c571825d04ca22947c38d750052050c17a821080e7098410e8cb51fc632ca036c02109ba40ac2bd8d8280cf0174010810500a2009c59a820b2016299a02ec05d004e2de202ec00f020a0084028828901e6362400c92bd0ffa45c440287210ffe1f6414c85030b2215ec0198d8502823d747f185e10c263d641e886ef0612064413584ea80a30084013805100ba3904079405d820a008402e805b1ee6019c55292bd0ffe1d640368c1e80cf008402e805b1ee63904032ca231521016e0138105166a016c010405d80a2009c5b98105196216740108c5d00270bb4009896480b7288c5904051820a014465b81050042241c013857b0b2232cc01981030ca6122495e89211fda25542ed84dd0ffe201406783ed07de064412087470e42070c1088209183e013c90182f906a101460108e41004e01445bc8ae70b2200cc698848907c2318a02ac591006501460108e410af64af43fe880922e21d340288ae322262a42028c02104c2470426e8c5e809f041459a91df183d00860108d8d009e16346c0404f98ca01445fc80551972016c5748457009d016e6328055197201445fc80211b1a016c06191671b1607f491483b50a4a009c0a78b7a80b71d6c8d78e79009d01560018c6500a22fe40108d8d05be07e46c5805515d2030c04a875b076a1d942bf8033057e2dec0f086e31a65015604687c680a30ad46328cb905da0144574802716f609d4231405198ca0bb411d804e804300846c080511c8201541a585cd1b16175c574860518ca080402d857b011e026c05f8ee480b7000c2eb800f118232e402cc2ed016a18848414055800601446c580211b02390457485cd00aa18ec29d85371c3e0ed403d8c65060a08043ef8739001e259c4608cb880ab008476a8d8080a3000c34080211b02390457485cd18ca003c4608cb904c20bb411a85db013d008663280510fb201546c5816100422ba202ac0510eb20154574802704ee2dea02ac04f04ea023417e823d03fa45e465c40518006014402a82e50042384497a8d8b073e0e6c97083ab0a3e003a02ac00318ca20543f48ae9004e2dec0f0827500aa410c8ef8d8b0e961a042e1871b009a153c304901f0c3a32e434d8507118235ea02acb7b15d207f40018c6504ea0784821896b1b1632e434085c303a10146632833d1c822ba41fd804f804e2dea026c5d30bb605ba020c34307f500fe1788748807b0d0c019403b97e216345fb40398b3200ca01acc5d0b1a318a012c4d1020500760138b38802b009c58840138ca20c244af91210d92177c023821d0f6d001e1bb80328007000c2cb80068007003c001803300260dd41be8007080e3caa009c007021a000c0198de306e2376a001c0131bce376c01980031bae0dac0cd8de28007004c6f380030c9611ec00a92d11b75005632580131bb6016c6e780070d161a4400a801d076e01341d8861b1bc60d4c01280351b86377c1e38dcf0006001c302862f0d2200e41548dcb0b7a03e40498743031a374a01cc003000e1814349869104360c8c11881a9030a001200ec0131b66373c00386051b8600d43c840158b02001a009c033002a004c00e837906de066c795401d8066004c00180070c9200f47758f150a1a032c30a84a709623c8c21e845b026e090c1eb8e4f1e8639d4001801d02ea382a00ec69100f605cc1e04015802a3cbc8cb851100050056019800306e60054288803306e600540018649094e12c422d80391cb200cc1b980070d161a4430d864b003a000c24b81371d860ae410f8f0b0aea06f4163403980660dcc00a83b700061924258864b08f61a4c01c822d225100e61db80c5075219242588137096600e446f8e128073031409b87fb0f1a48940ab8168802b000c003862b0c623d1477b83dd080e0ea41db80cb1e7a386401c808b08ce432c25983190ff5004e98b814a8007001c086803f1bb6378c00380031bae0dac0094003802a00fc6f3803b1b76054c6f18deb0796009400386050c9619241c384b108f6140c8ce83f91ba61e4c6e38191000500fe01f80070c0a192c31586490c62015424b804100a20164009836906e60de401e847b08c23ccc77684b1233a0f2c2818f05009e0fe202ccf2b00263d241ea8ef3092e192c1b4836f1e3211ec8ce81491d863c2c14c81f524660d4474f4051807e0104315863102a6118201fc0070b2e00fa027c7930482005a01fc03b002a192401f8dbb1bce0544256403f8066192427884ad02a239641b98e528077005400386490b2e00cc01d804f007e13c2027c03b000e165c00a86491bce00fe0ad84ac807b3c5478c83731bad00ee08b8040806b08fc6e34025892e033c6e7401588da01e2009c5970065001e0438015006a001c761801300fe19240288e9e800f01fc0198587002a001c30380350026125c02a807f0c9200f403386d30db248743a180251d9e3aa411f81c503820a640588311063e031c788804f002e1bb40938f531cc2066403a8365087a01f47a74025892e)))) (q (q (ReplayFast.packedGroup 6 0x10ec010833d0d06003c0048a95006a31cc35487b10b9200ea01ad2bd100a1b2c00481bb014a308c638811322d1007e00781b5091a4af43ff8747004e03c2001c00f004e390401a8a63000603b400f820b20560984022c1bb0205007e013800301da007c720803514c60b1407f826109ba15ec04440358052003c00f8027000603b401a84d520ee082c29c8a6b003e003c00191cb006b009c0768037041600d40228489091a06ec210803301823a0c00c4037a1fe482c2e08539058a16443ca80b91f4215ec00a8237080a017c14383a1065218dc26587dd055e0ae48584035a38e201436587ff0fb21d6487f920b004e16742eb860907d206ec00c877900a615ec01b828503fa4b7459e8625164e45e459d401f801e00242358027000603b401a8b25003e2ce41768349170a1344010807d1609007e01a86ad003d00d601380ed0012082c2eb830903762ce41768b2480070024007858d08d61aa401384d100421724592800314462ce2012d03d004100267208008803f0b7c03a4017898e0082004c105004e005c0048035257a3dcc404904b01d9005e004800f006a005c95e87ff0fb20094010801f1d72009c076817b1631007e0138009004a008400b801f257a1ff48b887ff0fb200d40768b19040a058459d820b0a7e2c141d082b10ba61914984830909aa0b9c11284ca802f3dcc004c009004e297c544801f0ca2040c01582b9134100260138035003e4af43ff87fd0eb245c40048a5d01da0bb405392ef0ca2081445285d314d2082c582853f00423b7c25b927e80134af4404874d063619b401a801f257a1ffc3a387fd22e23b5c51181dd153621941028a970ca207943e2826504ba005c8ea869b05ea17742c3803305720cfc004820f00fe3db200bd2bd10121d3418b80350cda003c281801f257a1ffc3a38ed714462a6c12e826510ca07740f288050d961f1417a86990c12005c1e5879303be0ae4004807f051e09e40f3833f07e901fe0838a8c806b009c03f8035257a1ff475b87d90f8a003c0418a9910ca29745468651245a45ac27a833d06820d1413c81f30ff1020e03f8035257a1ff40138a231512297c55681030ca20bda03fc027001e3adc13b80350fb21f14105922d067a1fe41c684451cba16045934035801e16fc3408035080e043a03ec5d3014d01e61708027171601e46658c750f6a08ec57c80791996009c5c582ed04ea01f46d380b5032636a42c083b480fb02f46b28c750cb601e466582ed00fa1f2434f407d804e2e2c13a807919960bb432d84b313021354274807d0e8e1d64147828d22f20b5406d8047038e05740b284c909961c3c20781b90fea14cc1d08da680fb01e42378cca80f306ec830407783c207c2034c0691956165403b4069801e01dc03e803300f2329404182bd0b0a01fc0344083940201dc352807d0066009c5998079194a040c3ce81e109a22a8c0108683008101fe156808280fb166403b40798b1e01de03c8cad00ee280415c801480f332b42c88ca5004e2ccc7b992bd15461ffc3a3875901a6307203bc02716664af43ff87470206041c2728c1c8007000c126407580060cd2039c00311810046001801080cf000c080406580060a2a02ec0030749014600182568093000c18e404180064b6a01dc00307d500e600180ee806b000c755402f80920e7200ec52d257a2014365829916fe17540a684c5038e02b40678179059d005600a80bb001d00560178021002a390400e84d1257a2014365803517be29dc00782c5049224142bd8bda806b0054017802109a2003c32882c5035a0922017c0150af6007400a8539005a0e8400785cd0be20e8c155817f065604b200ec58d002b007c043810500661c940178015020a00cc392802f003a00cc3928ddc805f194401a802f17b23774081403593be3774502402fa38e1ffc3a3802b20aa2e92014c4d1004300842c78105007200a400180650066041401c8cb1004209141a1803b006a2ed432e83ef195e1a9460f82f9036232d4340802f0b862a948468041166900ee0828039007600a60148cb68077041401c8cb1004200ec2c28cb2807700840828039048a01940198343034100e6013803b007201445b94039804e00ec010812f007600842ca8b7900ba020c01c405d80760bb4590405b8bae082a01dc00f036a019c01a805b0c0a163401d80751a55016e010806700ba016c2bb807280b7017402d8067013a00842bb8d2a80bb00d402e80771a6234b40c18bd480ef019c01a805d00ea00ec5f986590bb6047c5d04075813a016a033c05d00b600840f0802900ce01d43ce803880eb0174698815f1a5900fe01f8e7880e700d45f8406d84e60bc4911405d801e014402e8ae10042019c571802915ce00e404182ed1521019e2c2802080bb00d402e40658b32008202ec00300421a9418892db0dae22da02dc05b13520084031805d03c213bc1308595147501760a3802080b70b9420a806280a3163c010403585760082014c5950043008402e80291ee6016a014c0290b1a01740288035040200840828cb1004e25945b940358052181401a405d9c822a440828aa514460082028c021020a390402880651549014601092bd0052019c2c6805d0b7e1a04082800f1ee610240288b2080cf00840828cb51446318202ec1051962109462e405194462cd2014ce410051) (ReplayFast.packedGroup 6 0xd405080290032040c02e865d00360b9401581fd0466000c3d5402b894245e200dc01b00b500a60508045006a014403a804f00be00ac01480550cba13440028015012a01fc0614005851201ac2e180cf0156019c0ae80051c1a02a403c4067819e170c01080d10c82035a015c04500a201d401a80a1009e019c01580b509a202e2033c0750142017c26880671aa9017e049805f00a6197405a80150b86134403580cf015a176c796806f00f2057429c80d70041013e0508045006a014403a807d0126017c32e804f102a03f445280ad002a1344035407d814200d411d8050806b01440228037013200d4050801b1c8200ea00dc8c904c2006c03c405180a2009c0454051804e0142035c5c3019e14fc3c385bd0ba607f416640678cba1da43b3875922e2460c45188a502ba13540894051808a075c0468083010a13447208101003a197408f4045801e019c01380450106014402d84330059014602280270106163403c807d03c20d8c016404580ce009c0228e41003a022c17684d100a2029c26a80cb0136104432d81150d3e205c3b9844f0b2e034c03540a7880e17242c68079030205dc6aa83bf00421da41c680150fb21112022c58d00f2019c03e80450e961d1c38d87691aaa0474966803a808b029c02284e4814f047401d858d00f239ac022c1070089019e013808d0132040c03e800f0b1a01e426880c700ce0fec029407d814e01f40298123020501f60538027011a040c19e807d013204243a5872309a2003c2e484030ff21634087838d00f2111400a41098232477a053c027021200b404182ed0866016c2c6807903c217248ef896b0e961d140fe80a70e3645c417f407d807a01f2091c00f023b019c26880c68233078403e41098b1a165c084411588ea0112028c4d1001e031c028411380420052088c5390d02033c0128bf506ba035c0e980c90221043e06783bc821b196402140bf84e6197427c40058a72057406780cd1b9a15940fe85d3000a0fc48c380251f6901ce04181d7003a01cc046826105da1344080823480e7007400985c3017e01cc0074109807a01e205fc01d0d02004e00980be8203075c2e980130bb602b406787868043033c0104033870200ca07fc3ed006503e61b8803281eb0dbc01940f386e600ca078c37500650186030803281df0dec01940ed891600ca075c3ef0065039e1b6803281b70df401940d988fe00ca069c35900650086265802081a3133401040cf87420082066c16b0041032e27680208193108401040c78d060082062c1fd1b9902fe0458015017e003a061c04300f102fe0eb805903760232059c1e101d2174c97981fd22ca02cc180873681771dec40b88a480ff0a444b4407d8b1a01e203ac27504e600d2035c581015901160da806a8037006c021c57b0159005605d804500fa008400a807f001e010c1768683002a01fc05f80750b1a014403c82e30416078429e40bf802a01fc13083150ece45c43bf80ad004e082c27781e1017b15ec03c40bb8712005403f8433008501f6268807c8007000c07a4079800601e2026c0030099025e00180968173000c066406b800601aa05bc003026502c6001811c815f000c08a40ad80060ed2054c0032109029e0018130814b000c35d40a18006357204fc0031235026e0018b6e8133000c61540938006335a046c0031681022e0018b2c810b000c58b408380062d8a03fc00319a901f60018d4e80eb000c6d8405f80062f0202ec00317c1016e0018ad080ab000c581405380062ac2022c0031601010e0018c7e8077000c54e40378006320201ac003175900b60018c4c8057000c54340298006305a00fc00315b900760018a6e8033000c6a84015800606ec110401380b6075a004c4c90041000e720800f001200a400984d50006007c2c680368027007c001853914d61e3a001c009003e000c00980188007002400f801305324af43fe9171100a1b2c39087ff0e8e1944004801f0b1a000c2688021002a00740158a9b10ca2a642bd902b20ee22947f38a9704ca0f2c17a8b7f037e184a015d2bd0ffa45c43ff87d9005623d463e85cd0af631e40218fe30c6e1904322842903fa1e54142809880574af440286cb120a0984815857b18ed007695e87fd22e2201436586511512234c6138c29205641dc4528fe704b6098c09a40158012134401092bd0ffe1ff43a38651003e163400191df09ca00ac5118431086a15ec228802d002a2ab400e8aaa805b333c2968cd2802b0a8c15c8a0880271ab426880210d060a9a004c045003e1634004801f0af610740538c4b06120bd4179878f257a201436587210ffe1f6418880190532194480f84370c1221ac5658acd03fe14b43098dc90b45002600f858d000600242ce86810b8214e43e887950076471c40287fd0d961e8c00a8053006615ec0168035046e01741ae83a1004201540098c470bb6106480f8ac280ab352420c8d268077007c2c6803b00a9014e2c8801e8077007c2e085390f2a1f44340847d002a4af440286cb0af600b411b803500ba2b0c09189051a4d00d600f857b257a20143658003050a07f44b28c47151a24146254015803e164400a401f804e041400f80091936288c10c401f801e06ec001800f003e041c0138009036a27cc5118346803f4af43ff874700061394394828f05261894313801f09a2)) (q (ReplayFast.packedGroup 6 0x21c00c805f144a078402089a48007008400386bf002a008c00b80190006006c01e80088037000402580e9008241ec53b40038002008c0108013002e00640078003009600a482a874b0e8a1b2c8b886091ca2227a001c0070026005c00d80150026005c0438019020e027400182611c8229fa001c0210d7e000a004c107034e189c0044007800a005400c800701da009400a800701da004c00b8087006600d6021805b0a0900ce0008659007a149496781a10f8603e410140258026005c0438019004a278a003c0050026005c0038d4317be14940a78e41159d001e02580150026005c003801b81aa2f62003c059000d006600880350031001e0d580070b69006600c80150112021c07680c08033008400c8017000a004400d91ef222e00cc01a8a6904c22e3a01ac0170036006400087c91e6d00ce00b801b004247bc87a90dd038a445c11f8fcb0022001400a821b0bda1c54944921d0102000489d808f0b3a0124103833b041a443a00cc013006a003c0298019000a00dc010801100720684728819e8033004c01a804b002a00f2001c0510042419c00c8002804b00ec012845700c50096525803b007e26ca000c015002e00042f085db010e0014009810b13c6304c6048bdf020e00f403b8a85001701540074001804e002c00085db000a00da005c0010bc2009c10585db004a00140078b6109a2002a012c001004e021c060801505e2176c0028b6d02420364069848f0765002e06580248003196413980010a4a0084028800b05e20ee490281171a520c5c26a87690fea103c22384650099002e01080010a4a09cc14c85db0cb200cc68f87f50e8a1d440028067054a002c08b91b723de03ec09d40338096000413980088017021c002803a801310c421780dd051d00062ed800b0026000413985db00124684019804680130bc43ab86590002157c03682f10bb61f242d6804709aa0bc413992b71ce605743b487f5097e103c0044047800a31ca019c7510ea61d1c3ac876b045100062ed80010017004c0028044800309cc2ed85eb0cb20bc401980570002002c048906b0f721d4c0f5876b0e3218f418a40338bb601ac034804f05e209cc2f485eb0cb20ee48d092050abe07bc2b181171a5213540c783170ed21dac3a387f50ee20a3c736840f01be011c0f584650e2a11b407286f903aa07ec9238061065a00ca035c2730bb60014009808705e20eec5254069800a004c6b1404d809a19642f585db05e23cb403483b9240a07bc29282730bc20c5c6948769031e1d1c3ac87f5051e037c0028c59097e03da034c2f1017d01968a381e1020e038a024c0650092036c07c8fc680cb3f2489880f1227101267e580f32265000e0248069000603d4032406981ce03bc7de40499f76446c078911e8047014c007401980460064959402380460a54024400380e2000a033c10519ed01962268002801b0034001405f820a046a02ec1050279016e082885c80b304141ec40558fce000a029c6a50005014633b8002809f1994001404d820a01a2025c105020501160828cc880870414502403b820a282a01cc105167500de0828b3e806b041459c4031820a281a017c105198900b60828bba805704144e94029820a2ee2010c67f0005007e0828aaa803b0414557401b820a272c58340198aae00e200bc2bb000500562cc80028027163c00140118b0a000a002c5950007003c0dd80450032009c72080731c82004c2e18019008a09d400a800300b6014c05784d1019e04445fa8565003e07f42e9865b0d1245e2001c013002a14e472080450b861a0400c80050006006c08184d10af6033c088806701ae2fd4066819d002e18dc19382b90021006e176826111c608d43b4804d0eb238ba00ace4100f200540f080af00b6011400c827500260014268801b015a019c0d5815d087215c200dce4100b6134400780af0026006400d845300d500567208079003209d400985c30006477c94d87450e8e02b46fd87690cd214fc00a84d1019e37341ae806503fa00c406487c1119605741738021064e0ae498140159c820064002810311c6016a009ce41002a009c00c800500060a64022801d002600a40158527017900ae00c80050bae016404f802f017900a613a8015040202b4052852d060a258c168918f0fb61f6403c91af0eee1fa48ef81d90b22182c304826301fe37c4309401d802a009c00c800500b6014c00e8275005202b42968659222620543a387f508621392014c0050032016c013801d09a209d405780290036003a014c57b003e01e4208865b0a4e02ea00dc0af004e007400c80030572032406580b102da002200cc027005a026402280050006022c720803b0032025c00d857b01d201e200dc01501320a64056852d120a1fa43f584d10fb21ddc7f18e5d0c2e04a430940198076022c04c801900f6006c05685db01d201e429c8261120a1fa42688735019e0314113401b8b86026401d801b0115006601d8099011600642e1801b8af602cc03c40198b8602b42ed80e900f214e405185f109a2033a002c045009601140498019006e02dc01b801b002a09d42e1800522f249e40fe815d09a2033c6dc8066800b00dc11d801b002a09d4144875b235e477c26880a9000a043403c401b84ea0a2411d805522be499c10080a90eba01e43918fe30085000e028804500ea) (q (ReplayFast.packedGroup 3 0x21c7208001003202744d7400780460102001c0230006012c0008019004200440438017002a00c4016803d01da038435f8041003d000e0008011005d00060098017003200840118015000a001c35f8003001200046048bdf020e00f403b8041150900060018021000e1afc00280150046004c00c80010096011401e80e100820072000c00120f500260018005002a004c00b8087003228ac4f18a4b007a154472089b2800700540098017010e00640008003001200ac4ef80e9001a003a004c009000600540098017010e006401a8017010e00f479681ab03420034075805c8013000c0008021000e1afc0118013002e) (ReplayFast.packedGroup 2 0x2a009c0098011000e0004001801717b641ec002800300022f6c1788d3f0032352420e88c900162b2a003c017010e00640018001000e291c04e8c04800f021c00c8001007a002426880c7000e01945404009807a006400485531cd9002600c81e10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36609 : (runProg 6 (evenMask 217) (s36609,get4 s36609 0) p36609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h78 h80 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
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
  have good : Claims4 f s36609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,Z6895,(R u1 Z3 1)⟩,⟨Z1032,Z4829,Z1032,Z1032⟩,⟨(R u102 Z2067 102),Z5491,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2876 u127 127),Z6056,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4240,(R Z7155 u99 99),(R Z270 u38 38)⟩,⟨(R u121 Z1270 121),Z5217,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,(R Z5584 u93 93),Z2252,Z2252⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6284,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z450,(R Z4430 u106 106),(R (R Z7613 u83 83) u99 99),Z450⟩,⟨(R u63 Z1572 63),Z5308,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2453 u127 127),Z5685,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3428,(R Z6532 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4685,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R Z1842 u52 52),Z5400,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5826,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3649,(R Z6743 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3907,(R (R Z6985 u88 88) u99 99),(R u65 Z22 65)⟩,⟨Z1082,(R Z4859 u106 106),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R Z5514 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2941 57),(R Z6114 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4291,(R Z7222 u83 83),(R u7 Z316 7)⟩,⟨Z1361,(R Z5237 u106 106),Z1361,Z1361⟩,⟨Z2277,(R Z5614 u106 106),Z2277,Z2277⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6384 u82 82),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z503,(R Z4474 u106 106),(R (R Z7713 u88 88) u99 99),Z503⟩,⟨(R u80 Z1642 80),(R Z5332 u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2501 u110 110),(R Z5755 u106 106),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3501,Z6620,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),Z4771,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1905 102),(R Z5423 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5854,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3715,(R Z6776 u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3995 u93 93),(R (R Z7088 u82 82) u99 99),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z4885,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R (R Z5543 u93 93) u106 106),Z2196,Z2196⟩,⟨(R u121 Z2961 121),Z6172,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4338,(R Z7275 u99 99),(R u71 Z333 71)⟩,⟨(R u92 Z1432 92),Z5256,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2310,Z5635,Z2310,Z2310⟩,⟨Z3325,(R Z6428 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4570 u106 106),(R Z7800 u99 99),(R (R Z569 u16 16) u28 28)⟩,⟨Z1720,Z5350,Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R Z5775 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z6664,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z809 80),Z4790,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5441,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z2803 126),(R Z5968 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3764,(R (R Z6835 u68 68) u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z159,Z4042,(R Z7120 u88 88),Z159⟩,⟨Z1197,Z5196,Z1197,Z1197⟩,⟨(R Z2236 u99 99),(R Z5562 u93 93),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u57 Z3033 57),Z6230,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4391 u93 93),(R (R Z7539 u82 82) u99 99),(R u1 Z398 1)⟩,⟨(R u126 Z1544 126),Z5286,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2414,(R Z5667 u106 106),Z2414,Z2414⟩,⟨Z3375,Z6480,Z3375,Z3375⟩⟩,⟨⟨Z618,Z4614,Z7843,Z618⟩,⟨Z1788,(R Z5379 u106 106),Z1788,Z1788⟩,⟨Z2629,Z5803,Z2629,Z2629⟩,⟨Z3608,(R Z6719 u68 68),Z3608,Z3608⟩⟩,⟨⟨Z882,Z4809,Z882,Z882⟩,⟨(R u71 Z2018 71),(R Z5471 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2836 63),(R Z6008 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3821,(R (R Z6868 u68 68) u99 99),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z6900,(R u1 Z7 1)⟩,⟨Z1049,Z4834,Z1049,Z1049⟩,⟨(R u102 Z2072 102),Z5496,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6068,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4258 u93 93),Z7164,(R u78 Z290 78)⟩,⟨Z1288,(R Z5222 u93 93),Z1288,Z1288⟩,⟨Z2256,Z5591,Z2256,Z2256⟩,⟨(R u126 Z3199 126),(R Z6354 u82 82),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4442,(R Z7623 u83 83),(R Z462 u14 14)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5315,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2459,Z5691,Z2459,Z2459⟩,⟨Z3439,Z6580,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),Z4695,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1861 116),Z5405,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2703 116),Z5832,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3661,(R (R Z6750 u68 68) u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3935 u106 106),(R Z7009 u99 99),(R u65 Z26 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4864 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5518 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6126 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4299,(R (R Z7241 u88 88) u99 99),(R u71 Z320 71)⟩,⟨(R u92 Z1370 92),Z5241,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2290 u106 106),Z5621,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u126 Z3304 126),(R Z6398 u82 82),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z519,Z4482,(R Z7727 u88 88),Z519⟩,⟨(R u1 Z1663 1),(R Z5336 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),(R Z5759 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R Z6632 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4776,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u102 Z1951 102),(R Z5427 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2745 u61 61),Z5860,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3724,(R (R Z6810 u68 68) u83 83),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R Z7095 u83 83),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),Z4890,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,(R (R Z5547 u93 93) u106 106),Z2204,Z2204⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6190 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4354,Z7286,(R u7 Z338 7)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5271 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2344 u110 110),Z5640,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3333,(R Z6436 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z573 80),(R Z4577 u106 106),Z7812,(R u80 Z573 80)⟩,⟨(R u102 Z1739 102),Z5356,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2560,(R Z5780 u106 106),Z2560,Z2560⟩,⟨Z3566,Z6678,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z819 1),Z4794,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1984 7),Z5448,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z5980 u68 68) u83 83),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3780,(R Z6851 u68 68),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4206,(R Z7125 u88 88),(R Z166 u20 20)⟩,⟨(R Z1205 u20 20),Z5203,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2240 u99 99),(R Z5568 u93 93),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z3059 121),(R Z6242 u83 83),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4403 u93 93),(R (R Z7548 u82 82) u99 99),(R u1 Z405 1)⟩,⟨Z1554,Z5290,Z1554,Z1554⟩,⟨(R u63 Z2420 63),Z5672,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3384,(R Z6500 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z625,Z4638,Z625,Z625⟩,⟨Z1818,Z5385,Z1818,Z1818⟩,⟨(R Z2635 u52 52),Z5808,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3615,(R Z6725 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R Z886 u20 20),(R Z4814 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2030,Z5477,Z2030,Z2030⟩,⟨(R u63 Z2842 63),(R Z6016 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3827,(R Z6877 u68 68),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,Z6920,(R u1 Z14 1)⟩,⟨(R Z1070 u93 93),Z4840,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2086 57),Z5501,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2905 116),(R Z6076 u99 99),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4267,Z7183,(R u7 Z303 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5227 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2260,Z5595,Z2260,Z2260⟩,⟨(R u126 Z3204 126),(R Z6366 u82 82),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4455,Z7659,(R u78 Z478 78)⟩,⟨Z1606,Z5321,Z1606,Z1606⟩,⟨(R u80 Z2487 80),Z5696,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3446,Z6598,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),Z4703,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1893 u38 38),Z5410,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5840,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3670,(R Z6756 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3959,Z7027,(R u65 Z31 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4870,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u46 Z2143 46),(R Z5524 u93 93),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2952 121),(R Z6142 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4306,Z7261,(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5245,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2294 u106 106),Z5626,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3317,(R (R Z6406 u83 83) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z543,Z4498,(R Z7777 u99 99),Z543⟩,⟨(R u1 Z1674 1),(R Z5342 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),(R Z5765 u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3524,(R Z6640 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4780,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u102 Z1957 102),(R Z5433 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2757,Z5869,Z2757,Z2757⟩,⟨Z3752,(R (R Z6815 u68 68) u83 83),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4018,(R (R Z7100 u83 83) u99 99),(R (R Z87 u68 68) u82 82)⟩,⟨(R u71 Z1169 71),Z4895,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R Z5552 u93 93),Z2212,Z2212⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6204,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4362,Z7372,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1461,(R Z5275 u106 106),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5645,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3341,(R Z6448 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z579 80),(R Z4582 u106 106),(R Z7820 u99 99),(R u80 Z579 80)⟩,⟨(R u102 Z1757 102),Z5360,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5786 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3574,Z6700,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z828 1),(R Z4799 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1992 7),Z5452,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z5988 u68 68) u88 88),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3786,(R Z6857 u68 68),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4218,(R Z7145 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R Z5208 u93 93),Z1235,Z1235⟩,⟨Z2244,(R Z5573 u93 93),Z2244,Z2244⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6252 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4410 u93 93),(R (R (R Z7581 u83 83) u88 88) u99 99),(R u65 Z422 65)⟩,⟨(R u63 Z1560 63),Z5295,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2432,Z5676,Z2432,Z2432⟩,⟨Z3390,(R Z6512 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z651 u93 93),Z4655,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1823,Z5390,Z1823,Z1823⟩,⟨(R u116 Z2644 116),Z5814,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3619,(R Z6731 u68 68),Z3619,Z3619⟩⟩,⟨⟨Z935,(R Z4819 u93 93),Z935,Z935⟩,⟨Z2048,Z5482,Z2048,Z2048⟩,⟨Z2854,(R Z6028 u68 68),Z2854,Z2854⟩,⟨Z3832,Z6885,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R (R Z6952 u82 82) u99 99),(R u1 Z18 1)⟩,⟨(R Z1075 u93 93),Z4844,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2095 57),(R Z5509 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2921 116),Z6086,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4279,(R Z7210 u82 82),(R u7 Z308 7)⟩,⟨Z1341,(R Z5231 u93 93),Z1341,Z1341⟩,⟨Z2273,(R Z5610 u106 106),Z2273,Z2273⟩,⟨(R u63 Z3231 63),(R (R Z6376 u82 82) u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z496,Z4459,(R Z7704 u88 88),Z496⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5327 u93 93),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2497,Z5702,Z2497,Z2497⟩,⟨Z3491,Z6610,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4723,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u102 Z1899 102),(R Z5418 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z5845,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3703,(R Z6761 u68 68),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3986,(R Z7046 u99 99),(R u1 Z36 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4877,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u46 Z2154 46),(R Z5528 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2957 121),Z6152,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4329 u106 106),Z7271,(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5251,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u46 Z2300 46),Z5630,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3321,(R Z6420 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z548,(R Z4558 u106 106),Z7787,Z548⟩,⟨(R u65 Z1694 65),Z5346,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R Z5770 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z6654,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4785 u93 93),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u102 Z1966 102),Z5437,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2767,(R Z5960 u68 68),Z2767,Z2767⟩,⟨Z3757,(R (R Z6830 u68 68) u88 88),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4030,(R Z7104 u83 83),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1184,Z4901,Z1184,Z1184⟩,⟨Z2221,(R Z5556 u93 93),Z2221,Z2221⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6214,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4382 u93 93) u106 106),(R (R Z7505 u82 82) u99 99),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5281,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),(R Z5663 u106 106),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3357,Z6464,Z3357,Z3357⟩⟩,⟨⟨(R u92 Z588 92),Z4598,(R Z7827 u99 99),(R u92 Z588 92)⟩,⟨Z1773,(R Z5375 u106 106),Z1773,Z1773⟩,⟨(R u116 Z2598 116),Z5798,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3591,(R Z6714 u68 68),Z3591,Z3591⟩⟩,⟨⟨Z869,Z4804,Z869,Z869⟩,⟨(R u7 Z1997 7),(R Z5467 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2828,(R Z6000 u68 68),Z2828,Z2828⟩,⟨Z3803,(R (R Z6863 u68 68) u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4234,Z7151,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1245 57),Z5213,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,(R Z5578 u93 93),Z2248,Z2248⟩,⟨(R u116 Z3114 116),(R Z6268 u99 99),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z436,(R Z4415 u93 93),(R (R Z7605 u83 83) u99 99),Z436⟩,⟨(R u63 Z1566 63),Z5301,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2449,Z5681,Z2449,Z2449⟩,⟨Z3422,(R Z6520 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z683 78),Z4667,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1831,Z5394,Z1831,Z1831⟩,⟨(R u116 Z2695 116),Z5820,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3635,(R Z6739 u68 68),Z3635,Z3635⟩⟩,⟨⟨(R Z942 u20 20),(R Z4823 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2054 u38 38),Z5486,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2872 u127 127),(R Z6046 u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z3841,(R Z6890 u88 88),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z6896,(R u1 Z4 1)⟩,⟨Z1038,Z4831,Z1038,Z1038⟩,⟨(R u102 Z2068 102),Z5492,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2877 u127 127),(R Z6058 u88 88),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4242,Z7158,(R (R Z271 u14 14) u38 38)⟩,⟨(R u121 Z1271 121),Z5218,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2253,(R Z5588 u106 106),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6292,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z454,(R Z4431 u106 106),(R (R Z7614 u83 83) u99 99),Z454⟩,⟨Z1574,Z5310,Z1574,Z1574⟩,⟨Z2454,Z5687,Z2454,Z2454⟩,⟨Z3430,Z6572,Z3430,Z3430⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4686,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1844 u52 52),Z5401,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2700 116),Z5828,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3651,(R Z6744 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3915,(R Z6987 u88 88),(R u65 Z23 65)⟩,⟨Z1088,(R Z4861 u106 106),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R Z5515 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),(R Z6118 u83 83),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4294,(R Z7223 u83 83),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),Z5238,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,(R Z5615 u106 106),Z2285,Z2285⟩,⟨(R u126 Z3301 126),(R Z6386 u82 82),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z514,Z4477,(R (R Z7714 u88 88) u99 99),Z514⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5333 u93 93),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨Z2507,(R Z5756 u106 106),Z2507,Z2507⟩,⟨Z3503,Z6626,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),Z4772,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1911,(R Z5424 u93 93),Z1911,Z1911⟩,⟨(R (R Z2741 u54 54) u61 61),Z5855,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3716,(R (R Z6794 u68 68) u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R Z7090 u82 82),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z4886,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R (R Z5544 u93 93) u106 106),Z2198,Z2198⟩,⟨(R u121 Z2962 121),(R Z6180 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,Z4342,Z7279,Z334⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5268 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2336,Z5636,Z2336,Z2336⟩,⟨Z3326,(R Z6430 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z570 u28 28),(R Z4571 u106 106),(R Z7802 u99 99),(R Z570 u28 28)⟩,⟨Z1726,(R Z5353 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z5776 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z6672,Z3550,Z3550⟩⟩,⟨⟨Z811,Z4791,Z811,Z811⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5444 u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z5974 u68 68) u82 82),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3775,(R (R Z6836 u68 68) u88 88),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4191,(R (R Z7121 u88 88) u99 99),(R Z162 u20 20)⟩,⟨Z1198,(R Z5198 u106 106),Z1198,Z1198⟩,⟨(R Z2237 u99 99),(R Z5563 u93 93),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u57 Z3034 57),Z6232,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4394 u93 93),(R Z7541 u82 82),(R u1 Z401 1)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5287,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u63 Z2415 63),(R Z5668 u106 106),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3378,Z6484,Z3378,Z3378⟩⟩,⟨⟨(R Z620 u14 14),Z4622,Z7845,(R Z620 u14 14)⟩,⟨Z1789,(R Z5380 u106 106),Z1789,Z1789⟩,⟨Z2632,Z5804,Z2632,Z2632⟩,⟨Z3611,(R (R Z6720 u68 68) u88 88),Z3611,Z3611⟩⟩,⟨⟨Z883,Z4810,Z883,Z883⟩,⟨(R u71 Z2019 71),Z5474,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2837,(R Z6010 u68 68),Z2837,Z2837⟩,⟨Z3823,(R Z6870 u68 68),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R Z6910 u99 99),(R u1 Z10 1)⟩,⟨Z1050,Z4835,Z1050,Z1050⟩,⟨Z2073,Z5497,Z2073,Z2073⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6070,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4259 u93 93),Z7167,(R u102 (R u78 Z291 78) 102)⟩,⟨Z1296,(R Z5223 u93 93),Z1296,Z1296⟩,⟨Z2257,Z5592,Z2257,Z2257⟩,⟨(R u126 Z3200 126),(R Z6356 u82 82),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z465 u14 14),Z4450,(R Z7624 u83 83),(R Z465 u14 14)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5317 u106 106),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5693,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3441,Z6582,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4698,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1866 u68 68) u99 99),Z5406,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u116 Z2704 116),Z5833,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3663,(R (R Z6751 u68 68) u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3939,Z7012,(R u65 Z27 65)⟩,⟨Z1110,(R Z4865 u106 106),Z1110,Z1110⟩,⟨(R Z2131 u106 106),(R Z5519 u93 93),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2949 121),(R Z6128 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4300,(R Z7243 u88 88),(R u71 Z321 71)⟩,⟨(R u92 Z1373 92),Z5242,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2291 u106 106),Z5622,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u126 Z3305 126),(R Z6400 u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z529,Z4486,(R Z7769 u99 99),Z529⟩,⟨(R u1 Z1666 1),(R Z5337 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),(R Z5762 u106 106),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,(R Z6634 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4777,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u102 Z1953 102),(R Z5428 u93 93),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2746,Z5863,Z2746,Z2746⟩,⟨Z3725,(R (R (R Z6811 u68 68) u83 83) u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R (R Z7096 u83 83) u88 88),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z4891,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R (R Z5548 u93 93) u106 106),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6192 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4355,Z7287,(R u7 Z340 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5272 u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2345 u110 110),Z5641,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3335,(R Z6438 u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u92 Z575 92),(R Z4578 u106 106),Z7814,(R u92 Z575 92)⟩,⟨(R u102 Z1744 102),Z5357,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2570,(R Z5781 u106 106),Z2570,Z2570⟩,⟨Z3568,Z6680,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),Z4795,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z5449,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),(R Z5982 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3782,(R Z6852 u68 68),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4213 u106 106),(R Z7138 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,Z5204,Z1206,Z1206⟩,⟨(R Z2241 u99 99),(R Z5569 u93 93),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z3060 121),(R Z6244 u83 83),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4406 u93 93),(R Z7557 u82 82),(R u65 Z415 65)⟩,⟨Z1556,Z5292,Z1556,Z1556⟩,⟨Z2423,Z5673,Z2423,Z2423⟩,⟨Z3385,(R Z6502 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z629 78),Z4642,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1819,Z5386,Z1819,Z1819⟩,⟨(R Z2637 u52 52),Z5809,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3616,(R Z6726 u68 68),Z3616,Z3616⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4816 u93 93) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2035,Z5478,Z2035,Z2035⟩,⟨(R u63 Z2843 63),(R Z6018 u68 68),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3828,(R Z6878 u68 68),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z6927,(R u1 Z15 1)⟩,⟨Z1072,Z4841,Z1072,Z1072⟩,⟨(R u57 Z2089 57),Z5503,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2909 116),Z6078,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4274 u106 106),Z7184,(R u7 Z304 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5228 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2261,Z5596,Z2261,Z2261⟩,⟨(R u126 Z3206 126),(R Z6368 u82 82),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4456,(R Z7669 u99 99),(R u78 Z483 78)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5323,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2488,Z5698,Z2488,Z2488⟩,⟨Z3447,Z6600,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4710,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1894 u38 38),Z5412,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2709 116),Z5841,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3689,(R (R Z6757 u68 68) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3967,Z7031,(R u65 Z32 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4872,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u46 Z2147 46),(R Z5525 u93 93),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2954 121),(R Z6144 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4307,(R Z7265 u99 99),(R u71 Z326 71)⟩,⟨(R u92 Z1423 92),(R Z5248 u106 106),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2295,Z5627,Z2295,Z2295⟩,⟨Z3318,(R (R Z6408 u83 83) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z544,Z4502,(R Z7778 u99 99),Z544⟩,⟨(R u1 Z1677 1),Z5343,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2524 57),(R Z5766 u106 106),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3527,(R Z6642 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4781,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u102 Z1960 102),Z5434,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2758,(R Z5954 u68 68),Z2758,Z2758⟩,⟨Z3753,(R Z6821 u68 68),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z88,Z4022,(R Z7101 u83 83),Z88⟩,⟨(R u71 Z1171 71),Z4896,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,(R Z5553 u93 93),Z2213,Z2213⟩,⟨(R u57 Z3020 57),(R Z6206 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4369 u93 93),(R Z7379 u99 99),(R u71 Z364 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5278,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5647,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3351,(R Z6450 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u92 Z582 92),(R Z4583 u106 106),(R Z7823 u99 99),(R u92 Z582 92)⟩,⟨(R Z1762 u106 106),Z5361,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5791,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3575,Z6706,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),Z4800,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z5464 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R Z5994 u68 68),Z2825,Z2825⟩,⟨Z3787,(R Z6858 u68 68),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4221,Z7146,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),Z5209,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z5574 u93 93),Z2245,Z2245⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6260,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4411 u93 93),(R (R Z7598 u83 83) u99 99),(R u65 Z424 65)⟩,⟨(R u63 Z1562 63),Z5296,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2438,Z5677,Z2438,Z2438⟩,⟨Z3412,(R Z6514 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4662,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1825,Z5391,Z1825,Z1825⟩,⟨(R (R Z2665 u83 83) u99 99),Z5817,(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩,⟨Z3620,(R (R Z6734 u68 68) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R Z938 u20 20),(R Z4820 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2049,Z5483,Z2049,Z2049⟩,⟨Z2855,Z6030,Z2855,Z2855⟩,⟨Z3833,(R Z6887 u82 82),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R (R Z6964 u83 83) u99 99),(R u65 Z19 65)⟩,⟨Z1076,Z4845,Z1076,Z1076⟩,⟨(R u57 Z2097 57),(R (R Z5511 u93 93) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2928 u88 88),Z6092,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u7 Z311 7),Z4283,(R Z7211 u82 82),(R u7 Z311 7)⟩,⟨Z1352,(R Z5232 u93 93),Z1352,Z1352⟩,⟨Z2274,(R Z5611 u106 106),Z2274,Z2274⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6378 u82 82),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z497,Z4461,(R (R Z7705 u88 88) u99 99),Z497⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5328 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),Z5703,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3495,Z6612,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z742 71),Z4768,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1900 102),(R Z5419 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2713 116),Z5847,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3708,(R Z6763 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,Z7048,(R u1 Z37 1)⟩,⟨Z1129,Z4880,Z1129,Z1129⟩,⟨(R Z2160 u58 58),(R Z5529 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2958 121),Z6160,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4330 u106 106),(R Z7272 u99 99),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5252,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 Z2302 46),Z5632,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3322,(R (R Z6422 u83 83) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z550,(R Z4562 u106 106),Z7793,Z550⟩,⟨(R u65 Z1695 65),Z5347,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z5771 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z6656,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4786,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u102 Z1969 102),Z5438,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2769,(R Z5962 u68 68),Z2769,Z2769⟩,⟨Z3760,(R (R Z6831 u68 68) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R Z7106 u83 83),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1186,Z5193,Z1186,Z1186⟩,⟨Z2222,(R Z5559 u93 93),Z2222,Z2222⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6216,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4383 u93 93) u106 106),(R (R Z7532 u82 82) u99 99),(R u1 Z392 1)⟩,⟨(R u126 Z1539 126),Z5282,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 Z2407 63),(R Z5664 u106 106),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3359,(R Z6468 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u92 (R u80 Z591 80) 92),Z4602,(R Z7829 u99 99),(R u92 (R u80 Z591 80) 92)⟩,⟨Z1779,(R Z5376 u106 106),Z1779,Z1779⟩,⟨(R Z2611 u82 82),Z5799,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3593,(R Z6715 u68 68),Z3593,Z3593⟩⟩,⟨⟨Z871,Z4805,Z871,Z871⟩,⟨(R u71 Z2007 71),(R Z5468 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2830 63),(R (R Z6002 u68 68) u99 99),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3805,(R (R Z6864 u68 68) u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z247,Z4235,(R Z7152 u99 99),Z247⟩,⟨(R u57 Z1248 57),Z5214,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,(R Z5579 u93 93),Z2249,Z2249⟩,⟨(R u116 (R u92 Z3115 92) 116),Z6272,(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨Z440,Z4421,(R Z7607 u83 83),Z440⟩,⟨(R u63 Z1568 63),Z5303,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2450 u127 127),Z5682,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3424,(R Z6522 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z686 78),Z4674,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1833,Z5395,Z1833,Z1833⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5821,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3642,(R Z6740 u68 68),Z3642,Z3642⟩⟩,⟨⟨Z943,(R Z4824 u93 93),Z943,Z943⟩,⟨Z2055,Z5488,Z2055,Z2055⟩,⟨(R Z2873 u127 127),(R Z6048 u82 82),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z3854,Z6892,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z6897,(R u1 Z5 1)⟩,⟨Z1044,Z4832,Z1044,Z1044⟩,⟨(R u102 Z2069 102),Z5494,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2878,(R Z6060 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4246,Z7159,(R u102 (R u78 Z288 78) 102)⟩,⟨(R u121 Z1276 121),Z5219,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5589,Z2254,Z2254⟩,⟨(R u126 Z3195 126),(R (R Z6350 u82 82) u83 83),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z455,Z4434,(R (R Z7615 u83 83) u99 99),Z455⟩,⟨(R Z1600 u93 93),(R Z5313 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u46 Z2455 46),Z5689,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3433,(R Z6574 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z705,Z4687,Z705,Z705⟩,⟨Z1855,Z5403,Z1855,Z1855⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5829,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3654,(R Z6745 u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3923,(R Z7002 u99 99),(R u65 Z24 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4862 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z5516 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),(R Z6120 u83 83),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4295,(R Z7226 u83 83),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),Z5239,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2287,Z5619,Z2287,Z2287⟩,⟨(R u126 Z3302 126),(R Z6390 u82 82),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z515,Z4478,(R (R Z7715 u88 88) u99 99),Z515⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z5334 u93 93),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u57 Z2509 57),(R Z5757 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z6628,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),(R Z4774 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,(R Z5425 u93 93),Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),Z5857,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3719,(R (R Z6798 u68 68) u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3999,(R Z7091 u82 82),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z4887,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,(R (R Z5545 u93 93) u106 106),Z2200,Z2200⟩,⟨(R u121 Z2963 121),(R Z6184 u83 83),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4346,Z7283,(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5269 u106 106),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2339,Z5638,Z2339,Z2339⟩,⟨Z3327,(R Z6432 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4574 u106 106),Z7808,(R (R Z571 u16 16) u28 28)⟩,⟨Z1732,Z5354,Z1732,Z1732⟩,⟨(R u121 Z2550 121),(R Z5777 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z6674,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),Z4792,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,Z5446,Z1977,Z1977⟩,⟨(R u126 Z2807 126),(R (R Z5976 u68 68) u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3776,(R Z6848 u68 68),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,(R Z4197 u93 93),(R Z7123 u88 88),Z163⟩,⟨Z1202,Z5199,Z1202,Z1202⟩,⟨Z2238,(R Z5564 u93 93),Z2238,Z2238⟩,⟨(R u121 Z3047 121),(R Z6238 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4399 u93 93),(R Z7542 u82 82),(R u1 Z402 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5288,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u63 Z2417 63),(R Z5669 u106 106),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3380,Z6492,Z3380,Z3380⟩⟩,⟨⟨(R Z621 u14 14),Z4630,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1790,Z5383,Z1790,Z1790⟩,⟨Z2633,Z5805,Z2633,Z2633⟩,⟨Z3613,(R Z6723 u68 68),Z3613,Z3613⟩⟩,⟨⟨Z884,Z4811,Z884,Z884⟩,⟨(R u71 Z2023 71),Z5475,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2838,(R Z6012 u68 68),Z2838,Z2838⟩,⟨Z3824,(R Z6874 u68 68),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z6912,(R u1 Z12 1)⟩,⟨Z1053,Z4836,Z1053,Z1053⟩,⟨Z2081,Z5499,Z2081,Z2081⟩,⟨(R (R Z2902 u54 54) u64 64),Z6072,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4263,Z7169,(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5225 u93 93) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2258,Z5593,Z2258,Z2258⟩,⟨(R u126 Z3201 126),(R (R Z6358 u82 82) u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4451,(R Z7627 u83 83),(R u78 Z472 78)⟩,⟨(R Z1604 u127 127),Z5318,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2485,Z5694,Z2485,Z2485⟩,⟨Z3443,Z6584,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),Z4699,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z5408,Z1871,Z1871⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5835,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3665,(R (R Z6753 u68 68) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3947,(R Z7017 u99 99),(R u65 Z28 65)⟩,⟨Z1112,(R Z4866 u106 106),Z1112,Z1112⟩,⟨(R u46 Z2137 46),(R (R Z5522 u93 93) u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2950 121),Z6136,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4301,(R Z7244 u88 88),(R u71 Z322 71)⟩,⟨Z1386,Z5243,Z1386,Z1386⟩,⟨(R Z2292 u106 106),Z5623,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u126 Z3306 126),(R Z6402 u83 83),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z540,Z4490,Z7771,Z540⟩,⟨(R u1 Z1668 1),(R Z5338 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),(R Z5763 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z6636 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z791 80),Z4778,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u102 Z1954 102),(R Z5429 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2749,Z5864,Z2749,Z2749⟩,⟨Z3726,(R (R Z6813 u68 68) u83 83),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4010 u106 106),(R Z7098 u83 83),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z4892,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2209,(R (R Z5549 u93 93) u106 106),Z2209,Z2209⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6200,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4357,Z7289,(R u7 Z341 7)⟩,⟨(R u92 Z1443 92),(R Z5273 u106 106),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2346 u110 110),Z5643,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3337,(R Z6440 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z576,(R Z4579 u106 106),(R Z7818 u99 99),Z576⟩,⟨(R u102 Z1750 102),Z5358,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5783 u106 106),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3570,Z6688,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),Z4796,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),Z5450,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z5984 u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3783,(R Z6855 u68 68),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4214 u106 106),Z7140,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u20 20),Z5205,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2242,(R Z5570 u93 93),Z2242,Z2242⟩,⟨Z3071,Z6248,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R Z4407 u93 93),(R Z7561 u82 82),(R u65 Z418 65)⟩,⟨(R u63 Z1557 63),Z5293,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2428,Z5674,Z2428,Z2428⟩,⟨Z3386,(R (R Z6506 u88 88) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z632 78),Z4650,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1820,Z5387,Z1820,Z1820⟩,⟨(R Z2638 u52 52),Z5811,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3617,(R Z6727 u68 68),Z3617,Z3617⟩⟩,⟨⟨(R Z888 u20 20),(R Z4817 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2036,Z5479,Z2036,Z2036⟩,⟨Z2848,(R Z6020 u68 68),Z2848,Z2848⟩,⟨Z3829,(R Z6880 u68 68),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,Z6928,(R u1 Z16 1)⟩,⟨(R Z1073 u93 93),Z4842,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2091 57),Z5504,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z2910 116),Z6080,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4275 u106 106),(R Z7203 u82 82),(R u7 Z305 7)⟩,⟨(R u92 Z1317 92),(R Z5229 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2262,(R Z5608 u106 106),Z2262,Z2262⟩,⟨(R u126 Z3208 126),(R Z6372 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z490 u106 106),Z4457,(R (R Z7698 u88 88) u99 99),(R Z490 u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5324,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2489 80),Z5699,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3488,(R Z6602 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4714,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1895 u38 38),Z5413,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5843,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3691,(R Z6759 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3982,Z7044,(R u65 Z33 65)⟩,⟨(R Z1126 u88 88),Z4873,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u46 Z2149 46),(R Z5526 u93 93),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2955 121),Z6148,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4314 u93 93),Z7267,(R u71 Z327 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5249,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u46 Z2297 46),Z5628,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3319,(R Z6414 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z545,Z4506,(R Z7779 u99 99),Z545⟩,⟨(R u1 Z1678 1),Z5344,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2525 57),(R Z5768 u106 106),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3528,(R Z6644 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4782,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u102 Z1962 102),Z5435,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2761,(R Z5956 u68 68),Z2761,Z2761⟩,⟨Z3754,(R (R Z6822 u68 68) u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R Z7102 u83 83),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),Z4898,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2216,(R Z5554 u93 93),Z2216,Z2216⟩,⟨(R u57 Z3021 57),(R Z6208 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4371 u93 93),(R (R Z7489 u82 82) u83 83),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5279,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z5648,Z2401,Z2401⟩,⟨Z3352,(R Z6452 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u92 (R u80 Z584 80) 92),Z4590,(R Z7824 u99 99),(R u92 (R u80 Z584 80) 92)⟩,⟨Z1768,(R Z5373 u106 106),Z1768,Z1768⟩,⟨(R u116 Z2587 116),Z5794,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3579,Z6708,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),Z4801,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R Z5465 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,(R Z5996 u68 68),Z2826,Z2826⟩,⟨Z3789,(R Z6859 u68 68),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4222,Z7147,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),Z5210,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,(R Z5575 u93 93),Z2246,Z2246⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6262,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4412 u93 93),(R Z7601 u83 83),(R u65 Z427 65)⟩,⟨(R u63 Z1563 63),Z5299,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2440,Z5678,Z2440,Z2440⟩,⟨Z3413,(R Z6516 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4665,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1827,Z5392,Z1827,Z1827⟩,⟨(R u116 Z2693 116),Z5818,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3632,(R (R Z6735 u68 68) u83 83),Z3632,Z3632⟩⟩,⟨⟨(R Z940 u20 20),(R Z4821 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2052 u38 38),Z5484,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2863,Z6032,Z2863,Z2863⟩,⟨Z3835,(R Z6888 u83 83),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z6968 u83 83),(R u65 Z20 65)⟩,⟨Z1077,Z4846,Z1077,Z1077⟩,⟨(R u57 Z2099 57),(R Z5512 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),Z6100,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4286,(R Z7219 u83 83),(R u7 Z314 7)⟩,⟨Z1355,(R Z5233 u93 93),Z1355,Z1355⟩,⟨Z2275,(R Z5612 u106 106),Z2275,Z2275⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6380 u82 82),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z499,Z4462,(R Z7707 u88 88),Z499⟩,⟨(R u80 Z1635 80),(R (R Z5330 u93 93) u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2499 80),Z5705,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3498,Z6614,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),Z4769,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1902 102),(R (R Z5421 u93 93) u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2719,Z5848,Z2719,Z2719⟩,⟨Z3712,(R (R Z6772 u68 68) u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3993 u93 93),Z7049,(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z4881,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,(R Z5530 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2959 121),Z6166,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4331 u106 106),(R Z7273 u99 99),(R u71 Z331 71)⟩,⟨(R u92 Z1430 92),Z5253,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u46 Z2304 46),Z5633,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3323,(R (R Z6424 u83 83) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z555,(R Z4566 u106 106),(R Z7798 u99 99),Z555⟩,⟨Z1712,Z5348,Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z5772 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z6658,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z801 80),Z4787,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5439,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2770,(R Z5964 u68 68),Z2770,Z2770⟩,⟨Z3762,(R (R (R Z6832 u68 68) u88 88) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,Z7110,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1191,(R Z5194 u93 93),Z1191,Z1191⟩,⟨Z2225,(R Z5560 u93 93),Z2225,Z2225⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6218,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4386 u93 93),(R Z7535 u82 82),(R u1 Z395 1)⟩,⟨(R u126 Z1541 126),Z5283,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2409 63),(R Z5665 u106 106),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3372,Z6472,Z3372,Z3372⟩⟩,⟨⟨Z599,Z4603,Z7834,Z599⟩,⟨Z1782,(R Z5377 u106 106),Z1782,Z1782⟩,⟨Z2613,Z5800,Z2613,Z2613⟩,⟨Z3594,(R (R Z6717 u68 68) u82 82),Z3594,Z3594⟩⟩,⟨⟨Z873,Z4806,Z873,Z873⟩,⟨(R u71 Z2012 71),(R Z5469 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2833 63),(R (R Z6004 u68 68) u99 99),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3806,(R (R Z6865 u68 68) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4238,(R Z7153 u99 99),(R Z268 u14 14)⟩,⟨(R u57 Z1250 57),Z5215,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2250,(R Z5581 u93 93),Z2250,Z2250⟩,⟨(R u92 Z3116 92),Z6276,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z443,Z4422,(R Z7608 u83 83),Z443⟩,⟨(R u63 Z1569 63),Z5304,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2451 u127 127),Z5683,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3425,(R Z6524 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4675,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1836,Z5397,Z1836,Z1836⟩,⟨(R u116 Z2697 116),Z5824,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3644,(R (R Z6741 u68 68) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z1023,Z4826,Z1023,Z1023⟩,⟨(R Z2056 u38 38),Z5489,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2874,(R Z6050 u83 83),Z2874,Z2874⟩,⟨Z3858,Z6893,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,Z6898,(R u1 Z6 1)⟩,⟨Z1046,Z4833,Z1046,Z1046⟩,⟨(R u102 Z2070 102),Z5495,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2888,Z6066,Z2888,Z2888⟩⟩,⟨⟨(R u102 Z289 102),Z4247,Z7163,(R u102 Z289 102)⟩,⟨(R u121 Z1277 121),Z5220,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z5590,Z2255,Z2255⟩,⟨(R u126 Z3197 126),(R (R Z6352 u82 82) u83 83),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z456,Z4437,(R (R Z7617 u83 83) u99 99),Z456⟩,⟨(R (R Z1601 u93 93) u127 127),Z5314,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u46 Z2456 46),Z5690,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3437,(R Z6576 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),Z4694,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1858 116),Z5404,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5830,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3656,(R Z6747 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3927,Z7005,(R u65 Z25 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4863 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z5517 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6124,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4298,(R Z7231 u99 99),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),Z5240,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2289 u106 106),Z5620,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3303 126),(R Z6392 u82 82),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z517,Z4479,(R Z7723 u88 88),Z517⟩,⟨Z1659,(R Z5335 u93 93),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z5758 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R Z6630 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4775,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1923,(R Z5426 u93 93),Z1923,Z1923⟩,⟨(R (R Z2744 u54 54) u61 61),Z5858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3722,(R (R Z6802 u68 68) u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4001,(R Z7092 u82 82),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),Z4889,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,(R (R Z5546 u93 93) u106 106),Z2202,Z2202⟩,⟨(R u121 Z2964 121),Z6188,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,Z7284,(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5270 u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2342 u110 110),Z5639,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3328,(R Z6434 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4575 u106 106),Z7809,(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1734 u38 38),Z5355,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2551 121),(R Z5779 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z6676,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),Z4793,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),Z5447,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),(R (R Z5978 u68 68) u83 83),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3778,(R (R Z6849 u68 68) u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4199 u93 93),(R Z7124 u88 88),(R Z164 u20 20)⟩,⟨(R Z1203 u20 20),Z5200,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2239 u99 99),(R Z5566 u93 93),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z3058 121),(R Z6240 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4402 u93 93),(R (R Z7547 u82 82) u99 99),(R u1 Z404 1)⟩,⟨Z1553,Z5289,Z1553,Z1553⟩,⟨(R u63 Z2418 63),(R Z5670 u106 106),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3382,(R Z6498 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z623 u14 14),Z4631,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1791,Z5384,Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z5807,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3614,(R (R Z6724 u68 68) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R Z885 u20 20),(R Z4813 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2024 u99 99),Z5476,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u63 Z2839 63),(R Z6014 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3826,(R Z6875 u68 68),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,Z6913,(R u1 Z13 1)⟩,⟨Z1056,(R Z4839 u106 106),Z1056,Z1056⟩,⟨Z2083,Z5500,Z2083,Z2083⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6074 u99 99),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4266,(R Z7181 u99 99),(R u7 Z302 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5226 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2259,Z5594,Z2259,Z2259⟩,⟨(R u126 Z3203 126),(R (R Z6360 u82 82) u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4453,Z7656,(R u78 Z477 78)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5320,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2486,Z5695,Z2486,Z2486⟩,⟨Z3445,Z6592,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4702,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1888,Z5409,Z1888,Z1888⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5839,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3668,(R Z6755 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3951,(R Z7018 u99 99),(R u65 Z30 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4869,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u46 Z2141 46),(R Z5523 u93 93),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2951 121),Z6138,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4303,(R Z7258 u99 99),(R u71 Z324 71)⟩,⟨(R Z1393 u83 83),Z5244,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2293,Z5625,Z2293,Z2293⟩,⟨(R Z3315 u127 127),(R Z6404 u83 83),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z541,Z4494,Z7772,Z541⟩,⟨(R u1 Z1672 1),Z5340,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R Z5764 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3522,(R Z6638 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u80 Z794 80),Z4779,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u102 Z1956 102),Z5431,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2755,Z5866,Z2755,Z2755⟩,⟨Z3727,(R (R Z6814 u68 68) u83 83),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R Z7099 u83 83),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z4894,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,(R Z5551 u93 93),Z2210,Z2210⟩,⟨Z3018,Z6202,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4358,(R Z7370 u99 99),(R u7 Z344 7)⟩,⟨Z1458,(R Z5274 u106 106),Z1458,Z1458⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5644,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3339,(R Z6446 u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u92 (R u80 Z578 80) 92),(R Z4581 u106 106),(R Z7819 u99 99),(R u92 (R u80 Z578 80) 92)⟩,⟨(R u102 Z1751 102),Z5359,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5784 u106 106),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3572,Z6698,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z827 1),Z4797,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),Z5451,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),(R (R Z5986 u68 68) u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3784,(R (R Z6856 u68 68) u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4215 u106 106),Z7141,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1208 u20 20),Z5206,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2243,(R Z5572 u93 93),Z2243,Z2243⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6250 u88 88),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4408 u93 93),(R (R Z7579 u83 83) u88 88),(R u65 Z421 65)⟩,⟨Z1559,Z5294,Z1559,Z1559⟩,⟨Z2429,Z5675,Z2429,Z2429⟩,⟨Z3388,(R (R Z6508 u88 88) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z638,Z4654,Z638,Z638⟩,⟨Z1822,Z5388,Z1822,Z1822⟩,⟨(R u116 Z2640 116),Z5812,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3618,(R Z6728 u68 68),Z3618,Z3618⟩⟩,⟨⟨Z932,(R Z4818 u93 93),Z932,Z932⟩,⟨Z2047,Z5481,Z2047,Z2047⟩,⟨Z2852,(R Z6026 u68 68),Z2852,Z2852⟩,⟨Z3830,Z6884,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,Z6931,(R u1 Z17 1)⟩,⟨(R Z1074 u93 93),Z4843,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2093 57),Z5506,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 Z2916 116),Z6082,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4278,(R (R Z7208 u82 82) u99 99),(R u7 Z306 7)⟩,⟨(R Z1339 u82 82),(R Z5230 u93 93),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2263,(R Z5609 u106 106),Z2263,Z2263⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6374 u82 82) u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z493,Z4458,(R Z7701 u88 88),Z493⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5325,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2490 80),Z5700,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3489,(R Z6604 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4722,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1897,Z5415,Z1897,Z1897⟩,⟨(R u116 (R u84 Z2711 84) 116),Z5844,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3696,(R Z6760 u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3983,Z7045,(R u65 Z34 65)⟩,⟨(R Z1127 u82 82),Z4874,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2151,(R Z5527 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2956 121),Z6150,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4322,Z7268,(R u71 Z328 71)⟩,⟨(R u92 Z1426 92),Z5250,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u46 Z2299 46),Z5629,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3320,(R Z6416 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z546,(R Z4554 u106 106),Z7783,Z546⟩,⟨(R u65 Z1692 65),Z5345,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z5769 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,(R Z6652 u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4784,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u102 Z1963 102),Z5436,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2766,(R Z5958 u68 68),Z2766,Z2766⟩,⟨Z3756,(R Z6825 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4027,(R Z7103 u83 83),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1177 u83 83) u88 88),Z4899,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2219,(R Z5555 u93 93),Z2219,Z2219⟩,⟨(R u57 Z3022 57),Z6212,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z4374 u93 93),(R (R (R Z7494 u82 82) u83 83) u99 99),Z387⟩,⟨(R (R Z1471 u30 30) u61 61),Z5280,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,Z5650,Z2402,Z2402⟩,⟨Z3353,Z6460,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z585 80),Z4594,(R Z7826 u99 99),(R u80 Z585 80)⟩,⟨Z1771,(R Z5374 u106 106),Z1771,Z1771⟩,⟨(R u116 Z2589 116),Z5797,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3589,(R Z6713 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z4803 u106 106),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u7 Z1996 7),(R Z5466 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2827 63),(R Z5998 u68 68),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3801,(R Z6860 u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4230,Z7148,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5212 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2247,(R Z5577 u93 93),Z2247,Z2247⟩,⟨(R u116 (R u92 Z3106 92) 116),Z6264,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4414 u93 93),(R Z7604 u83 83),(R u65 Z428 65)⟩,⟨Z1565,Z5300,Z1565,Z1565⟩,⟨(R Z2448 u127 127),Z5680,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3417,(R Z6518 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4666,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1829,Z5393,Z1829,Z1829⟩,⟨(R u116 Z2694 116),Z5819,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3633,(R (R Z6737 u68 68) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z941 u20 20),(R Z4822 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2053 u38 38),Z5485,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2864,Z6034,Z2864,Z2864⟩,⟨Z3837,Z6889,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,Z6977,(R u65 Z21 65)⟩,⟨Z1079,Z4847,Z1079,Z1079⟩,⟨Z2105,(R Z5513 u93 93),Z2105,Z2105⟩,⟨(R u57 Z2940 57),Z6104,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4287,(R (R Z7220 u83 83) u99 99),(R u7 Z315 7)⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨Z2276,(R Z5613 u106 106),Z2276,Z2276⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6382 u82 82),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z500,Z4463,(R Z7708 u88 88),Z500⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5331 u93 93),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u80 Z2500 80),(R Z5754 u106 106),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3500,Z6616,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R Z4770 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1903 102),(R Z5422 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2735,Z5850,Z2735,Z2735⟩,⟨Z3713,(R Z6775 u68 68),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3994 u93 93),Z7050,(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z4883,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R (R Z5542 u93 93) u106 106),Z2194,Z2194⟩,⟨(R u121 Z2960 121),Z6168,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4334,(R Z7274 u99 99),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5254,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2308,Z5634,Z2308,Z2308⟩,⟨Z3324,(R Z6426 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z561,(R Z4567 u106 106),(R Z7799 u99 99),Z561⟩,⟨Z1715,Z5349,Z1715,Z1715⟩,⟨(R u121 Z2544 121),(R Z5774 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,Z6660,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z803 80),(R Z4789 u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5440,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z2800 126),(R Z5966 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3763,(R (R Z6834 u68 68) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z156,Z4039,Z7114,Z156⟩,⟨Z1196,Z5195,Z1196,Z1196⟩,⟨Z2234,(R Z5561 u93 93),Z2234,Z2234⟩,⟨(R u57 Z3032 57),Z6224,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4390 u93 93),(R Z7538 u82 82),(R u1 Z396 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5285,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u63 Z2413 63),(R Z5666 u106 106),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3373,Z6476,Z3373,Z3373⟩⟩,⟨⟨Z615,Z4610,Z7837,Z615⟩,⟨Z1787,(R Z5378 u106 106),Z1787,Z1787⟩,⟨Z2626,Z5802,Z2626,Z2626⟩,⟨Z3596,(R (R Z6718 u68 68) u83 83),Z3596,Z3596⟩⟩,⟨⟨Z881,Z4807,Z881,Z881⟩,⟨(R u71 Z2013 71),(R Z5470 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2834 63),(R Z6006 u68 68),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3809,(R (R Z6866 u68 68) u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4239,(R Z7154 u99 99),(R (R Z269 u14 14) u38 38)⟩,⟨(R u57 Z1254 57),Z5216,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2251,(R Z5582 u93 93),Z2251,Z2251⟩,⟨(R u116 (R u92 Z3117 92) 116),Z6280,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨Z444,(R Z4429 u106 106),(R (R Z7612 u83 83) u99 99),Z444⟩,⟨(R u63 Z1571 63),Z5305,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2452 u127 127),Z5684,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3427,(R Z6530 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4682,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R Z1839 u52 52),Z5399,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2698 116),Z5825,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3645,(R Z6742 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z1025,(R Z4828 u106 106),Z1025,Z1025⟩,⟨(R u102 Z2059 102),Z5490,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2875 u127 127),(R Z6052 u83 83),(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z3859,(R Z6894 u99 99),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36609 ok36609)
