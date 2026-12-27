import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s30201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 1053928083168247836) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1080992560946430024) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 7674728331454972461094) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 684626317392527492) (lf 16107266160) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 828759099600830600) (lf 123157382692916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 9150666053121420951658) (lf 7449747535) (lf 7449747535)) (lf 16712130791)) (node (node (lf 10134659219) (lf 8855256894083166552088) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1035927976699068470) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040033) (lf 7674728314962298044424) (lf 2040033) (lf 2040033)) (lf 3162391)) (node (node (lf 12416393365) (lf 819740898920677404) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651826838) (lf 125359358771296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 125909316706469) (lf 891813891221798932) (lf 125909316706469) (lf 125909316706469)) (lf 3457353))) (node (node (node (lf 1204359) (lf 864774700399067160) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 8633895976193365557292) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 123153758814284) (lf 15369543813) (lf 15369543813)) (node (lf 132507192090799) (lf 7674737344151785357360) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 702640716170477700) (lf 123154362794060) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131661) (lf 1008905279020531764) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 7010429355525432049672) (lf 16040845519) (lf 16040845519)) (lf 1941693)) (node (node (lf 10537312403) (lf 9150449835259330035736) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 1008906380545622070) (lf 3691421747) (lf 3691421747)) (node (lf 53332690001951) (lf 7010429357724455305228) (lf 53332690001951) (lf 53332690001951)) (lf 3195173)) (node (node (lf 10537361549) (lf 128653330300956) (lf 10537361549) (lf 10537361549)) (node (lf 16711688377) (lf 136355146301546) (lf 16711688377) (lf 16711688377)) (node (lf 16577847527) (lf 828752501456273430) (lf 16577847527) (lf 16577847527)) (lf 3178845))) (node (node (node (lf 2483134469) (lf 11543085067) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 94563100852268) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442438) (lf 8855446079352376918102) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194349) (lf 999913478834339920) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433739) (lf 1080989262411497483) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 8486529193584326639668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461298454544) (lf 6272631650169745866760) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260675)) (node (node (lf 47832447000599) (lf 8486529178191163850776) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740181) (lf 117660629778496) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321425) (lf 855785093665898508) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 1302683) (lf 1053928081825792028) (lf 1302683) (lf 1302683)) (node (lf 11732696719070564040734) (lf 8412679173491640680512) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 2040039) (lf 999900282413105174) (lf 2040039) (lf 2040039)) (lf 3506533))) (node (node (node (lf 73735) (lf 1053942375476805639) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 8634112148975479734316) (lf 11879637157) (lf 11879637157)) (node (lf 15772278987) (lf 8855473106447699329120) (lf 15772278987) (lf 15772278987)) (node (lf 1666396739890462770) (lf 8191291228506517274698) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 774702703892070424) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 7896071254737473241142) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 7231916385199915925512) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195149)) (node (node (lf 7896026205551422750854) (lf 774704902915325980) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 1032264) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 7010501419716539875348) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 12953297049) (lf 8412724189696705167388) (lf 12953297049) (lf 12953297049)) (node (lf 106115691389105) (lf 8855491103254022799424) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411962027) (lf 7305793448880598712356) (lf 131407411962027) (lf 131407411962027)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 810742495758942252) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 136347898544200) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897071) (lf 891813892698193962) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 614411) (lf 963875882433953856) (lf 614411) (lf 614411)) (node (lf 10994736874783047434250) (lf 131953475846196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989319) (lf 6051162634893771505672) (lf 6375989319) (lf 6375989319)) (lf 16577650871)) (node (node (lf 12013723795) (lf 10201169944) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 100064014467126) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966939803) (lf 7674737322161552801800) (lf 14966939803) (lf 14966939803)) (lf 3293463)) (node (node (lf 10404098780955983101962) (lf 8412535038512355262492) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101717107974297) (lf 136354475212896) (lf 101717107974297) (lf 101717107974297)) (node (lf 1062975421309026468) (lf 7305766418486741418004) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195211))) (node (node (node (lf 1335435) (lf 963853892201398296) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 105564659515436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56629748359235) (lf 1117018059967332428) (lf 56629748359235) (lf 56629748359235)) (node (lf 1080995317913796814) (lf 936853188446388286) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 139271) (lf 128652189450316) (lf 139271) (lf 139271)) (node (lf 1351106279510458380) (lf 98964502806580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750412361) (lf 8191020976244990836744) (lf 53331750412361) (lf 53331750412361)) (lf 1720444884563640382)) (node (node (lf 99516071190661) (lf 1080947480969412632) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170915) (lf 1026920779055136822) (lf 12148170915) (lf 12148170915)) (node (lf 12913288357932668928030) (lf 7674512144379207122956) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211559)) (node (node (lf 10537312397) (lf 864776895194464284) (lf 10537312397) (lf 10537312397)) (node (lf 12953559197) (lf 16644030584) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 7305658333195195957270) (lf 15503777959) (lf 15503777959)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 1035922481355735084) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 1008900880974053420) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8855464093750886432854) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194289) (lf 8781541996272953114686) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695879) (lf 1080992560946429963) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 123159329751184) (lf 7231862342004387381256) (lf 123159329751184) (lf 123159329751184)) (lf 3449251)) (node (node (lf 84023517546404981246148614) (lf 8634112137980363456536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 128655746220096) (lf 103916265447573) (lf 103916265447573)) (node (lf 17248821457) (lf 936849886958714892) (lf 17248821457) (lf 17248821457)) (lf 3375413)) (node (node (lf 10671579287) (lf 963856087936237596) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550638) (lf 963875881829974080) (lf 105565935550638) (lf 105565935550638)) (node (lf 136355549855972) (lf 7305793441184017317910) (lf 136355549855972) (lf 136355549855972)) (lf 3457383))) (node (node (node (lf 1122439) (lf 1080963973643681803) (lf 1122439) (lf 1122439)) (node (lf 1450151) (lf 1053936879261270060) (lf 1450151) (lf 1450151)) (node (lf 5436448843) (lf 9150666047623862812768) (lf 5436448843) (lf 5436448843)) (lf 16510632114)) (node (node (lf 1187977) (lf 8486276976612030644248) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 8855301946572114755638) (lf 12819226795) (lf 12819226795)) (node (lf 14967038103) (lf 882806691161735176) (lf 14967038103) (lf 14967038103)) (lf 3326221)) (node (node (lf 153933305790472) (lf 8855211860285916020764) (lf 153933305790472) (lf 153933305790472)) (node (lf 101717107859607) (lf 15435874380) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007331) (lf 7010510426915794632724) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 15101075613) (lf 9150593952646429409308) (lf 15101075613) (lf 15101075613)) (node (lf 141300197744817) (lf 125351037075528) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071986469458690218) (lf 828759099599880230) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 9060319243) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 8855247897879028072492) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1053959967663112268) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833871) (lf 855785096081817648) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 1053947873035026443) (lf 1663115) (lf 1663115)) (node (lf 129204361715875) (lf 864790089602433076) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448519) (lf 7010393326728413020168) (lf 14027448519) (lf 14027448519)) (lf 25233924214)) (node (node (lf 29138736029715) (lf 128653061865496) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686289) (lf 8855401025763917086774) (lf 11879686289) (lf 11879686289)) (node (lf 1654938) (lf 8781587002582412951560) (lf 1654938) (lf 1654938)) (lf 3490073)) (node (node (lf 10671595675) (lf 819740902544556060) (lf 10671595675) (lf 10671595675)) (node (lf 12416639129) (lf 131956697071716) (lf 12416639129) (lf 12416639129)) (node (lf 65427854647335) (lf 7674737328758622568468) (lf 65427854647335) (lf 65427854647335)) (lf 3391821))) (node (node (node (lf 1597603) (lf 1080947482513244184) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 126452293746764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080995317645164718) (lf 909834889216999492) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647199) (lf 1080981567373705302) (lf 647199) (lf 647199)) (node (lf 103915460059301) (lf 1080962874132234292) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388905489) (lf 7010438362724686807048) (lf 44535388905489) (lf 44535388905489)) (lf 17248952513)) (node (node (lf 10537312389) (lf 1053925882802569240) (lf 10537312389) (lf 10537312389)) (node (lf 819754100241744018) (lf 1035927978309894198) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101321423) (lf 6272568601973985820684) (lf 15101321423) (lf 15101321423)) (lf 3326247)) (node (node (lf 846763051944411276) (lf 8412580074508629049372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 963875879145537600) (lf 1564735) (lf 1564735)) (node (lf 135805726941383) (lf 7674611229068567592982) (lf 135805726941383) (lf 135805726941383)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 98961147199495) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 8412679162496524402732) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477224663142154248) (lf 8855491115348650704982) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 17248952497) (lf 7674737355146901635140) (lf 17248952497) (lf 17248952497))) (node (node (lf 7600842271574581133446) (lf 8264843990133075312664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 123157516910646) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 7231871349203642138632) (lf 5839151171) (lf 5839151171)) (lf 3383707)) (node (node (lf 100615985504407) (lf 1053925884144992280) (lf 100615985504407) (lf 100615985504407)) (node (lf 828761849185206420) (lf 622664) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6913040483) (lf 7674737324360576057356) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 14966579351) (lf 1080949679992700956) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 8855446067257749012544) (lf 105015575691422) (lf 105015575691422)) (node (lf 1630363545429098538) (lf 828753601236353050) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3260783))) (node (node (node (lf 1122313) (lf 14362001419) (lf 1122313) (lf 1122313)) (node (lf 12416589989) (lf 819754093060210740) (lf 12416589989) (lf 12416589989)) (node (lf 5436448837) (lf 9150639028225121796196) (lf 5436448837) (lf 5436448837)) (lf 8121147479)) (node (node (lf 1712273) (lf 774702707247513624) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 1035927976699035702) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068487) (lf 1071957875511640072) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 12416393367) (lf 810733699665920028) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 1032268) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 828755799856988180) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 864778000343957648) (lf 8855464061865049227292) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12953559217) (lf 136347495530568) (lf 12953559217) (lf 12953559217)) (node (lf 16175177963) (lf 882806693175001126) (lf 16175177963) (lf 16175177963)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 126452897726475) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 819749695282135084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 1035951066443415628) (lf 55530236715075) (lf 55530236715075)) (node (lf 110621361578709332567638062) (lf 1071957878195994672) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81000834017446539126980612) (lf 128649974579211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 8633941016587685855284) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972619) (lf 5534689829625983565832) (lf 14966972619) (lf 14966972619)) (lf 2105593)) (node (node (lf 10182728842672787832836) (lf 8412580072309605793816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174817457) (lf 8486511180285328752694) (lf 16174817457) (lf 16174817457)) (node (lf 630813) (lf 6124985642184786214924) (lf 630813) (lf 630813)) (lf 3244315)) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 131956831289446) (lf 136902151184565) (lf 136902151184565)) (node (lf 13208400242012120989734) (lf 8781587009179482718228) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3293521))) (node (node (node (lf 1409359877) (lf 963856091224653852) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 131952938975276) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 1117024657037197388) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723713616) (lf 936857586492899398) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1302673) (lf 1117015861950873696) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 8855401024664405458996) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843385361) (lf 8191029983444245594120) (lf 62127843385361) (lf 62127843385361)) (lf 3187075)) (node (node (lf 30238247673875) (lf 8634040080386325397528) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347856916) (lf 1080963974583681078) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008928926440472734) (lf 7674521151578461880332) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260715)) (node (node (lf 6375596059) (lf 864776898818342940) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956079) (lf 1053947873035124800) (lf 69823350956079) (lf 69823350956079)) (node (lf 9076870067985174806694) (lf 855785094336987158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 12214255627) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 963864886713696300) (lf 12282355879) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 8486529217773582450784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 7674755370644922777670) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 8855139800492854706200) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 7231889363602151653384) (lf 1761367) (lf 1761367)) (lf 3260681)) (node (node (lf 6715326495144419672198) (lf 6641602571436743295004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 15435874376) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913024067) (lf 7305604288900155785236) (lf 6913024067) (lf 6913024067)) (lf 3277119)) (node (node (lf 15100797085) (lf 8486466129995403804700) (lf 15100797085) (lf 15100797085)) (node (lf 21475369008) (lf 1026926276613275712) (lf 21475369008) (lf 21475369008)) (node (lf 131407546245323) (lf 828755800930730020) (lf 131407546245323) (lf 131407546245323)) (lf 3375473))) (node (node (node (lf 79791760533807327459983364) (lf 15301959780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351817) (lf 105565196386356) (lf 1351817) (lf 1351817)) (node (lf 1695823) (lf 9150639029324633423974) (lf 1695823) (lf 1695823)) (lf 8523800631)) (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 100064014434358) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843415) (lf 8191210127429340741640) (lf 1843415) (lf 1843415)) (lf 3195157)) (node (node (lf 10268876937) (lf 8486313007608072929308) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 128657222615126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603336999258325028) (lf 7010555462912068419604) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293511)) (node (node (lf 1008911880251703440) (lf 9150620974244193681436) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 17248559281) (lf 1117015860944044104) (lf 17248559281) (lf 17248559281)) (node (lf 16175177901) (lf 999900283486847014) (lf 16175177901) (lf 16175177901)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 1080949680932519964) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 128651317035080) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574827) (lf 7674737338654227218470) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1117021358905032810) (lf 5302214727) (lf 5302214727)) (lf 16712130743)) (node (node (lf 10403094675) (lf 819738703521300504) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 1053942375476985910) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843353) (lf 8191237149027105013768) (lf 1843353) (lf 1843353)) (lf 3211543)) (node (node (lf 1253513) (lf 819740899189112860) (lf 1253513) (lf 1253513)) (node (lf 9076653868811560468630) (lf 126458870415456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676933) (lf 936849887495585812) (lf 15906676933) (lf 15906676933)) (lf 3490121))) (node (node (node (lf 1335431) (lf 83571943997464) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 8855256905078282829868) (lf 55528894275589) (lf 55528894275589)) (node (lf 125357547602052) (lf 1035953265466703948) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192058031) (lf 8191246178216592326704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774698310208405636) (lf 123151745384459) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 24741897609229) (lf 1035926877187407924) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 7231790284410349322248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17181802684)) (node (node (lf 12147925139) (lf 83567984574488) (lf 12147925139) (lf 12147925139)) (node (lf 3557187619) (lf 8486529194683838267446) (lf 3557187619) (lf 3557187619)) (node (lf 69825498701855) (lf 7231790286609372577804) (lf 69825498701855) (lf 69825498701855)) (lf 3227941)) (node (node (lf 12684861595) (lf 131951865233436) (lf 12684861595) (lf 12684861595)) (node (lf 9150449853405433594008) (lf 15704506474) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16040911047) (lf 7305649325995941199894) (lf 16040911047) (lf 16040911047)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 94567060308012) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1008900880974020652) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 9150593984532266614870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107185) (lf 7305793463174249873470) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695883) (lf 1117018060974129252) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 1026919679543509044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353743) (lf 6493992579054663139336) (lf 132506252353743) (lf 132506252353743)) (lf 3293443)) (node (node (lf 47832446984211) (lf 8634103130781108699160) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996995749) (lf 123158187999296) (lf 103915996995749) (lf 103915996995749)) (node (lf 17248821471) (lf 882806691430170636) (lf 17248821471) (lf 17248821471)) (lf 3211569)) (node (node (lf 1302679) (lf 1080949679992668188) (lf 1302679) (lf 1302679)) (node (lf 106115691372719) (lf 8486466149786613104704) (lf 106115691372719) (lf 106115691372719)) (node (lf 1974501) (lf 7231979443291280621590) (lf 1974501) (lf 1974501)) (lf 3539301))) (node (node (node (lf 188423) (lf 1053942375476805643) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 9150620983040286703660) (lf 12416508069) (lf 12416508069)) (node (lf 15772246211) (lf 1035951068054077536) (lf 15772246211) (lf 15772246211)) (lf 2023651)) (node (node (lf 1187981) (lf 7895981166252251250712) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 8265006136212335362102) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248573974) (lf 7305703361494888349704) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244301)) (node (node (lf 1253401) (lf 7895981168451274506268) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 14362001484) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789603) (lf 7305649324896429572116) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 15100780697) (lf 8486511165991677591580) (lf 15100780697) (lf 15100780697)) (node (lf 12953575609) (lf 1053947874377547840) (lf 12953575609) (lf 12953575609)) (node (lf 131407411765419) (lf 7674728330355460833316) (lf 131407411765419) (lf 131407411765419)) (lf 3506545)))) (node (node (node (node (lf 286731) (lf 83571943604235) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 810742496027377708) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1008923970718318668) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574799) (lf 1071957877793341482) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155211) (lf 1026926274868150283) (lf 1155211) (lf 1155211)) (node (lf 96218878664867) (lf 136351522422836) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 6272523563778688778248) (lf 7449731143) (lf 7449731143)) (lf 1117028512710705334)) (node (node (lf 12013756563) (lf 117657945423896) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 8412679167994082541622) (lf 12953460911) (lf 12953460911)) (node (lf 1818826) (lf 8191246156226359771144) (lf 1818826) (lf 1818826)) (lf 3326231)) (node (node (lf 1270031589472165898) (lf 8486322014807327686684) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 136901614297269) (lf 15033417824) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 7674701299961603538964) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 1597579) (lf 1008889888475185176) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 11543314476) (lf 11611185315) (lf 11611185315)) (node (lf 56630687899719) (lf 125352782102604) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317913796782) (lf 999903583229689918) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253969) (lf 131950455947340) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 963869282075770932) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434569) (lf 8781316786604770230280) (lf 62127843434569) (lf 62127843434569)) (lf 1720444884563509310)) (node (node (lf 10268876933) (lf 83571340017688) (lf 10268876933) (lf 10268876933)) (node (lf 12148170899) (lf 8634112154473037873206) (lf 12148170899) (lf 12148170899)) (node (lf 105785658228184424395685918) (lf 8191020978444014092300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227943)) (node (node (lf 12684861589) (lf 864776895462899740) (lf 12684861589) (lf 12684861589)) (node (lf 12685058221) (lf 105558217130048) (lf 12685058221) (lf 12685058221)) (node (lf 131407143526599) (lf 6494019608349008805910) (lf 131407143526599) (lf 131407143526599)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 1116987274648551468) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 1035922479140929580) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120437257) (lf 1026938371241181270) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177937) (lf 7674755366246876266558) (lf 16175177937) (lf 16175177937))) (node (node (lf 1433759) (lf 6346382606463792283672) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 12214403126) (lf 3288719403) (lf 3288719403)) (node (lf 131955422773392) (lf 7305649318299359805448) (lf 131955422773392) (lf 131955422773392)) (lf 3482023)) (node (node (lf 84023517546408279781031942) (lf 8855473066865280729112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843409) (lf 1071957875780075532) (lf 1843409) (lf 1843409)) (lf 3391797)) (node (node (lf 12819095707) (lf 1026906483658948636) (lf 12819095707) (lf 12819095707)) (node (lf 105565935550622) (lf 8412724209487914467392) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925227) (lf 7674728322658879438870) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 1237127) (lf 1105992) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 9150666019036560490540) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 1080987064327864416) (lf 44535388921869) (lf 44535388921869)) (lf 2023543)) (node (node (lf 11879456905) (lf 8633850929201975492632) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 9150449851752004452406) (lf 16040452267) (lf 16040452267)) (node (lf 16577650887) (lf 891813890416492552) (lf 16577650887) (lf 16577650887)) (lf 3162383)) (node (node (lf 153933305774088) (lf 774704906270769180) (lf 153933305774088) (lf 153933305774088)) (node (lf 135802102669463) (lf 15704342604) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772442819) (lf 7305658332095684329492) (lf 15772442819) (lf 15772442819)) (lf 3195205)) (node (node (lf 12953264273) (lf 1008892086894460956) (lf 12953264273) (lf 12953264273)) (node (lf 17248559295) (lf 126450682921032) (lf 17248559295) (lf 17248559295)) (node (lf 1071986469458493610) (lf 7010555472807673069606) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 117656804573195) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 810742499382820908) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1080981565829988428) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833839) (lf 882806693846089776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 1080969471201902603) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 7896071253637961613364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 7231754255613330292744) (lf 14966989007) (lf 14966989007)) (lf 25233924214)) (node (node (lf 29139004465171) (lf 131951596797976) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686381) (lf 9150548930943806783542) (lf 16174686381) (lf 16174686381)) (node (lf 14899822746) (lf 5534689831825006821388) (lf 14899822746) (lf 14899822746)) (lf 3522841)) (node (node (lf 10537361555) (lf 105563585773596) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 136354743648356) (lf 16711622839) (lf 16711622839)) (node (lf 13208400242012121219142) (lf 8191246162823429537812) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 1116976279532273688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 125355869110316) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1080992560946430028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1076488969238724782) (lf 936856486981271620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 1117010364392734806) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 98964502839348) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 7231799291609604079624) (lf 62128917192781) (lf 62128917192781)) (lf 17248821441)) (node (node (lf 12147990677) (lf 1080947480969445400) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 8855491097756464660534) (lf 1482805) (lf 1482805)) (node (lf 15101321375) (lf 6493929530858903093260) (lf 15101321375) (lf 15101321375)) (lf 3162411)) (node (node (lf 1302559) (lf 8486367050803601473564) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1008911876090331200) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805726941351) (lf 828759098526138390) (lf 135805726941351) (lf 135805726941351)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 98965375254580) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8486466138791496826924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477224663142137864) (lf 9150666042126304673878) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16174948529) (lf 8191246189211708604484) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187857) (lf 8412417942723020161048) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 7305658325498614562824) (lf 5839151123) (lf 5839151123)) (lf 3178761)) (node (node (lf 118209782161559) (lf 9150666008041444212760) (lf 118209782161559) (lf 118209782161559)) (node (lf 846776247694688404) (lf 14362001480) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7181475939) (lf 828744804740546580) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 14966841503) (lf 1116978477548535836) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 8486529200181396406336) (lf 1581121) (lf 1581121)) (node (lf 1630363545428901930) (lf 936849887898239002) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 15033491552) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450149) (lf 819754093328646196) (lf 1450149) (lf 1450149)) (node (lf 44535388872717) (lf 9150666049822886068324) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447)) (node (node (lf 14027202705) (lf 98966247473176) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 1053942375476953142) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 7231979435594699227144) (lf 122609976533143) (lf 122609976533143)) (lf 3293455)) (node (node (lf 1253527) (lf 810733699934355484) (lf 1253527) (lf 1253527)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 55531981545509) (lf 7305676346494193844244) (lf 55531981545509) (lf 55531981545509)) (lf 3211591)) (node (node (lf 1008893188419813520) (lf 1026906485403975708) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12953526449) (lf 8456339528) (lf 12953526449) (lf 12953526449)) (node (lf 15906726117) (lf 891813892429758502) (lf 15906726117) (lf 15906726117)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 702645113813434392) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 7896026213243641315372) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1053965465221333068) (lf 55530505183301) (lf 55530505183301)) (node (lf 110621361578709332299202606) (lf 7305766433879904206896) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293082253) (lf 9329164360) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053937981793255562) (lf 8855301945472603127860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 6124985639985762959368) (lf 16040714443) (lf 16040714443)) (lf 2039993)) (node (node (lf 10182836931262867980292) (lf 8486367048604578218008) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686353) (lf 8634085132875273601078) (lf 16174686353) (lf 16174686353)) (node (lf 191321466306588) (lf 6272559594774731063308) (lf 191321466306588) (lf 191321466306588)) (lf 3277083)) (node (node (lf 15944730714125) (lf 123155772080156) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (node (lf 16040911075) (lf 7305604289999667413014) (lf 16040911075) (lf 16040911075)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 136350985551916) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 131949851967564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 202317723713584) (lf 999907981276201030) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433745) (lf 1117015860944044043) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 963869284760207412) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 828747002958528520) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195139)) (node (node (lf 47830433718291) (lf 8412724187497681911832) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387137825643986964) (lf 1116992771602710582) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 828753600296828940) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 4228112407) (lf 85767007830044) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956063) (lf 1080969471202000960) (lf 69823350956063) (lf 69823350956063)) (node (lf 16175128805) (lf 882806692101259286) (lf 16175128805) (lf 16175128805)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 1008906381149601846) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 8486511174787770613804) (lf 15503581351) (lf 15503581351)) (node (lf 12175328513094792527882) (lf 9150612004428334268512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811091) (lf 8191264204709729747014) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 6715389545532692463640) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 7305676339897124077576) (lf 52232641372183) (lf 52232641372183)) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 6715389547731715719196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 15704342600) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181459523) (lf 6272631656766815633428) (lf 7181459523) (lf 7181459523)) (lf 3309887)) (node (node (lf 12953313433) (lf 8634040082585348653084) (lf 12953313433) (lf 12953313433)) (node (lf 106115691421881) (lf 8634112159970596012096) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407546245291) (lf 855785095276511268) (lf 131407546245291) (lf 131407546245291)) (lf 3408241))) (node (node (node (lf 9740205138888510980100) (lf 15435874315) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515697) (lf 12080185396) (lf 1515697) (lf 1515697)) (node (lf 5436465227) (lf 9150666050922397696102) (lf 5436465227) (lf 5436465227)) (lf 7986798679)) (node (node (lf 1812127763) (lf 8412535036313332006936) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 963870381587398710) (lf 62126769446957) (lf 62126769446957)) (node (lf 2040023) (lf 8781505937789120135176) (lf 2040023) (lf 2040023)) (lf 3227925)) (node (node (lf 12416393365) (lf 8855247889082935050268) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848296484) (lf 7305703368091958116372) (lf 195719848296484) (lf 195719848296484)) (lf 3342663)) (node (node (lf 1008911880117485712) (lf 1035913684658733084) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 9445602264933595545776) (lf 1053968763756265544) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676909) (lf 1071957877524906022) (lf 15906676909) (lf 15906676909)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 1116978477951549468) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 1117024657037197384) (lf 5570617411) (lf 5570617411)) (node (lf 62129856929871) (lf 8191246172719034187814) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 221195) (lf 16644137080) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 126455917625396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 1117024657439916144) (lf 6375989323) (lf 6375989323)) (lf 16577781975)) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 1080963973643862070) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2039961) (lf 8781532959386884407304) (lf 2039961) (lf 2039961)) (lf 3227927)) (node (node (lf 1515673) (lf 7896026204447548293148) (lf 1515673) (lf 1515673)) (node (lf 106115288719541) (lf 128657893703776) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906676901) (lf 999900282278887444) (lf 15906676901) (lf 15906676901)) (lf 3539273))) (node (node (node (lf 1597575) (lf 83567984181255) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 9150404810258172526636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 1053967664244621388) (lf 1630279) (lf 1630279)) (node (lf 131407411994831) (lf 882809992917844030) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774704907479523466) (lf 125353654517836) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055082509) (lf 1080962874132201524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 7305577260705321746440) (lf 1712209) (lf 1712209)) (lf 69826438225983)) (node (node (lf 99516339658901) (lf 1008889885857742872) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 8634103147273783115830) (lf 3557187603) (lf 3557187603)) (node (lf 69825364418639) (lf 7305577262904345001996) (lf 69825364418639) (lf 69825364418639)) (lf 3309861)) (node (node (lf 86322065875085) (lf 136349911810076) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559221) (lf 136355548954736) (lf 12953559221) (lf 12953559221)) (node (lf 16040911015) (lf 828753600967917590) (lf 16040911015) (lf 16040911015)) (lf 3211615))) (node (node (node (lf 2483200005) (lf 963864887317676076) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 94566456295468) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 8486529212276024311894) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248952559) (lf 7674728344649111994430) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302663) (lf 125352782102539) (lf 1302663) (lf 1302663)) (node (lf 8707709974640019669132) (lf 8855473082258443518004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353681) (lf 828752500516749320) (lf 132506252353681) (lf 132506252353681)) (lf 3318163)) (node (node (lf 84022336846697872777953286) (lf 8855464059666025971736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995733) (lf 125357211287616) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843423) (lf 891813890684928012) (lf 1843423) (lf 1843423)) (lf 3244337)) (node (node (lf 1564831) (lf 1116978477548503068) (lf 1564831) (lf 1564831)) (node (lf 106115691372703) (lf 8634040102376557953088) (lf 106115691372703) (lf 106115691372703)) (node (lf 2040037) (lf 7305766419586253045782) (lf 2040037) (lf 2040037)) (lf 3359079))) (node (node (node (lf 319495) (lf 1053942377691824182) (lf 319495) (lf 319495)) (node (lf 1368229) (lf 1035922480751755308) (lf 1368229) (lf 1368229)) (node (lf 1053955576127045770) (lf 9150639026026098540640) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2023603)) (node (node (lf 11879456909) (lf 8264916047727113371672) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 8412580088802280210486) (lf 16040468655) (lf 16040468655)) (node (lf 14967038151) (lf 7674638242969750470664) (lf 14967038151) (lf 14967038151)) (lf 3260685)) (node (node (lf 13745439023113) (lf 8412490002516081475612) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 15033172044) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772475619) (lf 7674584206371291693076) (lf 15772475619) (lf 15772475619)) (lf 3473729)) (node (node (lf 12953297041) (lf 8634085118581622439964) (lf 12953297041) (lf 12953297041)) (node (lf 141300197744825) (lf 117653516157000) (lf 141300197744825) (lf 141300197744825)) (node (lf 129207851638955) (lf 7674737337554715590692) (lf 129207851638955) (lf 129207851638955)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 100064618266635) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 8264952087519248678956) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1026938369496236108) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574767) (lf 7305793452179133595690) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 1035933474257108999) (lf 1269899) (lf 1269899)) (node (lf 129204361732267) (lf 12080627764) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 6493884492663606050824) (lf 7449862223) (lf 7449862223)) (lf 2039929)) (node (node (lf 801725406134829203) (lf 125354526933016) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16174686383) (lf 8486466144289054965814) (lf 16174686383) (lf 16174686383)) (node (lf 1818778) (lf 8781541966586139164680) (lf 1818778) (lf 1818778)) (lf 3408153)) (node (node (lf 1270031589404983306) (lf 8633895967397272535068) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953526455) (lf 126459138850916) (lf 12953526455) (lf 12953526455)) (node (lf 56631493189671) (lf 7305793440084505690132) (lf 56631493189671) (lf 56631493189671)) (lf 3260747))) (node (node (node (lf 1335443) (lf 1035911486239457304) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 11543347244) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 1053968763756265548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855513644349823500462) (lf 1071961177267748926) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647185) (lf 136347495530507) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 1008905279020564532) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 6124994647185017716744) (lf 53331750395977) (lf 53331750395977)) (lf 17249018049)) (node (node (lf 12147957909) (lf 1008889885857775640) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 8855473083357955145782) (lf 12282388643) (lf 12282388643)) (node (lf 12913288357382309134366) (lf 8781316788803793485836) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3260711)) (node (node (lf 12684861581) (lf 7896071240443822080028) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 1008911876090298432) (lf 12685058205) (lf 12685058205)) (node (lf 131407143526567) (lf 828755799991205910) (lf 131407143526567) (lf 131407143526567)) (lf 3342687))) (node (node (node (lf 10000343173) (lf 12080021515) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1116987273641558060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477224663142154308) (lf 8855473100950141190230) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175177905) (lf 8781587032269226901566) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695903) (lf 6641530511643681980440) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 12214435894) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670224) (lf 6494001586253917896712) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3514795)) (node (node (lf 100615582834835) (lf 1035911485635477528) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163571364) (lf 136352327729216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 2105569) (lf 7305793435686459179020) (lf 2105569) (lf 2105569)) (lf 3424565)) (node (node (lf 14966579355) (lf 1035913683047907356) (lf 14966579355) (lf 14966579355)) (node (lf 105565935485086) (lf 8486511185782886891584) (lf 105565935485086) (lf 105565935485086)) (node (lf 61030076604459) (lf 7674737329858134196246) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))) (node (node (node (lf 1368199) (lf 589835) (lf 1368199) (lf 1368199)) (node (lf 1515687) (lf 1116987274044571692) (lf 1515687) (lf 1515687)) (node (lf 5167996997) (lf 1117015861346893920) (lf 5167996997) (lf 5167996997)) (lf 8523817079)) (node (node (lf 14026940553) (lf 8855211858086892765208) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 864791192469504054) (lf 12819226791) (lf 12819226791)) (node (lf 14430036119) (lf 936849886690279432) (lf 14430036119) (lf 14430036119)) (lf 3211535)) (node (node (lf 10268893333) (lf 6715425576528734748700) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841255) (lf 16107044940) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772442787) (lf 7674593213570546450452) (lf 15772442787) (lf 15772442787)) (lf 3227973)) (node (node (lf 15101075609) (lf 8486529180390187106332) (lf 15101075609) (lf 15101075609)) (node (lf 106115557171377) (lf 128649974612040) (lf 106115557171377) (lf 106115557171377)) (node (lf 1062978719843958954) (lf 7305703377987562766374) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362793995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 100067101294636) (lf 12013887651) (lf 12013887651)) (node (lf 1017924579749298371) (lf 117656200593484) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 69826438291535) (lf 891813893100847152) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 80999653353768227677749252) (lf 9328754760) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 8265006135112823734324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 7305541231908302716936) (lf 16040730831) (lf 16040730831)) (lf 3080313)) (node (node (lf 29139004497941) (lf 136349643374616) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 963870384271835190) (lf 132504104607917) (lf 132504104607917)) (node (lf 794701) (lf 5682263784414951669772) (lf 794701) (lf 794701)) (lf 3162395)) (node (node (lf 10671579283) (lf 10469572636) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 15301853284) (lf 12953526453) (lf 12953526453)) (node (lf 13208400242012121219110) (lf 7674755343157132083220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211601))) (node (node (node (lf 1089541) (lf 810733704162213916) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 126455380754476) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 1117021358502264908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 999906881764573252) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1035951068658057312) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 8412679166894570913844) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 7305586267904576503816) (lf 62128917192777) (lf 62128917192777)) (lf 1157561459784024256)) (node (node (lf 12147925125) (lf 8265105198911463276568) (lf 12147925125) (lf 12147925125)) (node (lf 29140480991253) (lf 1053942376819408950) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038159) (lf 828744804203675660) (lf 14967038159) (lf 14967038159)) (lf 3195179)) (node (node (lf 2080595991) (lf 8633941003393546321948) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 1026926274868248640) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407143297191) (lf 7305703369191469744150) (lf 131407143297191) (lf 131407143297191)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 963869285364187188) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 8634040091381441675308) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1080981566769725526) (lf 1663051) (lf 1663051)) (node (lf 9445818464107209818288) (lf 8781541999571487998020) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1140957193) (lf 8486204919017992585240) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (node (lf 1613973) (lf 7674593206973476683784) (lf 1613973) (lf 1613973)) (lf 3211529)) (node (node (lf 118209782145171) (lf 1080947481909264408) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163456660) (lf 15033172040) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6778806339) (lf 7305586274501646270484) (lf 6778806339) (lf 6778806339)) (lf 3522871)) (node (node (lf 10671595673) (lf 85770363306012) (lf 10671595673) (lf 10671595673)) (node (lf 175926223028272) (lf 8634103152771341254720) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630361895557480490) (lf 7305793443383040573466) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 15033524320) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416491657) (lf 8855256909476329340980) (lf 12416491657) (lf 12416491657)) (node (lf 5436448781) (lf 1080989263351119972) (lf 5436448781) (lf 5436448781)) (lf 8523800679)) (node (node (lf 1204243) (lf 7896017195049270280216) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 1080963973643829302) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068439) (lf 7305766411889671651336) (lf 135804653068439) (lf 135804653068439)) (lf 3326223)) (node (node (lf 10268893321) (lf 7896017197248293535772) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322663) (lf 125358687682646) (lf 135802505322663) (lf 135802505322663)) (node (lf 195719848542276) (lf 7674611227969055965204) (lf 195719848542276) (lf 195719848542276)) (lf 3227975)) (node (node (lf 1008911880251736216) (lf 8634112140179386712092) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 141300197695665) (lf 1026938369496236104) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726061) (lf 909828290939273254) (lf 15906726061) (lf 15906726061)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 810731504870522904) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 8264961094718503436332) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953832472922519257092) (lf 1080987063388209228) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 110621361574202983892762670) (lf 7305793455477668479024) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 95118293049477) (lf 117656804573260) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 864790092957876276) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 6493920521460625080328) (lf 14966972615) (lf 14966972615)) (lf 2105581)) (node (node (lf 10268876947) (lf 8633941001194523066392) (lf 10268876947) (lf 10268876947)) (node (lf 8855301943827497320592) (lf 8855446061760190873654) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 1946329101) (lf 125354795368476) (lf 1946329101) (lf 1946329101)) (node (lf 16711622837) (lf 15436071014) (lf 16711622837) (lf 16711622837)) (node (lf 15504007367) (lf 6272631657866327261206) (lf 15504007367) (lf 15504007367)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 11543756844) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 136347898544204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657386792661942320) (lf 1071965575314260038) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695889) (lf 123154363039840) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 8855446060660679245876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901283135817486237712) (lf 7231817306008113594376) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3219847)) (node (node (lf 30238650343447) (lf 8486511163792654336024) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347742228) (lf 12885491776) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338129) (lf 828755799320117260) (lf 6510338129) (lf 6510338129)) (lf 3391789)) (node (node (lf 6375596055) (lf 1008892084880998428) (lf 6375596055) (lf 6375596055)) (node (lf 69823216672815) (lf 1116998268757835840) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 891813891356016662) (lf 1892581) (lf 1892581)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 1026920777309929479) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 9150593961442522431532) (lf 15503646887) (lf 15503646887)) (node (lf 13893198019) (lf 1026943868799320160) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 8191291226307494019142) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 94568200896536) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 12214845494) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672326) (lf 828759097586614280) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326217)) (node (node (lf 7896026202252887867526) (lf 94568469331996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 16107044936) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504023779) (lf 6493992585651732906004) (lf 15504023779) (lf 15504023779)) (lf 3326271)) (node (node (lf 15101075615) (lf 8855401011470265925660) (lf 15101075615) (lf 15101075615)) (node (lf 106115691421873) (lf 9150620994035402981440) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307900137643) (lf 936849888569327652) (lf 130307900137643) (lf 130307900137643)) (lf 3441009))) (node (node (node (lf 9740205143287027277830) (lf 15704342539) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450121) (lf 12080218164) (lf 1450121) (lf 1450121)) (node (lf 5436465223) (lf 1080990362862747750) (lf 5436465223) (lf 5436465223)) (lf 7986798647)) (node (node (lf 3422740499) (lf 8486322012608304431128) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672337) (lf 1008906378532192310) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761433) (lf 7305793433487435923464) (lf 1761433) (lf 1761433)) (lf 3277077)) (node (node (lf 1253525) (lf 810733703289798684) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789637) (lf 7674638249566820237332) (lf 15369789637) (lf 15369789637)) (lf 3408201)) (node (node (lf 1335331) (lf 8855491083462813499420) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1080990361923141704) (lf 1597507) (lf 1597507)) (node (lf 1080994218402152620) (lf 7305766428382346068006) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 98967589650476) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 131949851967560) (lf 6644359235) (lf 6644359235)) (node (lf 69826572574823) (lf 828759099868315690) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 352267) (lf 1032203) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 128654940913716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 5460866824533992112136) (lf 7449731147) (lf 7449731147)) (lf 16577781943)) (node (node (lf 10403111059) (lf 10201137176) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 1116992771199696950) (lf 11879702701) (lf 11879702701)) (node (lf 136354475983000) (lf 7453376393276635529224) (lf 136354475983000) (lf 136354475983000)) (lf 3277079)) (node (node (lf 10404098780955983101962) (lf 8264961085922410414108) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639157) (lf 131956428636256) (lf 12416639157) (lf 12416639157)) (node (lf 15369543845) (lf 1071957876316946452) (lf 15369543845) (lf 15369543845)) (lf 3162443))) (node (node (node (lf 1204363) (lf 83571944030232) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 819749698637578284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655337027) (lf 1080989262411497548) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411994799) (lf 891817192172601406) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774704907278172292) (lf 128649974611979) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1351106279510458404) (lf 1116991671688036404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535523156041) (lf 7674512142180183867400) (lf 44535523156041) (lf 44535523156041)) (lf 1720444884563640414)) (node (node (lf 10537345173) (lf 1053925882802536472) (lf 10537345173) (lf 10537345173)) (node (lf 12282405043) (lf 8855464076158700388406) (lf 12282405043) (lf 12282405043)) (node (lf 12913153249393488019486) (lf 7453151215494289850380) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162407)) (node (node (lf 103914386186389) (lf 10470015004) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 16107159664) (lf 12953559213) (lf 12953559213)) (node (lf 16577781959) (lf 7010510428015306260502) (lf 16577781959) (lf 16577781959)) (lf 3244383))) (node (node (node (lf 4630683653) (lf 1026915282100977708) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 963864884029259820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 8634103164865969160278) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194321) (lf 7674737351848366751806) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433735) (lf 1080990363466727526) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 1035926878798266420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131956429430990) (lf 7010501413119470108680) (lf 131956429430990) (lf 131956429430990)) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 1026904286380720152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 126456722931776) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321425) (lf 909828289194442764) (lf 15101321425) (lf 15101321425)) (lf 3309873)) (node (node (lf 1826975) (lf 85770363273244) (lf 1826975) (lf 1826975)) (node (lf 864796144030826654) (lf 8855401031261475225664) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2040049) (lf 7453340372176197894166) (lf 2040049) (lf 2040049)) (lf 3424615))) (node (node (node (lf 581639) (lf 1080963975187660854) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 9150638997438796218412) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921925) (lf 1053965466563592288) (lf 44535388921925) (lf 44535388921925)) (lf 1859763)) (node (node (lf 14026940557) (lf 8412490000317058220056) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8633941017687197483062) (lf 11745452199) (lf 11745452199)) (node (lf 16577716439) (lf 855785093397463048) (lf 16577716439) (lf 16577716439)) (lf 3293453)) (node (node (lf 153933305790484) (lf 8486276978811053899804) (lf 153933305790484) (lf 153933305790484)) (node (lf 105015777091735) (lf 15301640268) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 828753600833699860) (lf 15504007363) (lf 15504007363)) (lf 3522881)) (node (node (lf 15100780689) (lf 8855446047466539712540) (lf 15100780689) (lf 15100780689)) (node (lf 12953575601) (lf 123151745384520) (lf 12953575601) (lf 12953575601)) (node (lf 1071986469458690250) (lf 828755801064947750) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 9060286475) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8486313016404165951532) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1035945568885194828) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 7674737340853250474026) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 1053947873035026439) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 864790089333997620) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 828739306377019400) (lf 14027448523) (lf 14027448523)) (lf 25233924214)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 8634040096878999814198) (lf 12953460909) (lf 12953460909)) (node (lf 14899822746) (lf 8191291192222633558024) (lf 14899822746) (lf 14899822746)) (lf 3424537)) (node (node (lf 87421711769747) (lf 8855256896282189807644) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288719513) (lf 128658162139236) (lf 106115288719513) (lf 106115288719513)) (node (lf 61029808136231) (lf 7674728321559367811092) (lf 61029808136231) (lf 61029808136231)) (lf 3342667))) (node (node (node (lf 1597587) (lf 1053925884748972056) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 117659287601196) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 1080990361923141708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080995317913600174) (lf 891820490707484740) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385055) (lf 136348770959436) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1035926877187440692) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 828744803935240200) (lf 62127843418185) (lf 62127843418185)) (lf 17248952545)) (node (node (lf 99516339626117) (lf 1035911484024651800) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 9150620988537844842550) (lf 12282388627) (lf 12282388627)) (node (lf 15101321431) (lf 6051207673089068548108) (lf 15101321431) (lf 15101321431)) (lf 3309863)) (node (node (lf 103914386137229) (lf 8265006121918684200988) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 1116998268757803072) (lf 12684992669) (lf 12684992669)) (node (lf 127008828350631) (lf 7010528442413815775254) (lf 127008828350631) (lf 127008828350631)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 98960878764039) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 94566456328236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477220814650114056) (lf 1035945570495938646) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 17248952529) (lf 7453376426261984362564) (lf 17248952529) (lf 17248952529))) (node (node (lf 1695919) (lf 702645109854011416) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (node (lf 131956429430928) (lf 828753600028393480) (lf 131956429430928) (lf 131956429430928)) (lf 3547567)) (node (node (lf 118207768879251) (lf 8855491081263790243864) (lf 118207768879251) (lf 118207768879251)) (node (lf 846777897163571348) (lf 12885934144) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1859683) (lf 7674728317161321299980) (lf 1859683) (lf 1859683)) (lf 3473717)) (node (node (lf 12819095703) (lf 1053928081825824796) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 8634085138372831739968) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630363545429098570) (lf 8191246163922941165590) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3244399))) (node (node (node (lf 1630343) (lf 622603) (lf 1630343) (lf 1630343)) (node (lf 1368201) (lf 100067638165556) (lf 1368201) (lf 1368201)) (node (lf 42336231399437) (lf 8855491123045232099428) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495)) (node (node (lf 1450129) (lf 9150359763266782461976) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 100060658991158) (lf 16040452263) (lf 16040452263)) (node (lf 16577650839) (lf 999900281473581064) (lf 16577650839) (lf 16577650839)) (lf 3244303)) (node (node (lf 10268893321) (lf 98966515908636) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841239) (lf 16643981388) (lf 105015642841239) (lf 105015642841239)) (node (lf 8634112179769926238370) (lf 6494019607249497178132) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342661)) (node (node (lf 15101075601) (lf 8634103132980131954716) (lf 15101075601) (lf 15101075601)) (node (lf 12953559225) (lf 131948912148552) (lf 12953559225) (lf 12953559225)) (node (lf 1071985919098699946) (lf 855785095410728998) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 125353386082315) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 7084369473998944649260) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1026943867054456908) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 936849889374634032) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000833945388945089052676) (lf 123154362794056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981860438154) (lf 8486367063997741006900) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893198023) (lf 7674476113383164837896) (lf 13893198023) (lf 13893198023)) (lf 2040055)) (node (node (lf 29138736029701) (lf 10201579544) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953460881) (lf 8412724203990356328502) (lf 12953460881) (lf 12953460881)) (node (lf 794653) (lf 6051198665889813790732) (lf 794653) (lf 794653)) (lf 3195163)) (node (node (lf 711654513434574986) (lf 10469605404) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115288703129) (lf 128658296356966) (lf 106115288703129) (lf 106115288703129)) (node (lf 13208400238163494748198) (lf 8191291198819703324692) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3244369))) (node (node (node (lf 872488965) (lf 85770967285788) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 128654404042796) (lf 11611185285) (lf 11611185285)) (node (lf 118211393151171) (lf 128651317035084) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856716849) (lf 1071964475802632260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187975) (lf 1080987064931844192) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 8486466143189543338036) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 7674521149379438624776) (lf 53331750363153) (lf 53331750363153)) (lf 3162371)) (node (node (lf 6641530511650192507012) (lf 8412679151501408124952) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347856932) (lf 9150666024534118629430) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038111) (lf 7305586270103599759372) (lf 14967038111) (lf 14967038111)) (lf 3244331)) (node (node (lf 4228112411) (lf 8855301932278463594524) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 1035933474257207360) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805189808295) (lf 7674638250666331865110) (lf 135805189808295) (lf 135805189808295)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 1116991672695062580) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 8855401020266358947884) (lf 15503515811) (lf 15503515811)) (node (lf 12175202411205714526218) (lf 1117010363788755030) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974947) (lf 8191291225207982391364) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 8633778871607937433624) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (node (lf 1605780) (lf 6494019600652427411464) (lf 1605780) (lf 1605780)) (lf 3227913)) (node (node (lf 118209782210711) (lf 1116976278928293912) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 15301640264) (lf 1499191) (lf 1499191)) (node (lf 7181492323) (lf 7674521155976508391444) (lf 7181492323) (lf 7181492323)) (lf 3211583)) (node (node (lf 12953313437) (lf 8412679153700431380508) (lf 12953313437) (lf 12953313437)) (node (lf 21475369022) (lf 8855464081656258527296) (lf 21475369022) (lf 21475369022)) (node (lf 131407546245347) (lf 828753601907441700) (lf 131407546245347) (lf 131407546245347)) (lf 3342703))) (node (node (node (lf 9739988966106397196292) (lf 15301640203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515685) (lf 819754096684089396) (lf 1515685) (lf 1515685)) (node (lf 12248998395249496195084) (lf 1117018060370149476) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8523800663)) (node (node (lf 1543675923) (lf 8855247886883911794712) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 1116992771199664182) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553853078) (lf 7674701293364533772296) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178773)) (node (node (lf 12416393367) (lf 8264952078723155656732) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322647) (lf 126458199326806) (lf 135802505322647) (lf 135802505322647)) (node (lf 195719848542244) (lf 828759098391920660) (lf 195719848542244) (lf 195719848542244)) (lf 3260743)) (node (node (lf 1008911880251736208) (lf 8855473069064303984668) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 17248559289) (lf 1026943867054456904) (lf 17248559289) (lf 17248559289)) (node (lf 16175177957) (lf 936849888703545382) (lf 16175177957) (lf 16175177957)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 819738704125280280) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 8412535047308448284716) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 1117015860944044108) (lf 15369543875) (lf 15369543875)) (node (lf 132507192090831) (lf 7674728336952530599984) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6346382602072256233604) (lf 123151745384455) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 98961147363380) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 828743704423596040) (lf 16040714439) (lf 16040714439)) (lf 2105533)) (node (node (lf 99516339626131) (lf 8855301930079440338968) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 69825498701911) (lf 828743704692031500) (lf 69825498701911) (lf 69825498701911)) (lf 3326235)) (node (node (lf 10537361557) (lf 126454307012636) (lf 10537361557) (lf 10537361557)) (node (lf 12953526425) (lf 131957099724906) (lf 12953526425) (lf 12953526425)) (node (lf 15504007335) (lf 6493992586751244533782) (lf 15504007335) (lf 15504007335)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 11543830572) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 8855301941074556616748) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575395639430) (lf 8412724221582542372950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 202317723467824) (lf 936859785516154954) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302667) (lf 1053967664244621323) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 1008905281033994292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298487312) (lf 7305604282303086018568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3227907)) (node (node (lf 47830836387863) (lf 8855446045267516456984) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447603) (lf 12885524544) (lf 103916265447603) (lf 103916265447603)) (node (lf 193520556818512) (lf 828759097855049740) (lf 193520556818512) (lf 193520556818512)) (lf 3440941)) (node (node (lf 6375858207) (lf 1035913683047874588) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893667069982) (lf 105561572606016) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1974503) (lf 936849887629803542) (lf 1974503) (lf 1974503)) (lf 3457381))) (node (node (node (lf 1105927) (lf 1026920777309929483) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1026915281496997932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461699) (lf 8634112177562782056544) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 8781587036667273412678) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 774702703623634968) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 864791189114060854) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 7010555456314998652936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178765)) (node (node (lf 7896026205551489900678) (lf 774704902646890524) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578646) (lf 16643981384) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772459235) (lf 828752501322055700) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 10537345169) (lf 963856090620674076) (lf 10537345169) (lf 10537345169)) (node (lf 12953575613) (lf 1035933475868033088) (lf 12953575613) (lf 12953575613)) (node (lf 131407411962059) (lf 7305766427282834440228) (lf 131407411962059) (lf 131407411962059)) (lf 3457393))) (node (node (node (lf 10268844169) (lf 16107044875) (lf 10268844169) (lf 10268844169)) (node (lf 1515657) (lf 117659824472116) (lf 1515657) (lf 1515657)) (node (lf 6376005711) (lf 1117019159881777254) (lf 6376005711) (lf 6376005711)) (lf 7986667575)) (node (node (lf 5570224147) (lf 8633895965198249279512) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446929) (lf 1026920777310109750) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711950551) (lf 7453367386077380771848) (lf 16711950551) (lf 16711950551)) (lf 3293461)) (node (node (lf 10268876937) (lf 100066027552796) (lf 10268876937) (lf 10268876937)) (node (lf 9076626847213796245654) (lf 14362329174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789605) (lf 855785094202769428) (lf 15369789605) (lf 15369789605)) (lf 3424585)) (node (node (lf 2617548835) (lf 9150638988642703196188) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 126452293746760) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 7305793449980110340134) (lf 1957999) (lf 1957999)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p30201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57a0b0c06b02c1027e045809e814b022c052415d80d605720adc06b02b5065e0468196887f01bc21f444180de110221dc06f08753a662078e989f5701447494e6b80da39aa7d4c1a901413cb61788f2c8e671ccc14346f98daa1fec37c81189f4f01ac0e1817102b13bae0e1806b02da3baa7d2c56b00653e0e35a86a29e3f014c779474381b63c7a39dc3a7057d1cd614387350e761fec3d587430dce0c0404a83d31f053c0678087349f47012c0708ef28143022c07180a09f43161c2114f0b81163c2a7cfc6471f3b152c2664f3f838e15140f9444380de110a3adc7ab0eb51e3e3af878e8e2b1fe438a4edb859a035c76d82a11e7d3aae04180d7054a010404a472f802a3aac3974f9b811a07347cb408180d202027ccc1c301a11bc624e85b8849f019412740b38de202ca7cbc0f31f2b124c0684f939e2e02627c8c97f076e264a7c7c30b01a13e3618680d08dfb1f4c37e4f8b88923e2631b84bc9f0f1dc43694f858b7e132a7c1c19903e13e061c8837a9eff18d426546ed81661e243764f7d88063d7277dcefb01653dee1698eda9ee31dcc3c4c7fb0f111bae03080b30dd61fe4369807b000a3b7277ec0ef03e514b6352852c8eeb02cc77e81468ddf02cc37586ef0ff21fa436987751ee210b27bccb6b16e23dde3078b689eeb01b417080d09ee7112c25d4f6f836e02147b74f71800e01ea384c35b0e113dbe07d8f6d86b63c927b5c03701313d9e23d806108063d9a7b4c0611ecf11242174f658f2612f2793c2d31e4d3d8e2a584c88deb1bd40594f618d4a0f027afc0b30dd61fe4369807a9ebb173422d4f5b8dae1e5a7acc6eb01653b7676e824e9eaf04cc26b47e78ffa1f9c3304f3f812a3cfc3974f0580c23c127aac6d70e8901f6030807c9e0b00ec03b4ee980c23aba384c0610e121eac397824d001e0014774470980c21b6c3848f049df73bec12847598fa61d62777c01501663bbc35d4f538f561cea7a8c06b03a213a40ad4187836e02140c3476d8fd21db23bdc75f0ef5061e1df81870eb61eac38e4f179e2e02ca7a7c6ed01653d3679e83d89e97018406a809500f23d2636b86e29e8f072c7a2c2e307990a1604382849e871e6c3af86e89e831cec79fc7ab0dcd3cf63f787628d8b1b143cd4eab8f561b0a3f7c7f10fdd1bce37980b28e671ccc75583009e7709ec1bd4f3984c20dea79bcecd066d3cd633b851f0d553cce0e583d09e6309b41c14e7781c639da3ffc8010ffe3b42797c1c507a13cb624a80d09e2b038478a4f2b8ff21cca794c2030b1e094a793c0b31df63b6a395c7e90e551b5e3f486d69e3f019478f4f2580c602cc77e814a9e4703341e84f219d9a1a420bcc04d02f13c7e01c80768dc31fec3704ed79dae0c0a051c08b01453c7673a87b89e1b021c03282031e1a0a1c3948f1b8ff61cd277dcefb0e55028e07380a29e3301947864f178dd61fe436f4f158116012c04f4ef792ce25e411089ec8e4f180c4fd46c7809601340d846c581661b1c37a46b98e4e1cbc35c86c50da61de477b4f138dde02ca77bcef700f53c463f487749e1f1cbc3d587789e1b080c1274f0b853a028a784c40309b610d2783c0f10a9607e2782c07700060512781c09506021b84780c7fb0e853bfe048848f01a13be677c80b28e0b1fa43824efd8e0a3bee3f486ee9df31bc475181448e8f1b143a34ef7800e10ba77ac08b014539de04581a91ced1c063fc87009d5f01dc0598eaf0da51c6e3e9871a9de7022c0504ee59dca1c9a778c7f90e4d1c5e3fd87168ee31fe43b84eef8ff61bb2776c1c505c60f9c1e646bd81661bb435e871703113bae08081588e0f1c1c3e9872c9dd3051403b8ee78e023b963fc86d29dc71fec37c4e9180963a42770c6c50e5d3b7e40187cb8ffa1f2a76ec72f01661b143794edb8406093276cc3011daf02cc3a08eaf8ff21baa73bc053013d1f7e05c875581760f42365c6cb0fbd1b3e11e8eae879719b473b43c98796032c1e442138d9e1d52108c211042619a2368c6d10ffd3b560a9837e9da719bc3474ed18cda1aaa767c69306723b363f6874b8ffa1d2a364c7ef0d921d8c1ea46d18da21fac3494ecb8cf610ac26e4ec9864e0d3a763c10f06713b1633686929d873a6c0194ec18cf21aaa3a9c8010ea53afe19083389d7b181c2158e5e8e2305041af46cd8d9a1c423cec8010f393aee75b86688e9b1fc43a64eb98c821a8a75bc02d005e15ba75ac2e905253ace17f83d8899f1a9c31c87ff10021f62263c4c7017a133a158c20905620a4a758c4f302193abe1ca8ead874a0d32755c7f90e813aa61d386a29d4f02f406681f282f301a4074817901013a963bb8ea38fa61c1a750c43d1d3f16742d386689d3b030c06480329d37082c10686689d3301bc24b843a9d2301a40788e909d2f12840684e9581d2070c0b781f29d2703a40348e91830602023d1c7f90f4507ee05b80c503ed07d60fd80b903e93a3e1f88e8d81de0c72745c2e50c613a262488e8780de102421e4233848a08cc0194e85875e1a8a741c3a90d453a062ed82eb052d39fe10782929cfb1a442bb8e7b8fda1eee3fe87ba9cf319b42dc85ff1cef1a4435487eb1ceb20043ff4e738ce21a4a738c6730d2539be3498659066d39b617d863e9cd7083c173825e9cd312b47314e6785f60a9a732c4af096a307a731c42b0899) (ReplayFast.packedGroup 6 0x19d435450b781de42d60e280d0a16703bc0e380d0a163127c22042ad85be0ab4857c209052542b670a8e27038a0b8c1f383c6a1570fcc1f18e1a8ec30f5c3b087630e9639be3f78e6ea153013c04047ff8ffe1faa853c5531cf942962bd8e7b9cf61a42278c4f12019428e0e284f903f1428631d909f8d961fca84ed03b1ce1426e07880e31a5133e623e844919f210ca84cc03708d6025a84bc6df012916d62da825ea12b06d4849c0fb03113df67be86e2a1233d2404a508f811e0ba4068508d8d761b523bac0630ee9422e02e8032a113159c843c6870cd1421605e80bb0c5d3c0616583011e020a12841c2cb04020a7c14350818c6e0c1283fc4ed20fb07240838160a0f7139483cc49d0881418624b9060a0ef0c9c1d6834ea0eb072c17483c6a0e70adc0728ef4a0e31514286506f8e9a1d8a836c5510aed41ae3d587b8a0d304941a7434d846a0d32833c6ad0d4541960818196a0c717c43515061881e10f282fc751066d0aa60418087055141761208352872f0e5c1aa505b847a0d4282cc68909ed415e344837ca0ab0e9411e8354a0a71abc351505186420edc1af504f874a1a8a826c32706a1412e28e850c8ba7180c2e950498abe179a823c2e9079941163f68692a0871ac435150418262135a81fc5630ac200ca81ec089010e174a81dcf3d07ad07660f381d901a140e6099835285530bec154503784120a5281ac089010e40ba819c7ef0f9940c618783faa05f154c2ea4f3385d23cca816c0650ef23c447708f130016093a815c089090e1e1a814c08b01c60342813c40908754096073902380ae3bca810c6e10ee53e562178cf99f0e01ea65cccf9196206fc65c4cf9837606f467c4ea5838e03c47ca47d580c6136c3ea8ea50295407e2b285e68a6b14d4285501d8392041c0cb501b8216065a80cc1bb06b6051280bc1030382067c0cb4fd9881213cc7ec501581b2010c23980989fb717cc7ed501380ae3bd2808c1c307ce07e27d2c1c503f139860e985389cb715b47d245b18b6211fc2448e588b63398423e8e5a8b5716ac2d88668a01f15bc33446438c860c72806c4110cd1402e3bd842c8d7b021c16a86bca0130eb41a64ee59dca093a803c18503f1401607c8118a0070fe41f886a2a0030f9c7dc4fff83fe3c14772824c9ffb0c9c1a64ffb893a110a7fcc06b039e03421f6c3ed0d453fde01b844b08e601e47facf49012d3fce0b881f087c30f841e34ff18c6a185a7f7c0171de53fb61878f149f3301ac7cc4feb81aa00dc03b4fe9836e06227cbc2e303a63e5a74bc1d31d2d3f9e318862f1fcb15942f64fe387fe10b230fc61f01a13f863af87309e5b073c0358f2c9fbf056c017843a9f8312847e04fdd86ee0dbc3344e9785e23a5a7edc55f0bd93f6624e843a9e830a8c7a04fd788e6025a7eac19b02313f4e248843a8d83051c75186c09f9f3f347e74fd1892213227e7c0e309953f36327864b0d453f2e05d80b907990ae615d82b90d450f961f286a29f93139421d4fc78062108a7e2c4db02953d963c38f649f8700b41234fc185e218c27dfc7a10c313ef6274815e9f7710242214fb9838a0f3239ac0db0596021c15080370e693ede74d82469f6b1b5c03d4fb3893e3a1a7d8c19902313ebe2a686a29f5b17d415f42c18202056215ec2c10d420af27d4c79309753e4e0718ef49f1700b4084834f048d3df636b80768df31be403b4f738bea0b0a7a0c041040202547a082868e67021c14f82010e653b9e77380769edf1d9c1eb4f6b881a19a27b4c1b90f0d3d7602a82bb1de93d6617883ce8e931d4c3a44f4b859a3b7606b8041054a3b72794c0f109913c36784815a9e17014c7d44f098d120dea781c4ed08750e06395824c86f30de433283809df73c2c181473385961cca76ec0831e053b6e0418eda9d43020c7c9480180ca3b723fec0651df51fee0378ea08ff3037c7c546b980ce1ae23f8c0dd1ee51fa60448f5c8fcb02247be452d891a14b23f0c2d91edd1f5e0338f288fab121478447d381063d2a3e4c47d1ed11f1e0418f6a8f8b0b4c786407b80c201ea03bc06100ed01e60308078849b0194126409981060262143c087050d06260428188831b02140c6443180ce10c2217c067085d0256041809488b3022422c442d80ce10b221ac067086910ce0338432831702140c5425380ca094a128c06504a1052e031814a828f018c0a3414980c605220a2c0630289115e0448456812f020c04b4289810e0a2222dc08908b51ef63f887c68eff1fc43bf470f8fe21c3a3dbc7f10f791e463fe87908e7b1ff439e46bf8fd21afa391c7e90e451bee3f486fa8f0f1fe47ac46b78ff21ada3b4c7f90f0d1d9e3b487668ea31da43a847138ed21c4a3dac7b70f691e0e3db87828f7f1f843e447818fc21e023d6c7e10f7d198640086608f5720043e2475f8ebe1f5a3d4c75f0f591e6e3af879a8edf1d7c3b747a18f561f52392c7ab0e491dae3e987a88d771fec35d47218ff61daa361c7fb0e4119863f286608a371e8428d40158d860052360c6c100291afe35f80148d771aec00a46b78d6e00527bdc0651ef53ad60478eb48563023c15840a78116029a232c09108c9097e036825e8537023c14d4293811e0a4a14ac08f05290a5e04782969cff023c73f4299811e0a62740c08f1d0110f6037843c82b301ac0ac415f80d6)) (q (ReplayFast.packedGroup 6 0x21242885179a2e6230c8bc844704ee01bc8a08de4a2f3210c26a88c322f245046f1517984ee45ca8bbc7890e511c2616c8708a2eb401c8a29042a2d71d2c19e48439186032405b806f108613246c84843a2e6230c0128017088e45046c788430845401e06280b7200d210e0368d6d018a02dc2b885871aca00ec0ff8843053a089c39186c30e8a1b5413d8d7d01b60b34180807707a645aa421c0b7002e3bd46948843054a09ec6be48438a2a210a8b9c8c3019202dc8b984c91b0545ce26a806f118645048b3ce3922af111c719511d835e027a461c06f00d220dc4618ceb22a2455c461806f106e01a46758e3b00d636f40368df3095a12dc25a80c502ca00e407b91670da61b5436d87010dc23b8c3a390191c4e45cc6a291751f6244728bac06f00da37cc05b80171c2a0b3477d517380d201bc6758039018a008c04b87c703320a7475a911d1c120a8470a516780d201bc675803900d636f48aac16500ed230e0c288c29fdf02dc7f744dd8cbe196426e48c3918632f672085069187230c2258837095212b425b84b509b232f40b19155018a02dc037806d00d6009400b81f3228a07e40cf83f707c6458c2118dc91bfe375672187e11ba9458e35185f71155455665e81631186112c41b80c5016e01bc035914503f20fdc8b1816522aa37228b1ccbd018a058c05b81f907ee451489d9155a2aa456e2c186a2997b13f48ad4cbb8cda1a9a461c18500de20dc034806d19a601ac65a84a9096e390406280b70a0e13640f981f907c633d40dd835b05b21f8465f81a1033e3254652808301ee3c9242bc3e303f1212e2e4827b04ee162c6708cc9108f07fc8994837896a20dc25688aa906f112472080c9018a01a441b853919de06142834837906e1ac442346ed8dda115a423c0c5016e459a41bc445089212a425684b700d220dc67480691a0601ac659806d19a2390406380c509ae060428384d9108e32f428887e119e6212435183db07992126064802522c5211e034806d19a2008400b850919fe100c22b878b1e22430468286410d460d240d38136907f100c22b4837a2e632ec2228449095a3904063806900461a8c41b83af075a0a4c13d82770b7e170c41f884b0d2a1fb43dd884710ae335c15181ad1919211e4249169108d215e152829f035a322a425c84b10ae0884461483f80d2330c0348023075e031c1498cc1107e0a840d68c88a2df1d2c19b48378a2e20da8b4c5510ae9457e110857a9977111422484a9095a12dc06280b700da01ac034805f0042005c6678caf19d2135464f881122d245bc358915f22e61a8c1d383a9013e065c6478cbb007e066c04b81b51e2d45ce012801722e3160c211516f895a12d4455516980d245a4677516d818a02dc8b5c16303f145a606280b722ca459e27e81f8a2cb03240628538a2c717c423251618eea204c27e880aa2bf0b6c1668cf10c9233728aed15119d5219e433885a9f2b004c0028f94a2b712b4413515980d233a289dc06f227611242258d8ca27701bc0348ca5088a328a720c69b1c82032406284fb0a7221ac89d8069089233ba8abc4d51b014556012801722a7108c26b4867896a219a09cc13d02723bba8a8c449089638ba8a7c6d30ee210b28a6d021012d452e2fd86a2a0bf417c83651399eaa0c0a720c0c9018a44e4720514984a61c1c0a5514782ca36fa720c69b228239028a2c0c5016e450e0fc83a903e54506064913f816e132289ec0c5016e07e40f983a901923f342664dc1874207e26c2ccef1b8205946c2513b80de38ea89cc4fb0a7144de1ea882d8ece2022411c82d104610ac41451358db21ddc224842d000e01e2899c2cd10011ae635c824ea2630724276817502b544be0ff912d85b6093a895c4bb1f6b3ed43cb512980960384040512788f6119c22b841d0eda1e2a892ce9d0879448e24f843ca24315942f7511f817a02ec319511d81de0f9c2a281f6a2370b4406b8f129ec306fc16e8f60a23306d407d814aa22f018c0de86f2a22b104c334416d82da056a889c2d304a506960d29064a22306ec0a5510f8b1e02242e682031002093c3e2873105fa1d7c30b47118e22185a886c42100b21622885d03b0d2944260d39064a20f126c2ef841308c944163f687bb0ae9440e34486689d531acc75451018aa615d287fc41b0ae943f687e87ad0aee195c32e86911d9a0cea87ec74f0fe60cec32c8690a1f7071484750f98656048c1a950f78c02155c2e750f5876e0f5a053c057014d3f96048808f1fc943ce1fd90f185e618ea877cccf1be2111c6f950ed9bce37d42e68dfaa1d71edc3ee505fa0be1f0a874c08b011e17ec12082c4a1cf08d415e50e5846a0d52772cee500f5438e3ce84de9a7b0a9469e50e1895e18e286fc091011a143a86ece750d51436e2f685ef0be218c286cc7ad0e9d433e1d3808b011e0c5486750d78642045419c50d5811602340d850d38c361c463d086f28cff19fc388459b8b3619a2868c6cb0c71433e2fc82c2a19b154c2bb435f8ce64332109c21306bd43361af86930427084c3fb50cb8122023428850c9806e01e47a487c6a18f085410b8668a18b021c16586f28147028c1d78ef29ee3120c20184351ee2116a861c5450a711ade03281ff0d6d430624384030b1e10d285fc089090a1e1a85ec2d9037e3c4a112c1ff044942ee0e58196a173) (ReplayFast.packedGroup 6 0x17e432088491c3a0a5477a8e551c9e38346a682030e6b173439a471381fa000c037817d1c5e36348a085911ca215340bd86a30302031c01187130be217e43208849105e0a5472a8e4f0b9a3832389c831095e209a2c8c06f1ca21a6c23f80dd0302141c26c806f00da37fc0358dc9018a02dc0fc81f307c6067c6ea458d8fe61a52214c0c9016e133434d850700de01ac34d84f70b1a3f34344834907450fd629387a90e15000e224844701fa05f406480b700d60fd421480031052208c26d8f851b95000e07e8447089210a41fa85910d36141c03580030a96372a362c3570ff9000e03a83f50852164434d85070892111c0be848901fa01b40de84db102609dc13d854b1c02378c70f81ff0005164622480fd019202dc0378f6322cd10a607e8447089210a40b1818107ea112422380fd02fa032405b806f00da01ac8b38dbb1be2132c78c86531c250fd6224844701fa0fd4214d1411b1d0fd6224844701fa0fd471984f90b21000e001842922650fd606480b706b313e426440fd9aa606146a9869b004a005c26a842302fa1ec424480c9016e01b4035805f01fa0fd422485c30996355c6b681bd09b6204c459882911621a5403a87f306b243421facd530d3603f400b80250846160c03484d50f6205f40358c9909b61c4c44e80c9016e01a426588b1095e329a07ec017004a108c2c185871aa61a6c03484d50f6205f428e80c9018e02dc037806b09f213dc26486850d120fd41d183ed0b8618c43628ca7193a32ac07e8637118d1b16244806d00d611246ab8d6d1aca35f46cc81bd03fe036c166858f103220021fac17d0a3a01bc0358025002e13dc33284d50846161c062802106a60eb40cb850c81fb01b40348c9b0b1e32aa001c2cd01b6017c0018f1302c601cc78880fd086a003c1258f2487db0fd41f644bf8d8a12fa389c18522ea13e441488b302d61c4c3fb86948f63354c0be80c5016e01bc0128017228213546c887b10a7612d4256818503f245141fb916308451ec60378069194a35ec34d806b1aaa06f423f80dd00be06146ac8f130dea1cac3d4852709b21ec42834d6387de068c0f847b180de01ac6aa806d1ad6009400b87b11f4205046b1917d83fe09326acc0b700de005c04180851a4a35648bdc1a11de535ee036806f1ad60b3413d8d7aa2f3181c2c9517380de01ac33184f6a2cb181c1db90b8a283152c8a0511d81fe11326a9d11d00d205f406480b700de01b403584d5193e36046a98d670a96133489e865302c613f478c8d76a23b01bc03484d5221f327c6c084491b053c8633284f69e33122402f81bd09b6204c001c0db059a1e1c3ba86d3000601da72ec021002e0eac1d781369caf080c4004e5384420cf486c857a85a70b4c78c47ff8ffe3b120d5d1710d4505ee0bd8021002e0d240d581369b2f065c65f4d938bf21a8a687c0b7002e4472681c3c719e92226063806900460a74149888919120a7c6454ca98ce63c8475f488985420a9466048159162222417d884486bb0a8c66b417d82fa152c1ae458d8c9616321aec81506ba01a46548d931a1e111426a8d029b2715140be4cff85a601a467f4d0588fa01a402f8d4f19b2021c16987870dbe364c6cb884b19ff1904424864d1a0a33fc8878ce09b2f032405b8069004a005c2fd85851dea11946648c9319fe0a8c23580989b2717c42f9884a9a9f031c03480231a9e0a542f885f30bba212c0448cfe9a9f17ec2fc82b51096020c6494cbd8bc60a6a654c81500d201bc0be85451a1522d613d8ce2902b05f403788150896111c2a585451cb9228606480b710e7192c265481586ba05f426a806f102a11242a28e52902b152c2a28e5682fb05f443945919a9e09dc6f1435d82fa01bc012801706ba16446c8913b102a228421184af0b8622da40ac35d00de15146c947b1a276009400b84230a06209c25785c310611646037835d1b2615040be835d094a032405b84cd0b7e22d472088b90cde1a3c3f98781089a101620b84d686bb0d740be84052282112406280b700da01ac6ab8d831ada16440fc83e3071a362c1ad885a8b230e7c803440586ba11242a2840489ff3f3426544058a96365a1aec7b106ba13fc720435d82fa01a465487b109fa136427384f900d201b464d8c9f105622e48a08ca708fa101465e835d0b221a3c3fa86cd02d50d7640a835d116932f606280b700d2037c64e83f303f1101603580691932031405b81bb10ae32821aec069193e10140368c9b00d6326402f835906ba32ac18f859a8f6301a465487b1080f151465e440580d201b464d82cd04f632721aecf131e2210d40088407080a3c941ae884286b3163c16d8f131e2210d40088407080a3c941ae835910871a3c33087ea8f63140c0349165195105f606480b700d214ec461884302fa1324653417d8a7605f2387d1411a11163601080170d621a8c82783a9026d05f64218e41118614fc3d8870f02d61fbc34a817d106504e6036806909aa334207fc7830fe903f6166805f1e9e1bcc89986bb1dc216442c680fd01fe093433081390fd61a3c4194843918645cc421917922f6111c6a7c4d52282060406280b700da380480381f307e606a470f83d303323d2c6a7517b8302032406280b700de01b48bd84cd1c0609ec80381f3035238841e981991e9635428bdc181018a02dc0f99175033e))) (q (q (ReplayFast.packedGroup 6 0xa941148199022a3cfc1128dcf0e4611fc85e4229854a07fc1668edd04520f4c37187230e560894126833306ae0e8a1f9c06b00de01b46d482cd2282373405b805f002e3fbc0d083f31b361c7438d8085036e1d1c05984ab1df50fce035806f033206847f48d9a818f01ac037806d1b5209dc6d181ff059a061406280b7004a005c1f180c703e20d5c0cc824d0e521b841148d3722e20fca114c2a50129044e07e800304f601bc34d8185007201ac2ed80dd00ee1b4c3808229022636d407b90192156386c80380c70a8a0d5c71181bd028908a6037827b007201b40358da91bda03dc035806f00da36a406e81851016017c03b86d30e0208a46fe82cf03761e1c2538826845301ac037806d1b520f8c063900706ae15140a281bd1c09044e06e8833101600e4037806b059a1d0c36986d50db61c0477886c30e8e09dc32183570ce61a3c3f987f70f7e1d9c063864d03fe093c0898dc501ee1adc2ac859307ae4202089cef1059a07fc127880b00de01ac02f835b0e1e164c2ac85510d6e089c11480f9054a044c6cd8d370342206a387d08109020ed43c3464d80de01ac6d18ddf01ee4062063c0c7018a0f8c1e3464380de01ac40f8fff049a0e341c38da3001e208440e90190ec1176e07e806f0b22450434d81851066105c13d806d1c06388422682cd01b61e043f982770d1e37943398ffe8b23000c254c10f09ad10a617d83d887e7031405b8185200e07c42a68181835a1a8a0bec5490d4503f60378069000633ac07e806f00d201ac65a80f703021c3c803806900de01ac65a83e319ea06ec0368cd307e6338c166835b02fa037c2148f250fc2020c65f81a1192910a60c2914500d201bc254847b0956341c45b88490c990606034806f00d632d407b817d03d2152c2a28d091a1613e440988b500d201bc0358cb5037a11fc0368cd3018e031416680df1e4a0d5c1ad8d0282fb0614036806f00d2334c0358cb5018a02dc0108f3f03e207cc68583f307c6152c6718cf51a12037c23f87e11b2d05ee01f8fd48273031401081a3032d03f6034806f0272342407e806b196a01b46698ceb0192009400b817b02c6050409f854d0a8a342c23f850102fa1a8c0c085fb0bf217d4211846519fa341c389846704f617244558ce30b1612e416687fc830311fc036806f00d2334c06380b7030210a416682d905b6338c85586431a1910a6214806d00de01a466980c700be008c789872b1ef60a4c66d4429818e01bc0348023010e022466d8d070bba0a520c0c0b700de01a400b80d91dea32520bec06d00de01a466980c7018a02dc02f802307de07c40d683af192a0a4c04180d91e4e336a0bdc17b01fa000c0878501106619c420280fe82f7140c07e41398a9603f6034806f19d6061407e40ff8d1e03fc22740fd89b2031405b8dc10a0d000e06480b702f6132400180fd00de01a409c8ceb19d21114676413982fa1474035800300d203f42c88181018a05ec05b81f907c632e40f981a903320fcc1e9806d04ee10a424485db0f6212fc09c844519a91ec664b84451925176e670844519c912fe041805f059a035c4448ed8885301bc036806919a6338c64a8f4b199505ee00180fd02fa031c037806b00d2017c011853b085220443d88cfd196a32942a5817b037a3424785847f192a020c02180d908e609ec67182cd097e3a8431b829d0542343466d85db05291ec6035806909121ec46518cb3037a152c0bd8d011e161404649808301b234146a7804119b2332467f858510951ec62a583ff088a122406480c700d2017c2c887b1037a136c0bd8f0b192e09ec67288150ef610d42c5858f1a221904318481581060b3406b86f49023000c07e806f00d233ac67484450a9633b23d8c06b00d232cc2d8c445196d1646034913b194d13fe84f86388853000c07e817d00de01b4035806919a6333c6568c9b19a2136c0c0844519aa10a472e827709f2343c13d884511123332214c0c9016e13fa001c17d0a3a01bc03680030b22112c2d88df31ad6380c0c0854b085116c62d8854b019244fc2d84735834e14322d8c5b10b22112c00180fd02fa1474037806b1c7236440c0869b04ee05ec283917309ee162434291750b9105ee0bd8fae8c9b414c8ba45b18b22112c001806f0c9a1cd42d881ff114209dc6f2473580de22846c8464d8b22112c07e80c9016e01bc43991668c5b1b4c03b45b18d36060413d85910896000c03791411c421644225806b000601bc8a08dcd02fa1474064802501b60b34326862d0b1616f41278ee10e26445c242848d0b62397c2ec846481330a9404c4713902e106c408464d818e031405b806f002e008c32585f10bf21904424864c8c5b032406380c5016e01bc0128017004617242f985fb09961194316864d852a3bd472c8e5f1c1e1cd46a84591800603f40be80b700de01b40358e2f1b1a37246ff8181037a450472880dd08fe1a6c2c8817b0a9a1a8c389881904f6193470e82cd0f620934127835b0b16390c2e483e30bf6428c40a481980de01b440c8dfe8e2705f407e800300de38bc6c691410b2239442a6817b0d4611fc06e806b1b9206f40368dff0e26050413d8e1d059a1ec4126881983fe09dc6f047b180de01b46ff82cd00be1cac7708f13218a020c7068d4d056a39da326c06f00da37fc06380c5016e005c011864d0be2) (ReplayFast.packedGroup 6 0x278660b851913c127ae5568c210a3227aa556c5150a2e27524bbcc5d0a2a30aa3dec7cd0f7a16524b9c973155a14644bb49738a2a145c4b94d0b80ba342602c84d6880f17e420346c98d921a42683ce7b220134166648edf1a07183c33a86a690870c844214a59944e29640a088f09a03147c3534cfd885633f43494cff8f561faa67ec7f30f7e164a67cc5510cde39f233ec3210cfa1982677c5570c1e2282672c31907f5338e343837e99c3032c0f84ca3994639c218dc31b1f1932e665c8a9c99b709747c04cd98442333619083369997088419e4cc98aae183c2e74cbf80aa3bca65cc60f152d2f263388bc8996f104c2b74cad891e126c32a4cab881e125c2324ca79ede2022652c239057d328e1908f36993b1a142dc4889874e222245ac8b50795326e76686948e3b024401981370e39326606683ce992f0e341bc4c95874e419a649c3b7213931867a6869298030c4c1634bfd8cf20edc3544bfb83aa034242dc8c310b6201253bc6070795133607884cc94e33cdc34a47ef8fde1a52463c7db0c7121161878844918719d430386a6917b2a3c1db8a709173180c3078bfc916f180c3078c60916b180c3078ac49167055482c48b181be3d92455c0cb03f122862158592913b180c00b4889861e0b1a2c8c591180121ce30183ca90cf090c2c4485b8fde3b1242ac6072171212e0e080d0880f0c54203484984721622422c239058d20e681985d2841f083c173829a906f0bac31748338cda19cc53b483181ba44aa35ec1b70d7920be0808f8a9057019476d48298cea45e2413c0dd2269208e20091269043020c88d481f80ca42f240ec0dd19f11f560de87d487830b541e047f989021fe240dc0ef202105ee07c817a8133010404c481981b23f5a40bc2e3216d20560e390c28fd303647fb47e5890e1fa23ebc4830fc914b60df852c85af0b5c3eb47d3806e1f4a409c3ad20d105b60e1816c9023041c89845b585de16d2406c3b71d81202e1ca90548f8f03543e347b18be641223b0c2e905611d0e1d590e88e4b0b9c73f472388ca1c7620584d68e2705cc753470f8b1e193237fc0bb017a0a5401884648df3128417580d08da3127427290268d73088415546b787c6428a326cf950d71190e10191128c5719ec338867718fd18a683685770aa630b22edc59117fe180460145918c0e180c5fd4225806e08922acc1ff05b2093225fc1cd20c9129e2b48032802f19b400b44078d6219521f9c5a32245089606a909100ed07ee1d781ab8d5e364a0a2c1cf079d044e31480cf0c5503f63618728813f015c04f40c980a20202062c1f31d5207c2012c66f0aa2441434840238b1e44b2001c0030b21005e36886a68007008c00180170a8a153400180230189005e0128017228a06ac1fb9006818b009406280b7002e108c2c1850d1ac61a8a063cee1049d028e1428f532189008e0c280038006028c034802300d6031c65784492282451a063c0030146058c011806902ca032406384d909b6101c67740c980d2028c0b1802322b21114676854b2279031e0518163018a02dc063916d03e215142a68025002e108c2c186a303461432063c0690146000c0b2914119da009400b80c90846160c06340c987a601a4051800302ca450467680c9004611f40368ccf0a8a07a46778fef037a323c07e9003097e337207ec10f0d420d5427c8839022a2152063c0a302c6451406340c9804a005c7d040c7a08601b403480a300060594667816300d6451435183eb06f2339c1ad8866814701a4051800300d632bc07b914119da008c23e844519d2031c0de84db01fa337406487031dc6031405b8025002e108c2c18587200633140228119033207ec28181f081fb01a40358caf00da333c16680df22c1031e051806900464504676806d00d633bc2a288371c8222e407e885b06f20ec406340fd9c8222e4034806b195e01b4667835b018d0326051806900464504676800300d632bc07b806d199e406402f8cef0a8a20dc72088b9018f1ffc45e40a3818e036c06a80230892032470b80a31a7d032606480b701fa194c26540fd80de008c2249167018e03546a4800300d636fc07b806d1bee00e41398ddd03fe02dc012801708463bd40898571053a1bfc3928226818f000c01c80770daa45040018023089201ac6df80f71dc600e406280210226352408c817b0332065c6e9405f837a136c0a34023800601ac03780c71b7a03f40b28039228238e406e862d018e03f4001806b00de36f40b280f7228238e406e82250a8a38ec0de847f07e60ec4380814506ae42b4037806d1be601a402f802305e60b342ac422581fa031c037800300d636f40b291411c72037407b806d1be601a402f8023044a38ec0de847f07e6129c70a82cd0e861b4c2acc787010e020c7048d4505020acc75a44a7818e03f4001806b00de36f40b280f70072450471c80dd044a38ec0de847f07e6031405b83e703ee066437c43f380d601bc6de806d1be6017c1bc8e2705b20d6c4068ef8844b03f4001806b00de031c6de8165228238e428e88c31056032406284fd2185044e05b80171f623bca051c0c9016e005c0518fce818f164400180fd04f600e4037806b22821a6c13b811302ca01d46e68db51b46031c6e282251a6e3fbc1f981a101f2366a112c06b00de01b40b28da9030a00e405b805f0106)) (q (ReplayFast.packedGroup 6 0x474e286851108263872879c60720da3c743dd83b10fb643ca8e8c4af083643ae31c90eb0ae90e2e193838aa39f0f2c8cc8d6aa39b180c6838f812397119c31c519987624662292c52501653b7e23f81bf1dbd47263df8806a38f12bc6b2511da23a1a3a8e0c3a523814716231850a877b06fc1de91be9e3b215478e906ca3870e1476451c1870a3ff28dfc0df08fe3b628dec05d0eb91d2633c8748a377400c0f851b98382065a7c4c0df1f113d7e0308f5ea36f16a47435171831245c403c51b58906100c2164217852e0a4c10b85e687d70fac1ef86a29f8b06f47e251b38a8242da41bc5e3106d46c62af85e8a35f036c03d51ad875246a28d5c68d0a0d46a63589062a34f178c23251a58642462a8d1c53d0c713b6e2ff80169ce73b6c73948978006225a84fd09f0d2146866f984db1bf1467e333866306fd4676667858f19d5464e3f6841723254236846807aa3373bcc163519985e60fea860d0c705351cbe0ff872f0ab121161d38844904f11f441343c1836e0f02834c3ad20d1026606b809882db04040b6422981aa08a277cc0631df13c3e2c790c11e1e09428cbc44b007a01e28cac04d0101464e3dd857a869b0eac1a6519187561a8a8c7c32b069d463610d857aa317045476751898a322c0a8c3c2e52165461606580cd0c5d460e2f487250b7146060aa837ea2ff05341bf517984ce0e0a1bec6670cc60df28bac563045e45ce12a8218a2e31c5c36a45b38b6619a28b7c50b0a2214d40e680d0a15b1084856516da1aa049c6e74fe9817622aa112c22519cd18ae3158fe88613447c32a4245858a0b1c184829a823f091408f5167864e42228b1c41f09ad458651685151461381e28a8b6e9bb307147e581f89a7b381c69e8dd89c6b389471a86a51c6d1d76048875ca2b30edc50a5147a172440a8a2c4930a7145060c9850ca27f043c64d513d85be0b942f4513b85be0a4a89bc1c902b544d67088d41054a376a40cc043103144c60e4810702b11d7620580328c3318643af875ca25b03dc0a3512b85d20a6a82fc37f06f6073c0ad4fd78abe3f5a760c6ab1d82417a0c3c2d5030d047e1d6811e9c133824288512785e218ca88dc49d0879063e0c781c302193c367868378a0a3064c82891139c3a1442828c50b0a1a11940c98e9c8e9333343a490508467064428642138cda084c762411f846642f408f51058d0e42e43345049a0922d3208fc11f069d43a620490bca1c7139c74d50dd8bda188414950d1823e00ca85ec329065600ca856c3ad083e42b285cc32d217113be27786689faf3f5c2f450b9865e00ca85bc493099142b60998cb8a157071c6d14cb9a1f20d4c1948032953332e454c4f779eee2daa851cba10c1e2e6a848c13306a94206344906f865e19a276ac6891da9054e0a98378a0d304941aa505f8cea2cba82ac4af1cc541261db8adaa033055c82c50118d063fda803c1050cd12c4e3368b129fff02f406681f89fef0cbc1bd4bfb83be2fea7f7cf711c8d3f5e2af85f50bda126c1d78239057e19247eb4fe98cde313a7ebc3af057e16f47454aa5956212b45524fd58bea3aa27e7c6031b970edc1e54dc990061eec8804cb39b9632cc2248dc89f632b9c48e814117893e862a990fe9f2719b43388c549f1b19b43398b389f1702041404f85881210fa7c0c5530b9d3d36702868e9e971acc2fe904e9e870884538ca710cba163279bc3b707a93cd620b80249143180445048c78f76231a589c6770cf22c4a793c3b7194e2ff20c3c0f9030d3c663428669094f159c2534efb9a1e00ca2c6c58d0aed3b7e16780df1db133963588ce49db7438c3f54d0d9a1a135a3dbc7b70e9a39fe19e8337021e197473f84d69d9b08b411d80329d8f3d0c25d458d8f5a1632051c2cb0145210e33988428fb343743ec438b87163a8275ec0b30ed6149a631c2fb226d22de45b8c6318d539661108e589d4304cc1a74e7f882e15e273dc5530ba139de17d8e6d1c9e0f5272fc3d720de0ce2386c74b0e1939767b584229cb30c8482f4e558bfa1a8a728c0bd0a71393e36587649c83180c6b5451f8a3e230a717ce0f1c47015c0d84e2185f618ea3d5c7ab0fb1318e3008c629c3f180c33c86a69c3b12642324e139aca427c7694e0f9f2606c2706c6030c7115762ae90869c13126429c4e058cda19cc3378b309bfb056c1bc4ded8ac608bc2c44de5893236326f1c4b3096a2a7a6f0c5570c021742688cd1109ad377e28a8ab09bab0de43454dcf816a02fc0fc4dc18ac608626dac6730ce22b826d4c4b51cd9368e0d880e303f1366e17d83d49b330b7c14a4d97882a00ca6c8c5151879363e28a8c389b1b102c2324d7b8c0632ea6b1c6031ac5356632f8d5899b71a1c66d4d6d8fe612bc8684d6ba1423b126b2c6070c71358e25a84ff89fe3b126accec709ad355e2578ebc9aab457c8758e6c94c300945304d538a3228026a8c4b5099f19d4303851f099d353e110866d1a9d326e64d833c9a9f3b1473e87ed0cba45ba4f2c9e50a2e14544e749e5983614644f2430d861a0a026a6c3b71e6934de14f8ccc9a23049c2834d0f8d0e15a43344d0d882e341a610c05b08452ece1928338955b155c67e49e98d0a19a24f0c4170951274e4f089d30a2a27a24f0c5190a2e307a4e5c9e1135f145428b89ca935726ac5d98519135d26ae28a85171355) (ReplayFast.packedGroup 6 0x9ec946861aa52b0744286461b85ba1a9404281b3019a1bd43f0875f09b2136c30d8d250b161102949c48b091a121c6928d2b200e349a948c0cd017218d413d8d1d0c6e3e74694528f84d6321a946c0db1a3944ce06d9132a5170b44899426784ce347a944c0dd1ebd4a1e24f8442a50b073c0b05283807648ca940c0ef1f31452623d840108b144ce1348d1c84d709ac68f4f039a3a09ec68f452f9a5a18dc24080df0b160b2406784d91e06344c03181bb04a634641738d1b218a1e8430b861b0b9a1a94693852f1a55094e0dd806306b644647898f250e56003c12951198012002c8a44f0388723c0a388c087040644ca297c439250234b426c858b010e0b2405d84f30a5e14246898d1500c606d488c8d1d216e387469485cb0c6e037c388511985920b841718d191a42080c1ad82530e0e4462458c63711614a06696848b091a349493fc4e51a5549f60848668a4f70564689527589b2136c93a527985da00b408592790cd2440c342825ea4f300b417685ad06ca097a181c63706050f861f08d1ea467347c1318d16a117172c14d427584ea345a83ec4490a8234a27dac47d08f612046928d271a5a168c8f44f678a8214e27a8c1731ea10dce7b5908a801b14840338d1d01be00ec03d86d30ee23bc40068d19059a07fc772824d1a5a0d5c250849b1a56349c85f91b5037a06e426c8d1320fa3452006c5211a3a037c01d807b0dba1e6c369877108f200342c5926d1a5a128424d8d2b1a4e02248da84d909b6344c0b99233226e0dcc68a8d21036e3ed2006c47901be3d9c693849b1a5a18dc00684c0a4ef03a484d8c870a4200ec938527582c2344a939cfab09ad49c606e807a8a4311242228c871f56348a1b4c29f060501b61b48d1e801b112424587c91ece10cc0068d270a4201b4695436586ca347a72bce991a4918b60438e56800309443fe8ef1000218b2935cee5085d3f8600980229dcb037c16d84490e1d1f3e166806510023b5c0fe8203053a3ad468d442f990e09d613a8d1e828b00040058ee480db11f403687cf1e2210bc1fe80131fc101b624c809100da06cc168863708fa185c2e58e1d0a1200bc68a81b7036a348468982ed06e603440a281eb02b13f86168863708fa387428485cb1a2a06dc0da8d211a2649ac68c858f0c2e3f84127526b86e63d960b88d1e801b0034168863701be11f403386f51eca1e6c935526d9a3a0b4406f84490e1e3464936926f84c6347a936cd1d089218dc23e80df1a2e00ec03d86dd0f363e24935c515098149a61368d1e9f7b3ef41e3c1771a3d05c60d98fa702e2041c0af8d15036e34841f186b701760f1a933c0231a49499613f8d1e8b3716842cd5263968a0edc5695159968e0edc56a504989d619a26cfca291a67456451e4d2fa0922ea2644cc8905460a7c6994c899a5e0a846cf47338e6635bc68d82a51ab51cce6ae8c891a3a036c3994d95a4c636542378d28a4c711cc2338d269f6b0b3c7af44bd81ba3ed425e4fe7810e3f9a864c0d5219112f623384bca24344841625261802210b292fc3b715a103b60769194a4bb0edc565525b95f614644c24125824a4352422c5fb1089448600c80292241496606f91fca4af0eb409990d49ee7022c0478f72a2430c4c1234fe785aa3be26aec2a3054235727f2c5f51fc935fe048808f2241330e7f385ea991b05946bf4c8b991632266618c89053e3232661c2a10546330a86dc0c1017e0f32818c0c30182024404790da99af00ac00c842299830e9c8184c8b991633041528cd6a4ab00c40178330a4a708d48345251874a43e2927c6711a0d49362889203a406142a925ca7d16de328c56652498a2a14644cd5247811e02447ed48678bf610844335245858a03947795243875608d415f524184920a0291fc5b90b9148f607b81bd028d052607b8148840b07fc10283369f0f3e1c8da40e781ce123c265514d81b246d4235914ca477097c1405239837644b291bc0ef058d465e06e9196a46b11ac418523382b200b412f52318d0e0e0a917c5f50aca17a277ec1c11df948b61ca8ce4a4570e8481851cb8c02472c87b500789ca3a627e3d007006512fe28884bf0a153c1600e8fc68953036c782433b89520cea914c4af0c7d461e2509186830306042fd9012a44b0184912522786460ce2912c06300ce32d22e8c6030ba1488e8fe8e7a9ffb0e1c7fe470f89161c3a910c0d500f5487e24884408cbf197c270509fa13e18fa90ec02d026d486e07d81469d57401c09b435d8c4e0a442f4404180823aac1ae8094a433431c14952178a82143290ac40d0845484e2c391d89eab3d54180521185b21e1a907c03700f1483605c80cd0995482e2478d8ca41311542855207832e47ee00d91faa40b00bc00d85f30845480e0e68196a40307440af51ff80ba00cc20f91d88b0316048ec51fd84020a7c78047339a3a345c3998d1aa3f700bc21151f9884600c401783311ed547de04382cb053e3b628facdf306b6389a8f9c0e9038607e28f8c1c31b4544de0839136a3df03a40fc51ed82be057405c91eb803602028f4c497081e110a8f3c00d23cb004c40051b18be646c230ec48d0c39478e031806506c1478689482808e7717e439d51df873e33928eec10102b9476e0968354a273036c89c807a897b11ec25e51d980ba091a8ebc13320ed4756337860f0d4d)))) (q (q (q (ReplayFast.packedGroup 6 0x2b41768d2105ce346c94880bb01ea186c24586bd033209ac1e98ff31a3d09ae94891fd2465053e9488171015a033c0838d15010a00bc1358d2b091a053c643845b1a4a16ac948827488b74a442c78275908e09d20a7c17100ca041c68a808504ce3c4c78886f31dc2186c0a78d250b1e008c3fe8013000a0d5c21a8eaf09b2058c0af414f815a033c30d814f09da3f7a0a7c02f029e10ea135c02f04d612042458d290c3a3492135d29102e2041c68a808504ce02b4067802f0c3609ac692858f0ffa0d5c7de426b89e610ea0b8c0ad019e02ec0838d150212099c0178021004e02ac0dc81b71a56348474b9265102e0bb46968c871a3a34641358d250e1e3b9483e90b71a5102b60838d15021200bc0b8852d1a4a02b40dc8d2b04d713cc74f8442815b009c010861b02e2034484d845b1a5a4a0468e86370902034c0568d2104d634640838d15010a13143e7461d89e63f4a262c52d1a4a1314693858b09da47a22d5c58b087914b622d8d2d004e008430d817101a209ac68c826701a6499484d84f58a421c3c64344c588aa041c288445b804e008430d817101a202b4690826b1a32041c084802f0c3a1b14693852d09ea131433485e107a2346c1ab81551ef61ca43c4845a89eb186c05684f51a4114b630d8109015a348430e86c51a4e162c2d5852d1a491b162ef84f50cd118760b880ad1a42042401791270b1616ac692852d08ca349a296c0270042186c0b880d101a609ac68c82670906499484d85210c9a321a22dc5cb0aca116c94384031a4913d61bb83d082e3041c0b88d25093a125c28941718a5a34a41358d1909ea05c468d847900ca041c68a808504ce03d430e8d2d0942126c6958d270372100c05986f50e361e3c0c4851908ad18761018479020e3454133801b0046163c398862d0ef606e430e8d2b08061264693452d89ea05c468d8479017a02b4690826b1a32041c68a8267004e124479684931a4a34b4695858f037218b227ac0ad1a42186c94d8d2924ca321c06d8d1d07ce1baa0b8c0ad1a4213d468f836702e113d623c826b1a3201940838d15010a099c00d86f31e261bd47708f110f1e13d4696852d092e123c6928d290b1e3f8430ec0bd0f92321c0ba80808a5b041c68a808504ce11e41358d1900ca1bd43c784f5005a0a6c6938479010a099c03286f50f1e172c3d88479005e006c22d84010846348a27ac479005a127c24d8d251a4e100c84540ad815a1c6c08391331a291316286861b0a5a349423e8d29098a120c69344c58c621314883866909ea14e2296c4f3250d02b60568177020e34540db826b1a320194042810904ce00bc059852d1a56187423e847b1a4a349c27985ab23d1187605681071a2a06dc042826704d6346403281770166009c010861b08f216de84d80d08a5b122469285ab224505de01080270c36034c94d80d1092a34a2056c1071a2a06dc1358d1904ce03d40108027005a186c696817701a64a6c0688d290922124c2478d251a56349c2c786a5015a1f443c6861d0fae172c14d8d1a815b4a6c69484931a5602b438d876b031214a40cc853b0e2505de69681071a2a06dc1358d1900ca021413390c31d6202cc789876b1e2205dc26c852d1a4a163c8f284348a5b1364279852d1a5505de0838d15010a099c0db826b1a32019475886f30f4200bc0bb8d2b0b6e163c21f8d248b6f1a94133861d0b9616da0bbceb1005e3fec6928d1f0d8a05dc90046c584d634642c781071a2a021413381b70d893ac60848107091a122c2438d2b1a4a349c75891e8a18734b41358d1900ca041c01790c30d0a4a2c240848b1a523f4c692528b9a2a06dc042826701661c6c899c1b701ea06322dbc1071a2a06dc1358d1904ce00b42db50c38b1634b40838d15036e09ac68c810904ce00b433485650b6f0a6c68d82030b6e0a242e68d270c5a00bc23c84648b6f03d439c871b031909ae036826a8b6709bc9418c8684d70424016825f04d634942d7c5af0b6e19a2135c109005a097c2d68d2d020e345413390c304d6321c89985b3037234ac2498d29250709a4936508ba116116a2d9c5ad04d6321c696848b00ce02142d99282a1874a3c01380210c3603440698109005a097c2d68d2d0916019c0838d15010a099c2d990c325074a0c75750c3804e008430d80d1037234ac84d90b324d916ce30d816302be1a142cf866884cf0b242d98d2d005a4a8413385a504bd0d9630d8fc5029634ac26c90c284cf4a841338d1d059e0d922d9d28b254116b62d685b2a54334641668d1d05b234841649000a53306fc0b883671a413e7e824843e8fc3168c83d46eb82e63c1a30dd28d0dd63e7c69487e11a4a03342258d231d0e168c30d8d2c8dd73e7c69486eb08f6349c23f8d2b0fc2401c69246eb9f3e34a494d929924d234640d99265038207146438d151a42021416c86eaa53703749465299a51a162c3f08d250366033494d843d20c210246938d2301124a6294dd2691a320b6494d5299807a3d7a3f0c7e125314a7e2228fe28fc33e7c694847d24d2346493281c1038e07146438d151a56348406e84db0fc14a761ad85589f3f3e7c946529b838a348294cc1c31a253e7e06680b90c363e7c6965297a0c2349a948c0db251b4994643436586ca348230dd29300c2070c0e081c7038a344c68a8d2b1a4249a468f8d192522) (ReplayFast.packedGroup 6 0x34640bb8d2b01e6008401392651d4a321c7728d2881e709ac0598d1902ee34ac0118d15015a344c13380f50a12349c04480f3055a34b41788d2103763db2156c0f3004634540bb8d2b0a12349c13580b31a3216ac69280ad1a26099c2c782531ee234842e682e91a3503ce067826b02ee34ac0568d1301ea02ac94d92911a52347407982e505be052c6968d1b0e061e241b2426b816634640bb8d2b0b563494135929b252209c46948d1d019e03cc17282df1a5a346c2c7864322ee0d92135c5ab1a4a02b468984d9016634640bb8d2b0042009c15681bb1a4249942a2826b190e34b41708ea51a523b9468e90b307ce3ffc0c28d1e85c3033c40a42ad8b6a02b468982e302820d5c1708d210b56349403182671e261b5c17380b31a32008c68a80ad1a26018c133802d0c5a200468d81ff1d6a41d468b82ad053a0f4c76c8d1c85cf10ac03e928c85c713640bb8d2b05c609ac69642e18b5634940568d1301663464031826706b60b841718d2d07c23c4c36b872b05ce10ac2ac84c5085e345a173c26701661ff468c42e3816634642d58d2504ce163c2da87fc85c305dc69580231a2a0b8c0598d19015a344c03182671e261cac1708d2d05d63dec68d42e18b563494133858f04a102ce0bb8d2b01660b9c68d82ef1a5a021c13382e11a3a4a440568d1300c60bb469081bb0dea1e3c1b2c0231a2a16ac69285090fae349a059c1771a56008c68a810b015a344c13380f50042009c016861b04e202cc1b28d2d0b5a0f84250825f01a20d5c79281bb1a4249e429c81ef07990d96221826f190e16ac9418d248167110c2d58d25016616cc69640b3815a344c22d813f028205dc69582710b563494031826701ea0f8425080b31d460d9222dd28f0b5634940568d1309b2110c0bb8d2b04e2099c07a802d0b6a116c0dd8d2104d634b4800926c8b6b05dc695802305c6345222dc0631df21bd477483570ef6001c12f858b0f91110e0bb8d2b0042009c7528d2885c7022416bc5091a4d09c601080270c36034c94d80d1092634a20bbc177031b49a468c417785ae34742d58d2502ee34b42c782e3015a344c30d818d04e216d2171c5ab1a4a02b468980f505be0b8c68d8d2106b6110c7e2417785ae34740568d13037a16ac69284db04ce03d430d82e502ee0f84792827186ae09c21f0c02d010e022468d8cbd1a4d05c62c7817085af4a440c6c0ad1a2606f42d58d2509b6099c01681710b1e34b40c680870112346c693827585d632f20c6c0ad1a26099c0de8d1f0b56349426d80f50c363c941ab86b682e340b48f38434804705c40118d2d0042009c30d82e502ee09d40118d2d015a344c0da80850b563494031826708f2126c25084950dea349c6958d290ef6100c26d8521085905c60568d1324d234640c6835b1a420d5c0b88706831b05c42d58d250042009c30d818d1a3a4a440118d2d015a344c0da80850b56349413380f51e4a136426d8d2b04d7128440a418d88f211f42db4171804634b49348d19015a344c0da826701ea0bc41758d211a3605c40c64023a4d234640568d13036a16ac69282670b1e122c011826b1a3a4a44389835b0dd63482135c0230b5634949348d19015a344c0da80f505be0b8c68d8d2106b609ac16b40238b5634949348d190b1e02b4689861b0c3a008c94885b51a3a09c61ad83e11a41008e2d58d25091649a468c858f015a344c0da808500c6099c37986f51dc21dec38982711a3a116c0118c870026001421a81411d5d09c60568d1324d2346468f85ab1a4a122c0da8267010a018c3798ee10b1e09c48978d168e2716ac692848b015a344c0da8267010a49a468c858f0ff918762d58d25091649a468c858f015a344c0da808504ce0d5c3fe85b58b5634940568d1301ea0084013861b01a64a6c0688d290926123c69587d51a4d16ae30e85ab0b5234622d5c0ad1a2600bc2d581bd1a5612747e445ab84ce16d430e858b015a344c2d5835b1a421bac2d583570e0f186c1e846eb85c60ba468e8d1b252218b22dac5ab06ae02b4689802d0c364a4c68f8d2d0b6a346435bc35b0d6e3482362cd21211e346a079c0ad1a260084013861b1f2e03cc6908f7506b6346230ec02f0c3a10f235bc3e31eb118762d58357015a344c13380f5005e00b406780bd08f2127424b849104be34ac6938d291a3206f4044929b06b6348468f861d0eea058c35b843e8c3b00bc26c843e8b5702b4689826701ea00bc2d58479093a125c2488d2b1a4e34a40de808925363c9426c843f0b56127469580ad1a2611e40de84911a524a6c13384971a4e022403186f31dc2162c2d482511a3116ae2d58d2921363d8a2d5c02f087649fc94d802f087a162c21d84d9015a344c13380f5037a11fc79280852232345468c810b0b5d1316262807a8a5b46bc262c0050499110e383864284eb03bc06841718e321cac101814f86b60932056c0ad029e34b41778d1902e20bac68d82e51a3a0bc46908f7b1a3e0d5c94882771a2e0af414f8d3323f905c60838d1502e203d4135c26b0e51053e056814f1a3a0b7c1708d1b1a3209d439484430b160b4a221c2750e5202b40a78d1d05c2346416f8d1b0406499c05680cf005e10f213ac1071a2a05c407a826b8e2e06320a7c26b1a4a053c68c80ad019e00bc12d84ed088509ae0a78d1924ca321c03081071a2a)) (q (ReplayFast.packedGroup 6 0x34b403b8d290c6e423c68d82cd2522051436d874706d2347c13b8d16800b04f403b8d2900d60004692806f1e0649a468c82cd24ca321c010861b02c20d5c0a286d31de23dec12682511a3600142c5808f23d23eec0688d271a460bac1358d2c828b04f403b8d29000234949328c870162409c691413d81660004692813d1a2606f493f413d800204e62768d24816701dc694806b0002349478192691a320b349328c87252202cc691803d08963d7c0a280890b164a5a059c0011a4a102409c8d1b011e01dc69480011a4a01bc781861b016610f484780d108763484175852e816701dc694806b0002349478192691a324a4424f84971a5a349c31b8089027a10fc2c580b30f9e348209ed265190e0184781929124d2346416680011a4a125c693849d1a5642fc3a080771a52127c6968637060a0f4c09c8d1b0c36136409e90471a4104f678192691a320b349489265190e018403580011a4a125c69380890dea1ea424e8d2b217e1d0403b8d29093e34b431b830507a61a942958d1f0a7606147ff413980ee34a403580011a4a3c0c9348d19059a4994643929100c2021c101862d218a3c4c2c58f530dae02c4691840920c2448c6938d2d0b9a0a22058c03d089649c203bc17700023494248806f24ca321c78192691a324a4430d82530272423c68d82d30b163a24691803d01621e2c36b872b00ee04f47bd40b18002349424882d30b1610f41fe80b11a4e34b430d806f04a604e484787e51a350b4e0588d271a5a000469284910c3601bc1298139211e346c2e692691a3201ac78182cd05a61cc43af8f7f0c2d094e0588d2701120004692849100d601bc78192691a320b34948861b04a618b405986c484a73c0c9348d19059a4a440588d2701124994643806100d634b481587410002349430d858b1d12348c01e8eaf02c60b5a059c06b1e0649a468c82cd24ca321c94880610042186c40087fd000a0d5c1ad8eaf0166344a09ccd210922186c0dd81bf1a2634ac2798f668163000469290610b1649a40008d251e0602c4690806b1a320b349488e9909b2094c2768d1281630004692840f092201ac0378f0324d23464948861b211e346c7e990610b161c4427690071a2606f4695406b88f20004692806f0c364a4c696806b1a5611fc2428d291a4e3bfc83086231f3901ae9498d2d00021f8469240018042186c00080b100d604e426c800d878e056a000c0210c360b8c1ab80011a2605cc0ac400180020b8c1708d2124ca321c78192691a320b340068d2900fa4a44326861b037a34ac68f907d030a215a09ec3570042186c0b1813d24f50b8e000800d1a5249946438f03252249a468c82cd00fa05dc696864d088e348c12887310ebe0b8c1728f0f1a4e123c90584cb0b963fc2172c1630042186c26c813f05c90b8e9348d19001a34a403e9265190e3c0c16682511de21b4c398877b00024a44010861b00ee001c21a84d9015a344c0de8d2b02e3124c40a4001a4d234640068d2900fa3c0c1669265190e4a44010861b00d604e426c816102b60d5c0b1800080fb163c03e413982e2122409c8d2a82e300346948f0324d23464166929102e201f209cc00d1a52124c9328c87027241f42644139801a34a478192691a320b349328c8725221c3c03e406b801a34a4035807d82ee34b2035cf0324d23464689800d1a520b34948861b091605c426c84db1a5615048a2400d884a3c0c9348d19059a499464392910c363b94006844908fa34b4326858b05c6346c04782eb01a201ac6898139101e01843c38f131ebe1bbc369872b000a01f40a0824c827306ec09c8d2085c749a468c9265190e3c0c166847d25221124326858b1dca34b4212800d00420b8c69082f105ce04e46898ff9011a34540dc8f511a5504e6178861b036a06f468a8d2b011a3f0406886450c8204e435142e7a4d23464101808708fa499464384491e060b3494880610042186c3c38f130dde1b4c39584d900fa09340b1814105c90b8e9348d190406021c23e9265190e112478182cd25220184010861b05c61e1c78986ef0da61cac26c807d049a058c1ad82e582b6344a171c47d24ca321c2248f0324d2346416692910042186c0dd8d1305c209343988ef10da646bc03e800702c6056c26c900a85c306ec68983571ec90b5e168854b1e0e0f4c1828635098d0ab668f9299037a344a138c44924e109ae252844b1b2a12f420092710c021b4c3b484588167058c0ac400d9a4a3464059800d1a2d02ce1668067253611e4010861b24d634b424d84a11a4e34ac04484030a4202cc37987871e263b843698f11085a49d41ab84c5085d02ce010861b037a344c93280b3190e46d43bc877b1dc21b7403e84c502c609aa006c2f3019e186c939800d190d09ae1ab815884cf157c2c4417781e2191c24a8f9c81e710241f940b38042186c26c80ad82e6056a011c5f5058d00862d58d2500463454010848909060b5c69540218042009c30d81771a5603cc1568d2d0942034484d80f3055a34b41f081771a5609c413580b31a3216ac69280ad1a26018c1338021004e49948c38521190e347437782e10ef21dec77086dd0a5a04f403e42e18b56349429081771a5609ac0118d15236a0b5a156c0f302ee34ac01080231a2a0ab468e8f9b1a5216ac69280b31a3209c4133926509e90ab62d58d250166) (ReplayFast.packedGroup 6 0x407a6d5c22b046e00ca6cec4f9075e365e9248b650a2e265a4f3c5150a32279a6cace291c2218dc7164d93a0363aec0cb4d318d42162413391d29a5b09a410782bc9a5747ec26b4d29a3f64932693c67316110b5616c82d51bcd349681182bc9a4739ac12f82ef23610d8e1b183c89a43072c80d4d1f89d2347680e850c9a37498c5ca4d198cca430268bc1092509345627e8e990876344e24e850a962b19cc3368b149a1f015c26b4d01823a04ac0194ce18cee340265ec3a7245532e62408f88980300b4600483f890620fa297c6b10a5d329623e929e992f05fc8ca40ad838602b264ac39b24a5160610685808e7703549074315862a1cea644c0372441321e0b791f2906f126c41b462b8d1a18aa640ced11d8131ee2f890dc848b17e41224c798ce233f2600c01b20a120be00d882e8c5719b43154ae3865a343a52ec40909ad0fd61fa912c9487038c81148c781c645ea44bc0591d8521d60da921a87d3015c205842287bb0f741f486a28bc70bac2f1903690af06fc35290d2908f457471c44f58cc6199c27a480f8262048425347e59e7a3b123f0c2f70c1218ea3ecccab0a151f5e2fc8e848fab050422d4365838e0d923e8d0a10d211f3e250862e8ed711143b547c988aa11da3dec25d192d1e3e30386750de504ee09f813b1ddd1e362fc8ea88ef3154487f476b8aa2164a3afc5fb074e0c3c65242e3874e1ac417147419c16352c1508e188e631cc463d860f19011cc6301860718f11c7e63f8c850c02320a389cf0d02b11c468b7846101a21c3629b82328e13180c46391008e0f17b42f382eb0c611c16359904e8de71f6431c42ad8c0e0ab2377c54b1e51187630e8c891a611bae07781f88dcb495480645218282148236dc5011486145452046c585020bb412f438b875a0e2a133c5f304cd1ade11087bb0e9639fa326c06300c205a2321cdd71bb60d6c6d04641826213546cb462d89d24802311c42f0ade3adc00e81368c3f03bc8dd406f80de43a230ec093191236741528daa8c37024c1508d3c8b9b403421d45b781763382052c0e3014916d66e48e1e8b67180c73d45ad84e211f48a7405580b201540d845ab816a02fc0fb459984aa3b520a9c39104b20f0c0a9458f8bea32522acc32722ce3bea297c3a71b2514b681f8241042514ae1d582411971148608a81670e1a3afa27ad00d087d13ce3579062898b3b6c2dc44bd95c6145456f449f8a6608ca24ac39b20d112462fc82371801122e310861e872f0e941cb4389874a470402c91c282530c9c1c4812906a1116e34a81670d9a1fd2221c3ab20b910ce1d582351ff910c61d2832723820e1479c83fa885f00bc00f813687c729ac52e84b314990f8634e86a107f50f1e16e8f4086d336fc6c1816519d90d96753853886bb12bc70942e788561662172ccc90aae1ef2171c31507f50b862b2855f0b910b5e13483fa85a7020c16582a11dad0ab62a890ea84d717c43d892150bcd098e3368d0c84a7180431c42138bf61622101c5ff236102ce34280b316e502de1d6903881671a14340850717161a143408d1116aa105c76287f30d9602dc28e91410a1602cc5c2924f1702170c5c3818d96ca061630190e081671a043428d1108162e2c76287ed0f7621d444b8461030a2e0421180571a1602cc5408f4314620ebc2fa82c7058a0b7c5fd41858d021a146888875112e198c21085f30eba0d745fd40b7971602dc76287eb1cea20340f08b4282c312bc23b414f8282084a0a2d04b0ffd02ce1d68665016504f620b918c827317d491782bf0bfe43c205bc68715a102ce099835300fb086c26b84170af501de333866306f501ce23f81bf0f0d01b617890b480d70ea4821402191f2245c1db8904802703dc1ad872e800f11fc06c846b03121c7c38d878f0dca115c0038096801b0e948e1400980ae1d72002c1130c62126c2f64001831a347c00082cd04f63472000c001000a0024692909b1f6a11fc93f4009800211f484d4005800a00241f18d1e8013001400080bb0c360f32002c001000a03bc68e40058002034c9328c8700c200146898d2103760024789872b0e0a1e1c36980bd00d6348c0068d1906b61c243fe852d029e004c2c58073001e09c48888d2509b23eea006c0051a2634840dd9265190e018400080d300121e1c369806b1a46347c131800d1a2d002669080051a26000405b8021010e02240058d1b1a4e002468b8209237a348c03586d31de2053c9378d1880d700049328c870162426a004c0891a4e00240028d131a4200049348d1906b615643968ef11d461b4c888927709b2395a006c001017a0032009d09b0001003693b91b71a49001600080ef000a04e468e806b1a320b3400284d900da1b4c3b88ef1001a01dc03e824f002610c203bc00509b201b43698771001a34740358d19059a3bc40108d2908fa10b4009824d06ae3e9c68f400d80da1b4c0358d19000a13649328c87089234a403e84e9001a34aa036c0210c3601b41e3815880db34740358d19000a13641ab806d09d234aa036c2cd24ca321c000848921361484138852d000e402c398406b8042186c1e3806d02b1003624487710002499464384330892426a002c0210c360032000c0011a4a02cc002849d055a34aa002c0011a4a3c0c9348d190166001468981bb1a42186c0da8d15011a01bc0de8d2b1d2e))) (q (q (ReplayFast.packedGroup 6 0x470e28b893ea37b30ec28c8a02a37719c43398b109f2314644d14e2b9c52389c6dc8e251a823e4471551b7a36e1d443fb86930ce619bc59151b7999a2b4a8d7c3af013a12428cdc01d0456466a8acd15917392b3e5ba8a2f19b22b3a586c66f161945768ae8986839734840e59065069d469e568914f8a2a2b32893cb8b0a2a2dc22fbc5f700d53e26097823b045a3e22097c3ad20120d540978ffa9f130eb47c48ffb069d261e8a7898690af123442b4987930614544c34dcb8c1e372a586c6710ce62c3246ad12711a9464e4c58519160132fe65f82bea31b038c1615187883e00ca2e9cd7b2142174a8c1c519192630ea4dbcbbb0a3226da8bfcb050a32263a4bdcab10a3225ea8bdc23d092945de28a8b6ca2e71454582516f847a476a8b3c5fd1d05453e28b914ea2bb328c4b945378a16144433485372035453e28c8afca28f2c2428c8990976b14645da50eba1d62e0258bcb170a2a2bfa4c4c9890a322bfa354c66d0d512a5654a8515152101de03b8f74a267303c28c89d8a24f146449751198a063442888c6b31d053ff611e8ffca21b17ec7545105847e08bc01950fba14233221f2c3c306f10f6e1ed83e4a1cb0eb482950818a3225c21c7c55f210105461c783c502a20de272bce5721c932fe65f82c283ef02f406681f692f325e428c8aaea1e33adc84050eb8a2a2d9a872d0e513c543a686382bea1cb146460c4e578a2e395a86ec50d093212fa869c16d06f1085e10b85eaa1a3135c903850ca18b0d9c1bf4e518172394255fcab30a2a2afa861c04d09ad42fe02982c686e30dc427b50bd9b3a0b121b3c32706ce056c080834e8ab304d42ac50a18a3a48225e5d0a1179542e65e585171361377e29880d0870b0e148eb4abd9bbe2af2609c51518251566091803282531a1c12e8391217204a42ac50b9865e45fa85ac193021942ce0908032a15b342c7db50a18a2a2ed284dc2cf00e541be837905e825308ec0944bed97da14644e0508f813a108a4afc95f0a3229023aac1c50eaa07ca845c3a5245941f60998d0ca0ef118c2f350759cfe2d7a70fc5031c3d41a64e3851917e539fe8278e7f03d23bea73fcacb1cfe427459e5063861e4784444505d872a307257cc6911d8a19cc57c50518c4a189c0684e7f9cfe2cf27e9cfd3203d0a6686382988ff740343fd4e3f839614324e1c1630a0d26f671f89c2872f04b41cb49bb9376146428b8be6937726f428a89baa09f265428c8b5086230c1c18880d09c7f14645f749c597e214644e24bab8a322eaa718c1c302bd36b605e80cd03e1351e1b682809a6b34d46d082a31b59350e71f8d4708d6119c6a14d479c6211cc6a34e3f9a9238fc2378e32a097105c421cd5910853bee77d8b5495432a8428a8a9ea07f0ebc26b8f0520660fa47ff81f90e4603bc0115039a26e47c27e2d13123e13b060998ec09f1f032c7e24e5d9cba135a37cc3171f1d000e00186f89097000c42548978006225a6d5c0031b5534060018d00901f000c407471180061c4218dc0030635190600186408a57000c295452d800614b2253c003094d3c660018f188ab3000c2ac448b8006122a004c00300110dce0018372a067000c8de406d800601b2816c003220940ae001903e9f1f000c7c75029800647fa810c003230d2fee0018bfaa02b000c8b7475d80061d72805c003228d047e001811e9ff7000c85e4ff9800642b27f9c00321713b360018ecc8e3b000c38e4ff1800643ea7f3c0032165205e00188169fc3000c81441d98006076274bc0031d2d034600180d08067000c0194fd39d3216e27e4c3ad20c53f1e65584f69f8b000c06681d89f8315948c14fbd8842443426b4fbb80a6135a7dac6850a0d3e9e00191c500653e763348e5b8006396a727c4291c9e3882101c28304053e6e2fa86a29f2f0ebc5154f9189b63b627c4c003025e43426b6cd6d0d1d3dfe080815a9eeb49f40ad4e01888e3802450c55711413db61ff841c9ed30f9c1bc4f678e96435a7b2c12d0a0d3d8e3008e209eb30bdc3e84f518bf63a127a0c235016d1f4633786010fa13ce6055807890d71abc79c4003800621aa79ed1f51b893ce62fc91909c47016c711439783c2141428189d3073e078427e83a51d920e5c338867324b50e5e1cb81e10a06086c796c9cb0d1e464c26b4f0f84ca48fa783c5e70bda0bac90c42e985d23462781cf0316a212cc5ae4f03895a12d45b64eff8a32267277dc51516a134fe63080db02d5181630284ab0c712c5623587c69097023442547578eae352406f8d3e8eaf035c06c8e168e2f19c458a43c1836e0f043ab871703153be6240863709813bc60dd8fe69dd3157c6e487069d77157c75d4ee58bea15b414785e8991b32346734c1d875643924f3c9e713a2145c60e4edb8936469a76ccca52042405237cc08f0df13b5e0428f689d7b3e444d34d579da640cc6f0406980d201347e3489f913e3af20cac1950a6e1432471c8ed11e223a44718d5711c13b562b584630bdd143e230850e916312044584d5d9aba0002287c5310a1d3b0e232850a8e63021c1658f128e3f1cc438f4ec1870e41da653cca710a93aee11c82129d630ebc4d24eaf851e15b48b94ea58cee1aaa03fc07f05013a262b682189cff49745b04e578a2a273270fc995022a241a708c08b05791f963f283d69bb7009c09b4dc98c4e) (ReplayFast.packedGroup 6 0x4232114c03704510b4e06b82d285cb183c172440585a222c21b0c4490b590b6e3a1852a855319cc8d2424f85e6186a003c1b9000d0606071818083ff0b6c387412f8bea3f5a08fc7430a5903f633d88a0818f047c09740a39e86285200acf43146d002e2df85bd0d1a41d400a80c70146093c0058b27161619c457f8d6d0c062ca2005c0150d1a41d406380a3049e1a543f5858b0ce6328c07e800b111624641af8bc08017162c00587f70ece1fac3f6873d03fe0aa4486835f808a1d4c19091e30ab50aa615488c083ff10a4624400b91ce002c52840fd853a328c339868d20ea093c34a890d16ea002e02287eb0ea60c848f187ed0f9604440a081ff06c2002c81e912f01fa089a127c6950fda1d2c3dd87eb0aa644048668fa12096105c19a8d590cc219c457d40a3818e1a3483a80150d2a1fdc3b387f50d9a1fcc36587ed0e9632a491383390cba19641278b2715ca23ec3028d3f014610a450f40a390ba2b9434a87ed0f960a7459488731c8217441dd80a2849f1a543f68ca90f763e845664117821e1012063c68d20ea031c0a28a82818f1a543f687bb002a3e840a28ff9002b16f43469075028a2a1c34a87f70ece1fac3a987f30d961fb43a5858b212200545ea8c47117e2c944a18c6f0ce20c8465181411d66045c33f836107660ed4102824f10021ca425586c31cda089a00ac1450d1a41d48488a870d2a1fb43dd858b14e2088c10e83350832114c34a87eb0ea636d47d8891d15ce2244447835f06c2044400a82d9018d114e0a28453150d106620c85550ae9114e34a87f70ece1fac3ce87f30f021fb43dd90e711fe2c3c599886310c22c0c75981110ce22cd420d84af1ada43fc229860b0c1a196c2aa81651dde442c0df84dea1cf324c5d15091950e1a543f6874b0f7632a419c8b250cba43fc581506f895e39b2825c6950fda1d2c3dd85532096440281fc115134110163f687bb080a44027fccab1152229cc7e78ab2872f0e548b78396869b495c7fc430784b60c1c1404145828a0d341cd83ab046a476a7a0c51913191256498851911ad0d360a2849501430c3c82e8395046a29a409a834d014234b22c6c6850cce16347fd4bbf858e0b14183829a892b051424a8433046a29a484881450866125460e8135046a29a42df8bbf069a0bcc8b9434d869a08d414091290102439c05d8d18977f051424a8c1d046a3c2c6964495828a16f4219823504da2efc1d590f90d0a13e424a8133016e199c386903f0a16147427291f4977f051411a83ab0b7a10cc2df826d177e0d4c7a091830b6e41ba8c1c03121bb12fc23280cd20ca4372837c145075608d42de84330b7e09b45df835304f60a6c78590e6977f1a3483a86650cce2efc20b906f0bfe16e436887d8a2e71c5c34787f70ece0f6444089b71c822d22848c4f9092941be34a87ed0f7641bc5cf91011a360f2c63a506f8e2e35b45b59101240230aa7c9c40b09aa119470e8f4b819a43425dfc34109ad05162de81449643107c7fd498393122b5c4c2898d1306106c9274ad78a322b32440c9b90a322efa24ac9eb130e324c4d541458b7e05121b3cd1b2139051624a8367028a2204094449586ce051456b850323762e4434787ed0f762c844d18495027b04f47ab4b218a2e2e1a56bc4fd06cf2c84343832704ba0e1c1bf8ad7074a470441783270d0e0e1c12e837b06fe073c1d28367071236a256bcb21064e1a1c1c3825d06f60dfc0e783b1028a2b5c0ad906f004e3e4c34787ed0f7647cc8858bd6964345cc590868d1e96141a590c1451f1a1a443f687bb17222c8409984d7082e44045cf4b2193462b648c189b694d30eb4848414594d205141cb83870d0e0974193837b21b604a20a2ca69064e1a1c1c3825d06f60dfc0e78145074a47041c48367105e36a22c6c4390b7105162c683270d0e0e1c12e837b06fe0ec456b913702892b5e1938687070e09741bd837f039e3d147e583cd15ae0304576458d864e1a1c1c3825d06f60dfc0e7858d074a2c841b34da9a1963c62590c3270d0e0e1c12e837f1d82347a2c6c3270d0e0e1c12e837b06fe073c1d88f451f960f340608ad704362bb47ba854f0b1a442c5ec4aed864e1a1c1c3825d06fe05548448ecc95af0e1c8269195050129a6346907522e646641cb8a6923fa481c56b4a69872e1c5c5ca85030d1e1fcc3658aed025a29a2576cb21144e36a45764a698d1e1fdc3b384d7082e341c5345199a2e646ac90491e5074a0e5435981e923322684907c51916d5466643991991c8147968fe8ad70e2e1a3c3fb87671692479451b52099e961c5c34787f70ece28f42148b4ea35745cc8d5520799262d228fecec50fda1f2c33688730c06390468d8d9f1cf60bf485382fb23f945ce27c9172a403346c4398b8e94d329a48f28be2a3ff01bc78c517389fa1a148b98d97075a495c0998f571f120d542b384391c5e44c427b851d04ca47d62629126a2e7432c34683950d6a45cc1d68e54a2e71a543f687bb22e6272c4f491f38a9e159c2b485750ab210128f8c23b00b60d528f3c5591d9a0d528b9c34122e6135a8f2c2fb1e6e2e8a32fc1410cbe19fa8b9c4170d2a1fb43dd89cb220227922adc11103ff1d4c0a0867f06c207fc16c824f0e521aec2ad84d10cc11f9e26887e698831a7434f82be9827304c6204b1da2e62c728e2c5191265)) (q (ReplayFast.packedGroup 6 0x44045ba8c790c1e2e520b4c0150286059c0058b0d0d1e0d3414285c310f61a3c3f986cb0fd60ed430d8169129623a473684af125d186e3f986cb158a283c73684af155d0ed63f986cb14a6313473684af181d0a1634787eb050a0ed48258a84876b21ec4a0816915810d363f687bb02660b6c26b841722022e3200ac14302ce002c586868f0d1a0d341d18a87195200540878b97076a170c5c743b58fe61b2c1da842b0ed60504475893120de253a294c15d02be009c7c743b594aa31448378c10869b04cc26b8417172e0b6c0128b8e85b708f41a641439cfe059c1d783b5028508ce43d8529152d050e346800b161a1a3c0b3814308da0b6c1d187eb0f3a1fcc3df861b0cc203f4215891f0282138c28e850b0466450474c815b1b7919864008bc68c37002c586868f0fe61efc0b3814308da1a3416d87290fd621ec294c91b02d22f0a16dc7f30f7e1fb43dd8133046a0b6c26b834d082e4404330446d961a1a3c3f5879d0ea624747d88bc50dda2f6a0a1c167075e050c1dac5f90d1a0d7e8298506850b2adc8258c4482871a340058b0d0d1e1fb43dd87f30f7e1b2c0b381430f460e8c3a5835f050a186c666821b1086324c4aa428586be1a340058b0d0d1e1fb43dd87f30f7e1b2c0b381430f460e8c5868557053a1a3c3f5879d0ea61fcc3df8861085605042cb865f09c6092c1da872f0aae31e430986110c1e1fcc3c087ed0f96145429487a51e360a142ea846908da398a430c80119263152400c5570d1e1fcc36587bf0c02094c42185931ada086c11c8445214a30321afc00b02860d7c4a58fcf12990d7e400800b10f61a34586868f0fda1eec3f987bf0d96059c0a187a307460d7c5628861155d0d7e3f6874b0fd633341af8ebe90c32c3434787ed0f763e841d787f30d9612bc31f82f3171a217611c85fb0eb520060058143189a3f3c62747a3826608d416d84d7069a105c8808b8d0f4603f45c847a39892303430090e08287059c1d7800b161a1a3c3f6874b0d1a050c2fc831305b60e8c5438ccd04361d6e15f82c71cd647820a1c1670332002c586868f0fe61b2c3c087ed0e961a343ad83a3150e333475f810f008a2e5c5bc842b0ed605040a181191262253c37e84af0db218fc25484508ed71fac3ce87ed0e9613846ac8f851b7a063e0ae815f0212063a3adc7f30f02002c099823509ae0d3420b8b97004a3094623905518dd1ca65498a9701fa2a6a30dc8f701fa23d2243c7ed0e961fac6ac867c82d3328c1af8ca882cf002c0b48167090e2c3434787f30f7e462428c8aef15f62c0407e85c322fd121e0b3800b130a262c4c689810aae31e4307899082cf121c0b4816700162c34347861b0e522eac0058b0d0b861a3c3f987bf0a3226dc5db80fd17611ca63f986cb0a32170c394875b14823d8c5f7475b8a321fcc3df87290e5f2db407e8b628c37186c4ca4487a41e121c4e047298fee1d9c61784291495186e243800b161a186c4d989ad0aae1ca230dc16702d2121c0058b0d133e170c347861b0fe51bb6215865f09c6138432d8cfd0d4a2f8a243c00b161a1a3c3f5920f0f3a1d4c4da88d713ea276c215865f076e28020b4c68d0a0e05a44c18e7e87671de4581416982ce002c0b48e7f07661bb45da8b0d0d1e1fb43dd8fa1167d0ece73f83b319262e521d9cb0d0d1e1fb43fa86cd0fee1d9c37685190f961eec8668419121240d488583d90c9a0ed41d984871b3d1bb658686ed135226c44d989ad0aa61ca667e860f13711bb6586868f0fda1bb473f868f0fda1eec39488d31f42233a394c68f0fd61e743a987ed0f761ca43bc899c8e53155c29d89c90856050463c865f09c6183c30883b50a521e8c28d46ed8f7626fc4f68fa11399121e17c829f205e39ec24386ec8c37268c36587bf0c0203f4710896282d3002c586868f0fda1eec0b48b97171e2de401289e10fa905a64a489270c36250a0b3c1670b8605a456b897e82d31a340b390750e520e8c0058b0d0e5e1d6c0b4821b214e46dc541416982d20aa4825890c82d31a3c28c83130fea1b343f987bf150a155c3b58249050201c454888f322160d6c0b4476b8b2e10ac555475b92de412c4ce472f8d1e1fb43a587bb150e2004654872f207e186a394c1670d1a0b6e435850682cf1a3416d83a30ed608e40058b0d0d1e1fd436687eb0f3a1fcc3df872910ba464c2ab884315ea2ba453a898f16222404434842b19fa442c8c5811509ba18447b0861302ce34fc3ad911690bb1a3c3f6874b10ba2a244d190d72389217611c868f0fd61fcc3df884310f62a146518ca922660d7c46a48438aae355c30087d10506165417982bd04924782394cb0d0d1e1fcc3df8a870e522bcc4c68b2b166623fc587842b23162cd432e88288e5332a408787290e5e135c20b884310ba253c15489fc90bb1fcc3c0905517d9210e49882a9139d0b6e3b58239023e107c21084d505b5047e1d590f9023e04d426b480193de250c86b8a868ed71a3400585c88e5f27d408a89488ae7328c20b857310851ca64ed811512711c3e5938b23164a03f45854659a2023e845828659160119865e98bd701fa2f0232cc6010ed6094a30dc77912610dc633283708ba3037c77c4397874a0e5a1a6c34d1ead16b63568cbc8ab700bc600452d86de345a09dc0630275004e03280128a570194397445380c2) (ReplayFast.packedGroup 6 0x396a151cdd71a760a8c6f348439086211a2e6c5a70b99218e05d80cb03e5218634681450b91217e1d283270d0e0dec1e283270d0e431242ec5a7201a3a742e6484799aa33442228cd29087210c22584491bfd210e7008e028e1f00e401b80008bb7176c38748018896111c6e646c58d8a0fea3eac75507f51f468548081026a0d523d2c6030de51e8e4a98c5314d62cdc0a08d348cfb211c33e915719d91dae1cb85068e5f140439741cb83961432397c3970d5a0e641d2872f07f63a9c1b280ef06161d0e425850c8e5f0e5c1cc8431074a072c32f850c8e53199c2b385690e4f15641a7470f9172301a376c4ad18711b2630087268cfb45442228ce88cc3033c791465f83a6398406783d088631a0c19391c10d5a0e641d28431078a099486245918b22300a32cd02b2015186e5ff8c7d14ca41bc618461188424102307ccff0d21165e22780fd181515ce77f8b668a530a1420585108a37146c271c76908ad134e84484a7205911a666490a11a0509063388aac80170904005434d843629c2005d1a70016140c00584fd0ce611a434887eb1cea0d3426985151709134e60d8c371a9a3042234c34d08d209045e74469869a11a2258c08f01160b12221c5f9011e022c89082c2876b0e6c82d434d8016140c00584b1088645ec258834d028a0ed2221c4b1001604b426984431395134e33984b120fa43aa268c0dd00f112c600585031b2e12c4268834d0ce61a443f986cb09a6138428a8b871f9e2e2a270cb6516da28b47818e6c89a70ebc2fd868d1f0513462e184b0897b2d8c28a8b728963002c281800b21d619cc34887ed0e96341c2b98973024e110e3398d0c8483140c005411f8e86090408f844322c610847fd434d8016140c5a18515167d0a16889850c827b04f453440c79eae495c20f80c6828704c4090902a827f16f442e400b80160a1409f814309f22c6a09fc4d1050a261c00584f9050a0d347ab841705b61a543f687bb027d0d3626884b1069a0a1425e86950fee1d9c56c910b085234ca258c00b09f2170c258434d869a134627c800a869b002c6ce8285069a1a543f986cb0d1a0e8c25882390bf616f43ad82f3163a1f4431f8af1163212b458044b1850a2c5c34a87ed0f7639fc7d0914f15f90d362df868d0b861a543f687bb1b3a0d3410d90cd15a5121e3018e4110e635ec76f863888db0b3c8df43679402435c4a84285850a0d9c005436187fe0d82234c51517710d9e27c8b850a2a2daa142c28506ce002c27c84691f9e449a234cb871926145461d444f896a094a142c00b09f20d9c14285bd0ce62cfc28a8bd1116e35b45d643678b860a121a6c3a304950a1600584f9069a05141428367076b27ac6e58e5686cf0a1473887ed0f763d5c20b910106cd0ece25f84d6850b19cc005828509f22f2a142c68f0fda1eec0059101082e3d5c142434d869a19cc34787f70ece0ecc68d83d68767412c6498a8c869b2d14339868f0fda1eec88084170e96135c0878ebf14f10be625a8c16850b13e44d5424b862617e43ad42339cd60a0210fc5b71fc1081604d80d082cf3cd47ab41438a2a2c0a09fd101162d045e30090f708d218e2051ca8100e3145453e401591a21454467400b9cfe00540b3800b161a1a3c3f987bf00e2050c08b80a3027e2b8407e85c315d104fe0058167002a01c40a181170146170c00a8143022e002c586868f0fe61efc34686cb02ce01c41d180a3027e081407e8ad8840b286c7b185c3162104fe2ab8b0d0472170c4218b1118f2183c59c40a38d1a0e8c10f8a6f0146285c7a18ae48147155c586868f0fe61efc119842b0b2e01943c087ed0e9631e43088613040a0934396872b1dc21d64051885f11f6287c12584171f0a398c22780dd1e2606cc09f815f1b79092e63c842b0d1e1fac3ce87ed0e96356476584e1222e3d8417c86c884672c2c7a18a1a843f1a34586868f0fe61b2c3df87ed0f76087c0fd8506843f2c3432c870e822f050c00a816700162c3434787f30d961e045738b0f022e087c51082330b862cca119ce210c0e2cd210fc86502d2170c20b8b3320aa2c0a08bcb0d022e1a3a0a1c01500162c3434787ed0f76050c5958b0d0d1e1fcc36585c3165a2c048708603166105a62fd82390426135c6f68561026242ca0a1cb2b16463e84580407182ce002c586868f0fda1eec09982db09ae105c038811722022b4a08bc7ed0f760ecc59240719646440459540159cfe050c0b3800b161a1a3c3f5801508da01c41198b41022e170c2ab868f0fe61efc21585970496019467e861101fa1fac3ce87530f021ca448f8893147e19f40a0865f1946087c24384d309a2138c35f8417103e398c2588bba822f11b42ab8b0d19fa10ac34683a31532155c586868f0d1a412c24389191f0a05046de85290a0d01c634787ed0f7604cc16d84d7082e44045e98bc10aae33f43078bd8802b01c42e1801502d2155c0a1800b161a1a3c3f987bf022e03f463c860f174d045e586868f0fe61b2c5bd86011ada388452340718d1a0a141d1801502d2155c0a1800b161a1a3c3fb87670fe61efc3c087ed0e960d3421585970492045c5418ccd090e086c20b844f00e20a0417983d8822f1a3c82581170faa23ca1a6c7ed0e960d345678ab4869b412c53f4285802a05a42ab816700162c3434787ed0f7604cc16d84d7082e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb645887b2818f1ecc00680c7024b3e240928dce818f1ecc063876b88123d5a206c23d04cd031e06385050819178638380cf0a69103606388b7001a13ec20645d7817602f4318440d9ffe205428543d18226396c2f085d701820f42063c8d30f66031c00686b5192a45ec2e48f5719ae1a8c2fe86250c4e2fea1a7c56b0f5d031e00687b31b9e3e2406388d11172007c01780310f66003428381331eae0d3c3b5840d0f5a383c33284f7223e07340fc48d38c8a3ae2468c5bf117322e4467c7b311830b6c2e448bf9b8e3dc46e248b98ace003435a88b70bfe1ecc3408507098e0b6c0998f5714d2136483a84171f8a1a8c27b85fd0a3a172c10d858b079209e413288b907121cbc7f78e4a9173346c69790a5098a195c7c6867323a22c2245bc7b301223e24458c40b1ead224692282be84673e8c11947b38f66140c44848a180161c7c63f8bdd17fa2cba3e8ce650fa1225613385f30eba3c1a448c7b3112214144e94893895a493422e872291231ecc09691db047a086c27e87171e5920be417815c911f17d43ea4889966e05046294869a26a38aa3b5c1c30ed51ed6089800b1a5e1c7c71647b38f660d541a784d7045a08ec19587b48f671ecc0918861a37241c242fc4ad1d9921760be867c903b171c4e947d58016274a3dac75d24991a063408fb48f6700340fa47af8be231ec2f347ad8eba31ec13544ad805e12b2394c5b50ab11b3e2e385068cc3131c33e45b588c612fa29fcc3d0a32281229ac293000912b6231924c8827099486943d18ad6211c74e8630874b15ac2f743979c1214321cac669082612fa1a3c4610a6909ce38688b12029096e4f289e713a639044f5400d872a0032050c2bd058e17d4860400d872e00341d2825a801b02841c2800c814309cc050413d8122022c6a18894814302840068395018f08d453440a1801a0e5406383d10b8e0e941ca800d068e0f4435883fb0762028483a85b5074a0d3c3328355043607840eb876b21961ac47ab8fc90faa16fc27b851d027a25dc3ff8b92827b04f43dc87c10f5a39d43da87f30d9e14fc2568c810cc230f42a98e051cf91b3e6408f4d18d919866408c368b6b04cc00643d1801a0e941ca8ea1001a07843328347219600341ca80a1074a04cc7ab87d51c5e44c427b851d074a0e54865800d1eae1f5405084fb20ea0ca41e88a690cce199478785c90b6a189c33045b5801a028427d83951eae105c43085b50d9e1ebc3d987bb0d9604f46398c2918ee061463846cf8a2a14fc7328c388b6b2c7c6348c6518da16d462d4347a1960d1a1c4cc8d1b710d1e006839501420e947ab91f10846102c185831720290036006827389f20282006c0a109f609cc1d28ffd071217248e0800d01422bb404884be84e709cc27d80a084e70d1c13987290d9e41844344729a1960e5405083a50d9e10e439489e906560ca48f346cf868e09cc1d283950712131c40e8354868f0e540508347074a0d5411683a5069e0cac333866506aa135c8198536868f0e5c1c483950d9e0ca41a3828110ba218c12f485d87121b3c1ca813521963fec05084c70872207683a84d50cf91b3e0918135219602843678f190b910e2618c838890171a1425385b88fab47c40374389872e0e94358839507f6071405081f3016a1f540068389064e440c80b81231cb6474a3ecc4491b791f561d286b1072a1f523b5ceeb231e0562382c4e50fb10e66645861d07321c3c40e81651aba35ca2cec59d2091197e32f8705088e112c723465f9c8a33cc2248e4287330e640b280011afa0a846ba43999a7236c41508db6871715944f440a18ed61404050876b0d5a0e641d2838b1eae29a40638f0507a2142c139865f07f51dae05081e90ed51f466028bf109662fe2050c39501411c9e494892309662492382ccf5088a33da050c397074a028412dc0e90fa102861d280a12352096a330d0af0bda3cbc1f043d1a3e20244205872684b7028412d83d10cc116962d282808cc30b841cb83a50a0e1354359870503de0d54006905d1016335c902822d04e640cc1fd866111110f4612d83a507a213541aa472f912624fc257892c84b7028444882e10e5e099c2e483a51d5a0ca41aa81352382432c3938665072e141c38285f504b60a0489d888f082a17642dc425b83de09a40ee825a8e5f22441cb823d0e5e17241d2822d0476432c393802f072e141c2a584d7068e217442f489181420e942e083d123823ab41aa90cb0cce0ca409a87271122163c89d85db10d7118c20a45db9d3221aa1e8c3a50d5a0e5c13983d107f614043aa44319d3242c43d843d1872e10c2050c5db0142432c1d28355026a3ab4194872703de0f44140830b11420774458c45d01a122860508869a4a249321e8c5db01420e948e086b304d20fec0ee82ed85da0f42400c869199d16c60b28dbc839732cc40085b08143176c05083a5211615140e540a18bb6028411e83a50d6609cc1fd85fd07d5217e33e90748e5f1724132885e8b6316c465a40a1872e02822edc3970e5e141a2c8c5db0b211c9e7fd8726912712b425a893291133ad403685ee88bf17d4444425b84b6117c068866107c1224635685c10d89223e74c85a30bdd222e133875d1fb5117e828825b203e117c068486ba16217ba434cdf3089237da002c0050bd1219674c85a30f61211e2f485eb0122) (ReplayFast.packedGroup 6 0x43e40998f5724ae02dc332866706c6078c35a86a30bfa172c7e28e2f0332162c199870d03ee47fc368803500ae142c2ee81f901a608a412580f702361bec37e86e30db245546488041198d092e6d3861d0f8a36ba114cd61194200046bc82291ad107de2e584d91f8a162c2dc87290bfe176474088bf034207dc4a988ef1c9e24820fbc39902ca0f8c67b41e38d2a1fdc3b387f30f02105c89387ff1cf21094226853d170e28c42148b4281ff1ad4351813320ea141c7e28f57082e34bc0108d1b0d2a1fb43dd857b0aea195c0998d9f0bfa172c05b86670cca3d5c20b925703c632742c684250da2015c07f850b0bba18740b280010e660a9463041e38bfe03cc27b851d002e449a076c6330ca9031e0f180ed0b86031c27e83ad001a092c8fd850303ee2054184424b825a135a076c0ed03c6031c1d685c323f62184125434586e60d42184d1b90a19092e063800d075a07d2076c4d709aa192444a80c70a02003435083ad03c641d409a83c90d3e0c240058d2f01da13e4125862c8613225432484f9018e140409a8123068a1a2c8658f9c81db03b413e83090101192600680c703c6171c3da80c703c6171c006834b075a04d4091834507920eac3248d2f0e4a3c54076827d010202d405c8e5b0582141c824866909ce21a2392c00d03c6171c06386491a5e0d2c83a813502460d1444a83c907561a848658e5b0e49192600681e3018e0eb434f86a10c9203b413e86550bfe1eb41e589ea8c93003406381e30b8e0d2c83a813502460d1444a83c907561a848658e5b0c921c9645b88470bce1c9483082810ca6197a45bc6470cbe41248584649826a048c00680c72196396c44a81e30b8e0d2c2e190751e9a1fcc3df8e0507561a848ac8d1b0aa2192442385e70e4a418414086530cf919262ff86492482165244ac5bf03c50f462b683d08f6b0eb43ea43b3a27a0c72125cdad0881078e1d9823d0496078c28085c88767078c280824b001a0f241d988950f6922c62108b20912b092c0f182e10b9240c4210841f1ff61bfe33484f90d150ece125800d018e1a8426b813502460ecc37f85c9205616221d9c24b081a1722125c5c120ea031c1d6824b07660d2c3d9c23d0f471e8c69484d68f471dac26b46ff801622121d9c0c704960eb41d986ff075a13541a8832b24991bfe2de8f928767031c1d683b303c613e4063800d0b82092c0058d2f07560f241d68e990a0618b426b84f923da3c540058d2f079204d40768081210a1bfc0758d950f4518b62a5865e8b4b44c4316850c856348348329216849716f406386a10756092c26b82b1045a16948fd90328b4b15946e490af0bd90ac6063824b0d42135c0f184f9001a15941d583510cca0ca41958f070eba3a640288fc10b4a189c746424b818e1a841d581e3068a0d2c0068503026a0ac41e4824b0f663c1471247b3818e00341d682579d7a14643d8424b83c6031c3508503069604d41d583450562095c2b28219001a17041259075075a15cc8ee841b0f620f2486385a70f663cf42228895149a2ef473b8c38912b427459f47b3960e442c56f47b196e20d0e56683b7167d0ac62b2859b0bd21c94149913b01763e2a0f1c0c703c608f4158834b04760d0c3d884d708463dac34b85c88f63003400583ad0b82274a158c0c70756078c11e823b045a0d2c35082b109ae178621191fb0eba15ac2f042b1847a08ec116834b0d42159426b91fb0eba17b46e482b08e5336246c584491941092e1a2838b0495078e06383ad03c6171439487b106a20cac3d9482fa03a480c2848fc68f67135c3b5924c8f63031c1d687292306031c1d6834503c6170439485c50d2e19a465b84be8e53031c1d581e30b820eb435087b10e520d443338329065614d40658197072d1ca6063800d0d420eb40f185c50b821ec43d683c9137604d409684c70e5200c4782843f0cbe020405c8e5120ca1432394c123026a0f44818872887a3396c1e8808f108d1ec627d81e3801a031c1d681e30fa91dae6f28f4b0e45078e0f1835106560ca43338665018e0eac3508f070ed61ec42e48e990d423f0431384d70eba014474785a48f6316f41338d23112a14d4028913d050113862708b3e8f5b3af44d589eb0a2e497a3b5c0c7001a0eb41aac4fd03e9078e00680c7075a078c3ea424b80160d144f481350246221425341e39eca031c1a2838b0b92135413340c7818e1ecc1aa84f30ed608f411a81e3049620bc00685010792002c69781331eae3eac1c4891486ab031c2808355119d1dae53487b2874b44ec14043558f663a843d9835524ae3e221aac7b30ed617042de86670cca031c3d983a5183a0d5478787ad0f5f17f47d747ad80561896312862703b10e9609987b2849713e40634125819e3262063c7b3001a04943d983a50496003406387af00161eb42e390750b7e0f247ab840914d23f3413c87b11027428c5d447b19c9239342248cfa8f5f00c4231834e849716fc11a8c9504951eb600685c71a5e002c2f8856b1162179a2c9c5510b2641ac2bb45679ffe20521d2c7b30ed60e9406387b30ace23042e281330d32307472a45678b82159c3d7826514d10e9600f802f005600c4063856b0f5a179c1d285f50526032c0678fa70a7213ec063856b0f5a179c2fa83a50e4a1ecc3d885c90f5f007c017802b0b72202c33288130a0d)) (q (ReplayFast.packedGroup 6 0x1eca116c327209a08b411e82da868b095412c8534847708d4063843304e23b2482686a1045a08ec26b83450bc10dce3508d310b12023481543639cd60e921afc86b00650d3e2b5915286970e5486e433f9e0a3dac2b74145828a10cc020432b8e5e1c9a0a2c145047a01041c3832b1ffa1a8419f8589209a0c9c804856121b90cfe0a2823d00820e1c26a904c865705140208271847a0e1c826812d047a0e1c9238218807700ec138424b9aba356a0a2c1450b7e0cfc0208235049613e434491d7064e27ac4e589e50cda429c10d904d024620bc8e9866884970cfc020823523ae092c11d834b08aa12fc195424b846a010419f91d7209a0d2c22a824a869718ac34787ed0f961eec2b9834b0aa6173c1a78cc916b23e847bb434fa0d23e845b8434b97da2dac28c877913e90cfe19f822d0476010411a836306e60d3c0a285f10d1a0d1426b834b06bd0dce193800d0d12440c1bf837b0ad6055486d8ecc86c7099419f434f867e08ec1168145025a135c1a2c42323f61d741a7433f808208d48268327067e04d409191032196396a19fc345008208d4826800d02460cfc10cd04d024604d472d832720120034256855904aa086414881d19f723c341bc81d11a390d4e34f82690ca90d4612c8fb8868b08d41a280408693211c0478e5b20ee00ca1a2c12d209901fe03f80d0867f02fc86d903102b60df20a2c041064e0ca434381450aca19a2195c4d7084647ec44943298d1a172216dc4d70cd23adc1a2426d89421c1a12bc6071c41092e09984be846b0e1c0204167a386236208fc8e50a2e232a020c0410b86003411a8041023e031c1ce8d2f001617c468d85bf02ce456211ac24b018e0e745d480c7073a092c56d8041018e047c12b824b075a13cc11a839d1e4e16fc4094257818e092c1ce81f68497010411a85bf04964274598903b1da5092e3f28235801a031c1ce8b4d001a031c020811f001617c42df8b45168e059e012841720a60d2426b411f801a047c0b38b8b24be2d0a0b3d1270a2a0d0a08fc0c7073a047c7038b88823f031c1ce800d046a381408f90750496442c34987ed0f7600340b385150ef22f320b3c00d02ce2eda125cad312ee324c5e542358b7e010208fc0c7073a003402085bf13a61eb47029075023e1a443f687bb1cae1de4114d10b167d047e68d8ad3213a42e207fd0610a16446c27890788083031c1ce800d01fe002c5d2804105b60034063839d01fe002c29f8041001a031c1ce80ff001634bc12b871f045217ec11a811f10aa200c3e5827b24860a0c6f08ba0846b002c5758baf0cf20caa114c00b1a5e08a411a824b10aa20243b383d505f60ca212bc5bd0081092e0058b2f1142298c1db8c62823f002c450882d21ea2cba07fc0c7073a03fc08f8ba483ff157c10c888a823f03fc5d3800d01fe2d2c12587e481ff031c1ce825717520034063839d04ae34bc1e480410b7a10342af85f301fe09fc136827b067e135408f832905f639dc1ea8deb19be386c3b280dd08921b2c0ff8e208653298c3038328867f34bc5d78bdd0c0e215440386cb21c22ef212bc33f001a01042de8e050d221fdc3b3840d09aa047c12b434185f6388479b860715a90cfe00680c7073a01042de840d05b6491c2af88b10dfe26aa195c6f3095e2ef2194c3291c9e2892194c3b7194d095e1eb84291b3d092e1db8ad8846b002c5a6422980162ea20fbc9a502bb14645b74041818e0e7402085c881ff41847d985e680df13d42ed4041818e09fc0fb80ff02ba08d41d6824b06a6199412b80c7008213e4006839d001634bc333907521aa09ec1368329013a01bc2dc85ff045231dc6428c83187a154c8e843298142151406782b18e46142a12bc04102ba03fc11a83ad04960d4c2fa919106560ca406390d504f60b1c04e85431f4d092e099815c81ff07dc020815d075a031c13b826d02660d4c27c87af075a199486a862501fd08a65898341174907de7ab815c839718740b28c8a82bb072c3d1800d018e09dc0e5839d03ee010427c907504da09ec2c5839b0b96135c8fd8f0502ba095c2ff859b0b42189c19f82b11a5e0f2405392190496078c1148b1306831bcc2578b6e84af159427c80ff0cca0d4c35083ab068103fe2b280ff0b7107de00682570396135c063800d0016159402084f907363c140fb86a1067e0eac2cd83418bd216dc14941f7818e0e6c8fd815d001a002c2b2827704da09ec2c583530cca03fc2dc8e790c4e07dc158c5f5058e0fa492641f78d2a2d3c3fb87670016172c1e480a724320f541258a5905f646f207fc5650b463a648138fd30bde033c07f41cb818e09b413b8041001a0e741cd8341069213e426a91dd079241d40e5800b1a5e3a7c32f84a503ee078c1148b130f4a27fc28c8c34839715942cd86690b4e15946bf9075079213e48ee84d505623af42da84bf0ab208642ee817d1086072c1ad9147066714641a142b189aa0ac432f42299112254a0fbcdc31962111c6e241e398ae255c0a08b3a81ff17d490c4041818e0e742e480c704fe031c1cd839d001a010419f83ad0a0e0e2c3ea40b78ed634a2020c0c704da09dc1ce800d0d6a0e6c02080ff016e199433385071d0a17d438285b9023742148c281f881ff0104063839d001a1ad444786a28083031c13b84c704da09ec006839d0736365c283907501fe) (ReplayFast.packedGroup 6 0x9ca1d2c4fd024e458c1da4395827e0e9405382f30d1a096c1b9c0a7000a13e41b983e7072a0eb40b684d6872b029c1f8839487ab07740cb43b58a723b0a1d6c26906f10e9618c80a6870f279c4f2887313d50d8e0ca84d6814f16f4053868d000a07a41b1869d21960e1c2c4856109ae344409881210cb10e1e0f08386873b09546e043878842107c7f9857d2206141a1b1c373027e029c346800503d20ea41fd81e507860fac86585830ab61844688827384e61962053c13f000a029c2fd83a7058e3e8c15f820f06c5029e6cb80a70a8a142a053c041000a0e1c1b9813f032a135c1ca9163050a40740538357241611940ee8757019e11e40cb83df1f560a5c07a823b0c3a44d469e8d5d03963bc21cac6b322b50e1e09f85c30a0613f4315868f0fe61fac3df86cb1cea279c4f289bb13d649243018597181e338460c40ed90c63a9c79480ec86e70e340024363871a0a0209fc68d000a17cc92382670abe04fc210841f1fe615742e18363220607842834363871a440c1b9830f04d20d8c0a8850686e70dcc521845e86e70e341a2828106c602e40ed80c886c70e5c80e819706f200b41e1853486832dfc5b08b9d16e239a45c5422d93f6280c4e389df13aa12bc215911c827f00141c685f30b7a170c13386b30d463aa42af8345045901ae1d7830f03c204fa002c06b234e0e5403591a70be600141a0854d1d090d0603585c3000a17cc8888ad90b7a1a543fb87670fe61b2c50a8add06822b220c6c5c30bf61ad4742406b800a01ac1c3800b0bee0e740c6851516d6449c6b18efa831b19cc34887f30d960e745c58efb031a2e121aec7f30d961e0427083730a2a28c48378b5480d70e1c03585c30b7a0d741b1406b800a01ac1c385bd073a0d763398691224e1fcc3658efb06ba14547818d6516d10d765b2835d17050e768bb8b86870f0e1c002839b875e15348a54387870e0e521ccc5bd158d0e5600281e900150e1e2f980052222170c27c836304ce105c339868f0fe61e042de8373070e2e745b88b7f20aa2d821c3c7f70ece1fac73a87f30d9645941a08a3486e72cfc59e8b4120aa2d1a1b1cb4b19262e9a109c2130287050c26b406b8be601aa1a5c0eb058d0d1e0f7848a853f17ec1634241955212bc5594195885e4372002c195000a44346cb40058b8609044f38241000a0104924829f1d8a349c347429f8fe61b2c14f89cf1336275444e860323450a7e3f58e750fda1f2c3a5868d12e627ac4c3825b13ca145c66685d3053e2922120c04104820d1c5588b0513a20aa42818932868f3e44120c5bd04810cce54389cf1606435c49842418082001427c8f4d0fe61b2c1208333082e135c08783470b2211c431c43479c0a01046b683470a321b221a3ca8719523d02120c4f91e9a1fac73a87f30d961fb43e5874b068e09042c88aef153e18ec666906912be0a7c2e94347868e273a120cf4d0fd639d43f986cb0fda1f2c3a5824118622c045258aaf1c8234dc2e942418c023784120863b1556291c57d829f19450d1e5438b0321ae140c49843339e9a1fcc36587810fda1f2c70282e58a320b945f68117137d0b966b684af0d9211344fa842b13b500166cb84f90b8616f4172868d0d1617cc2af8669061a032c90c8004861b406c1cb42e58d1a065413385bd0d1617cc35986a305ca46c486392190a0602ec06483ef06c50b962de868d032a099c2e1868b0be6157c78384610d661a8c2eb86311d160bbc0f680c907de0a02116c3f11f560a020cac22d061a367434680410016099c2f9855f248e219c20f8891068e0a3c27e803307460654172430d8016099c2af822d0d1a01042e185bd0d1619a4186810b0a1a0ccc0e38396866714342878814861b0cc4926828f1dca11842eb8e8b1a490be67138e290892339a172c311027d08b62de85c3045a0b6e4d1851916d908b611d86950fee1d9c3f986cb045a0d0416d9068845b22041168a77168d0b6e1a08e6d095e2dc2138ca1112d2288c86b88ec84932db45c38b7b173239a45ae412f851e04ba11ecb3f145a3de4710423b945a08d628c895c845b0ccc75e4219837a0fd2094cf6b0251073e3388e7282bb00a4015856e828b418489185ea826b15947e941299d36403a02ac0551c1d031e28b851512c1010609484fb018e04a4342800d00820e1c193825d06f6051486d80c7064e0e1c12e8ce302aa04d478c4145818e04a40208387028a41344428aec8253031c006823502ba0104193868704ba0dec86d8129064e338c343837b039e074689b839682bb140c02080c70d0e0c9c11a825d06f6338c0e785bd20be3dfc69540ff80ae2efa063c23501fe3b04063412d816a0202091c4af05f103fe11a80c701fe1a0c19381230696031c3418327209a09941bf8669203a474a091c2350476031c865812d095a048c766821881ff03fc11a80c70d120c9c86584fd02ba048c138834a82bb08d4063823b045903fe07f8235018e0c9c096823b076a1e8a07fc00d046a031c193814501fe0b6c09181350a0e057413284d503a202ec065808120ca14342a0867d1389057625f8235024604d413880c7064e0d2c335823d08aa0514006830d049214fc0ae89f905ca27fa186c1d10b9202ec040830c84e3432c063885f043108f609a8123046a031c11e82711ffa437420f837285b708d4063904d0476))) (q (q (ReplayFast.packedGroup 6 0x1acc2fc90cf062a0e9c66081ef23360f147f8912b0916130c20340c78a0604f42b980c704e2073c0a7829d1faa09c427c8e7f0e2e1a443f6874b03fe451c75f810f09ae105c683836683ff1a440ff87f50d9a1fac73a87f30d961fb43e5874b00820f4c1999035090e193441241ff8d221fac3ce87530fe61b2c3f687bb0a32061487f8d6d092a26344ed865b0cba19fc0a082a8829f3d0c27c871703fe1a443f687eb0f761d2c3ce8381029e39fa1c0c8e11432435c4b0414f8a3243fc6b688cb12b6258c32d865d0282053c154c6a509bd07fe513896b055223c20e7c0c704e201041e981cf053a3f545438833109a1a3c6838e7f0fe61fac20d86cb1cea21442438ab2839f031c138804109f2096c0be8e7f14fa20cc34887ed0f7614640ff8d6d21fe23344b6865b0cba053c0a081ce84e301041388fd5070e3e3434787ed0f761d2c1ca9101070224cc58290d713a10e564a789fd21ae2cca1c3c04112f509c67c6897b208a1d2c35b82708703106c73f43718102032486140c78a5e16fc06343538d420d4a173c4fd05cd095e2f9825686d70484320436380823eda185c2dd10ad004e022801285cf141488c428ba1be3e9a12bc0cf1dd107ae1328d2c83b71eec1c040c785ce07ac09e80c703b6272c702868f0fda1eec1b1828a83b717fc00b83cb0a3a0ec48ef81db04ad031e173813d13960b9c4f582e71c0a010418580c685cf140c702868f0fda1d2c0f585ff008204f4346837105ce005c28e836a86e3381434787ed0f7601041b8838187021adc145438195662b1c3bc8aa886e73c14198437183d617fc00b851d0d1a0dae27c850d0a161a2c883866902160f521b1ce050d1e1fb40208362851729941458a4486c71adc4b940c78d1e031c3f6899b11ca28347b38a1c83d707ac6cb428b8ef2293a0f5c50303d60a2c0e98e3e86bb010405b428b8516010482185f1027a02da145c13d05150c2e6a7897285cf251c4f98ac321ae2ca20f5c1eb038e08f60e0850c83d704f417381eb04790b9e6cb8041051613cc05b428b86321ac435086550a82095e286910921a109262a58654847b0c64358839f03da0f8432a90b7099232b428540b7832a02dc1b14213875246a451b4207a1b2457a0ffc6b70a3225f20e7c6a5039d05f64ac85191415058692a9114827b16f4002412f8cfa04f208bd0cb2059029e2d4837081271d7428540058126081c053868d0b861ad47a88041022e081c09780930d1a001405385070ab6170c865861120561a543f58e750fe61b2c3f687cb0e96440c139831f09ae043c19c8abd152a2a341738256825f1a3405382070126170c35a8f512196024c1038117000a049c8b1855b0c220a140198ff303220e9406782970739045e002868d040e170c04980a7045a18ac34882670d6a3d4420b835d0d221fcc3c082488127029c2e18005025e081c28181170bf60ebc0ff821309f218ac34887eb1cea1fb43e587911f0a108420f8ff3082e044c2ad914b093e00cc12a8dc105060a2c823830b04f60b1c049809b01a205f42a184a308aa08f40b085d31aae2e720b0cb6b02c22d6a11ec62b0d221fb43e58ba7173e33245cc41ff8052022c5df4117825e170c05384f90c561a443f58e750fe61b2c3f687cb03fe08f41738ba3022e0dca173c2e708d206145ac42e796922d6c8378a3683ff18ac34887eb1cea1fb43e58ba7173e11a45cc412f84ce491c1038421083e07fc7a8812f0066150c8a041ff840e157c2e18267000a17cc1a29247083e10847f98503014e079c06483b3050219a4172836b03b207fc09090b483ff491c019829103fd0b9629884610a15096e555851912e908b69238267071e09ca103c207014e0e542e186950fe61b2c3df822d04b626ec4f389e50b2e395a12dc68d0d2a1fac73a87f30d9613644dd89e7135627944f5825b070e395c2278f591186181417f83bb1146227a116c207072a170c34a87f30d9626ec4f589e7030a2792103c5c30d2a1fcc3df839509f208b41038c3b186e305461880fd17e5081e116800509f218ac05383950b861a543f687cb0fd639d43f986cb0f7e0d5c1038b6921f64752103cbb9114e30b46088bed186635942158a771186181c3f084b9095620a4173881f040e0e02116c4f90c560e542e186950fda1f2c3f986cb05ca354c28c822d13f6472c50142e589f218ac1ca85c30d2a1fb43e587f30d961efc3c08519076a0b942388e130c72180c4fa43b593fa26f44ee8cef13ed0e561da839513d50eb661d8c0718fa39a46354395876a00142af924704ce107c2108ff3220618ac2e186910fd639d420b89e7072a0eb45f28be70a3e2faa1d6c55f22061a443f58e75072a0eb45b2851f16d10e5634887f30f02145428c83e3072a41544f143b5800a157c9238267083e10847f991030c56170c20b83b5045a14645b843b5800a157c9238267083e10847f991030c56170c20b80410a060ed482743e38a3226521dac3b50d221fcc3df83e316da2da4215882914fa265c484865d23150f8e1da86910fe61e041f18519133d0f8e82a8f90876b2dec5a983ad96c60e5625785191c26276212bca0b1562095c55743738c362f7a186c4d7202e0e5a185c20f1a320a6c0168f0c84e7108420f8658827f0c3433440a78d1a0e541b980a7027e001418b830b0ab6078428386112196) (ReplayFast.packedGroup 6 0xe340ee807d0d0e097403b87bc80fb03f40f4807d0b9209241ae40fd8a0e01f6280838d0d0609c42e385c10d5a0d5c09f83b107860f1418a82d703323a0c0f280d106e20d1c089912b07e20dfc1978395061e0a0410d8237057636ac186845d012614741d6807d21da16446a58cf11c16386401b882a80fb171c2e0812300fa03f462e41238b8e170403e812301fa118462c43ad971e2e5c5cf8f1d17450e562e385fc868f0e342fa843307ce0a0218ac13f071a1a0c13885c70d5a0db4132826905ae0e541a39167057a0c5404e8e5c872b43ac1c685c107290b5e34185c1027e0f141f783c50d060f8a09fc13f071a0b5c1b2850a827f0e3409f839d06f104fe1c682d70d0609c42e083ad196e04fa1d6c5c70b820e3413483e10b5a0eb2278d0471e8a0b0a130c261058513861d383e709bf463465f422d89fa17ec11c906304b209543af8239045a0a6a25ecdab0579101e344840689732fdc2158c5881fb048c28a8c2717d2308c07e8c248247312c6248bf5188a048c3c744ad91c6237a255c2790b11125683c91e90a1507de2e281f6890f04dc7bf802d07c911e62f9911087cb0d141f2853488c319dc68191c919dd116e34485f30abe08b41c78f0708c644120a1c57d02850d461ce837d06a2467a227c24723b23422219c6832159085e23082168313145c0c444298aa6180c8e8423d800235741528d6e827f08f409f440d885e2972124c5f10632077435981ef09160922203c32f23010fd60ab81c720b10fc67ba8eb702b50fbe6c9839687c704fc1cb9065032e006c1a742d78d5a075c1d482d7068108f61b2823c84b7096c28543ad873a0eb41bc43b3865a0eca1eac1311c46135a1d6c37d06890d068088dfc80fb1ab427d85c70b8215c40eb8e830ab60e5c2fe830f0b5a0ec4895830d202e068420b82bd1a1601f404987b90f82147473a878306823a9425e439589f61a0c138858f0ae20eb411a81d720f214e4250835f019e0e5421143ad8b8e1ab427d86830262135c0f283a9082e388c028805d226e075c1ea825904d203441fd83b106da118428586690a3a153c2ba87b90f8239d43c183ad06821aac461867716ed0eb66098ea507590f567b4828087730cb412a8e9b218e3a221dacd8f18d10e7689b9295072d0d7e26b81310242396c1af4101865e04041ce40fd889e1eac07e412b8fa231a43768c04823b04740958d011b563fcc75743b384563aba1d2cd9118d90e7612e8ce2872b0a4c76a438780b2091a1c0c32d0b310dee3368bc886cf0a3c11a434d811e022c1614347a256083c1bd43338bea3f94828813485e3033c178843b0b710c5e1e180d0862b06a40f542a9811e3842138c02d065a095482f426d857e083c14042638802146a12dc26d0bcd08ee7a48c8880e301040384235a2820a2a114c3a907f23dca109c6b10fad073e4118f808153037c06d8cec80e301c45b8851504522e2c038c3d3046a0a741098071015208ec28a8b6b046a17d4038868d1d8a1fb43f986cb0476084c28a874b0ae239fc0e784b50c7217fc5668b69203e492c75f821b021e117c1f484d680e301c411d421384262db428a823b84522d941098229046a2e1c11d8b851d8a1fcc36587ed0f221eec33683d3018e06642fa8e7f083643fc25790e1214a153c84f85ff0c1a3b743e485e684773b143f986cb0fda1f2c33691cc81533b143f58e750fe61b2c3f687cb0cda390485390350b66087424380a91e0108d6114823500e23d0c28a8a2c846b2a047a18a30842714bc1148213157e3d0c51e4213818e08a473f8ec50fda1eec0518d4f04263e84516422983d2031a0edc55118f1031e2b88041018d05ae0ee8346818f04ec063816b152229cc6498ab282d725cc0638a730ce601a410d90a51cfa105c2a98a8700d23f5468584d70a0605aa0cac4d700b205ae7e18136829f3c148ec40c78a32031c09dc34d00d1031e4be806904363b143f687bb0af6106c538897080d301a4063407584ba15ba034c0411b2e053c5b8814f00d206545b540698a0601a40a78997167e076c76287f70ece1fd436687f30d961fb43dd866d14fa29c443789090446087408a87e51d9e0ee432e80750aea2db475984f916c62d440b5845b0832112c09d860b0c7101d64378ec50fea1b343f687bb09e636745b18b510b7e05ac22d841900ea2da409d861518f1076e11d8d4f14f9053e020814f0a32269c6cb89a1032b098c2818194829f08a428c85150bea053c4d3899b1d8a1fcc3658235004a267c343825d09f216fc4ca813503b6268a11ac41b132908a60ff8f43046907fe28c896e83b717fc870414f83b62dc4034814e83b714644d3851900d2076c649899283b714644bf41cf9d8a1fcc36587bf0aa200946b284451051053e1a1822880d3365c2818068818f04f42b94069829e073c06391c104ba1a1c09e84f9029e0e343468068839f04f4194417d8c0e31e2034d0cb016e12b42b282e5087601a42dc8281062e077482840698d0e432c05b84ad15c60b84816806900a2135a0a7c503027a15cc0be80c7238213e42df814f0c56073c0ed9044839f353c11d417d818e47041c6831909f2053c2df80a5039e3b143f687bb02fa096c4bc802519f2105c26b842f087e07fc54f842b1a8a0a9470a41ff8a321de44b841cf957619c434785bf03b61fb20a7c319071a)) (q (ReplayFast.packedGroup 6 0x34ec0748ccf006e020c14880d309d204fc6d240e181d2038c69d80e51be6333c07080f11bee11f414880d3050e3222165c4d919490a1e01b86d50dba1b843cd80970a2e12ea070c0e3199e34ec14880f301c2038c69d80f11bee11ac6fa84731be214246e88de5016a02f405d80e51be63f9c6f4847d00ce205427384e90cd236942ef81b5104237ea072c0e1017a13942e6907881c302f407080d71be6039474f844081cb13ac3fd40d7817202ec05e80f11bee37e47f08d3b01d2333c01b80ef1bd20a441438df5059612cc06b8dfb05a244e46fb84731be237a414e82a50542375c6f3805d01c90b2e1438df5017202ec05e80f11bee3f8469d808301d2333c03080ef1bd211fc14882cb053a0a941508dd71bce178c81b8dfb0b960b4431b84050ff2148c7df8798859702e405d80bd1fc234ec0748ccf04770a4411d87c6850f03c46fb80ef1bd202e405d80bd1fc234ec0748ccf08fe100c2358287162a138c36f428781e237dc235829101760a7415282a11bae379c81b85cb08b203cc3c540e19bf203846f980e31a7603a407582d31be903ae0748ccf006e03ac0788df708fe0a4441880d781de37a40748ccf0106019c0788df708fe0a4406980bd017202d4239830b220e37c46f3840b059611942e580d70e6e3c6c7a986d71e9e445c39d803b037236940b1805d1ba2041c18a40d785420b2c0338287210607f46eb903301e6035c0dc81bd1ba2041c6d2430b88e63b6c2058df0858b13546f840eb9bf60fbc041806701e237dc23f829101a602e416885d10f2e1e543c986d70dc21e1c0398ed701d200ec0de8def1ba2333c1698da5006e1cec6fa8107068a058c23981591be20ddc74d903281cb161c162403b999e00ec6eb40e19bf20c2c0708df5081e03ac69d80e506cd03ae6fc830b01c237d420783c5199e03ac1b3cde905a20b2c1b38dfa878b03c46fb847f07de0a441e3879701e71b5c64440e181e237dc23f83c50f2e1b5c1f7829105a2038469d8c8907c503860708ccf1bf603c46fb80f3016237c21e2c29101e237dc06984bb08d6119c69d8df101ca37a416883c48617018c18543c7852203c46fb80d30982174431a8dfb0b46175a031c0f11bee37e423f829101a602f404183c71b4a018c0de87870dea1e4c3d484bb08e637c429384d9204d0f1e0788df71bf211fc14880d3017a02ec05a80e92502333c6f4803700f620c436e84730f3637c42e883c581e637ea169cccf006e03c46fb847f246a0a461e280f1017a0b4c2d180e905210b4e1e280bd078e0f946f88e87204e162c2ce84ed1b4a0b4c1f7c0ef1bd10b4e169830b81c634ea169c0f11bee37ec31b82d11bf206f4031848101a6020c88b830b0f4237bc30b85cb05d20b4c6f343e581e237dc22583e381d2333a1e3c0f11bee0f1405e86d109ca37c421d844b003e3a4c66743c581e203a440043ad9ba20e062848df886cf3b6c6f34345812e066485d431789aa359a148cccf1bee20042258e871be1096e1c683a903ca0c5c1fd424b8c06468c6bd423d8bea0ebc1638fad013a0d9a086cdad0b6e212c7cc810c845b3fcc784421780e63ea20a9c69d075e026c91b4151917a2aa20a6c1cb047a092a08ec01d243901fe020924700fe0474002407f80fe0e34116411d80fe3aec42280570766491c8c3814d065e00bc03f8ebb108a015c923811d118e043203fc3ad0be6157c923838d0b8616f41a2815302a208bc1969175052201fc2f9832d22ea157c148825b042d01fe37c807e84b720dc12d415382a60e342e185bd0be6157c1f2814d0159054e2f9855f071a170c0a983810b7a14d21d6c041248e0014923845a873b0104281839d09f200121cec50300820064013802b03d2491c09b915284670b742468f610d4a1862035c5bd0ebe2114187823900d608ca190c321076e397a1cac35f19450df611c813c86bf086c09e435d8d0e0d4612e8134825b006409642438d223b143378bfe8463090c1188032868f1c3c03c43338cc6199c8bc837c862b056c8058158859b0b348be40ff80ba03fa186c80f09ad0b5e038800a858b0824020824684af3f6c12b90ae81af035c39842bb88f6119c3f842598e021dc426d848924c2017a127cfff0bae22ac3184249851a0b120fbcfff1e5106be7ff84cc8347103421f406f9a8a323c2248d4880030014000839d1bb20de2000c6cf00de000209fc1bb1ebd01be00282590a0e09a413281f500de0ebc34181a9014101be1d7868309ae1a640508f9b034214a2000c25d0b9209a4137825904aa001414984c703ee00042fe8113092a01bc26a867d0d321b6c2c886a3035e1d02037c4d70d3214a40d186a28003096412a829304ba0994134826f0b9601bc1ce835f06a23ee41a286a109aa38bc0cc8fff1096068431880d3027e0e241248001039628aa000cd871abe00041e38d708493131c1b4910f03963c0c51841f7800a07d209fc4c7065612b470b824f1a91001603b85c3027e01dc88681f70b7a0014315838d043608fc2bf85850b0e07a40ee84d7090e043c209868f07621fb43a5833d150e22d4546413f827e01da0fbc077027e07a40fb8076827f171428340fd9e862afa05bc06913a501f625086f080ef03f40f78371071a01dc1f3807d0d0e09c412e83c501fa07bc140844f066607a405b41239be612246fc407781fa) (ReplayFast.packedGroup 6 0x10746f98011080237d474c9007125613642768df90a46051c6d2406180b6112c64b8cce809f13542388df08087016c02190b70a15010e02d848f0991001e0038df70a963ca40038df70926123c285403b808200140af40378a96171c263401b9f9a131a003c043000e02940b1805b0086013c01b81f100c202ac05786b307a6001c7d1801b1be60a7406282b9056e37a47aa803a806f010c0038fa3006d01860218007014a016c0b180070086013c0ee8fa3199e037435983d3003637cc23e8067057203146eb82b5056e0182027c043003637cc033800702c6016c0f981f5036607040e381c507a637446fc8def010a013c78a8fed053a11b46f4404f80b6058c02181f3006f070c6d28007199e059401b4043803637cc23e8067000e12940b1805b035206846b38dd10086333c4008165007236940e1804f03f201ec03184d680f7058c0e181b91bf213a40e8406387a6333c06e808500c60fac8018def1bd20b3c944406380ae016c7ae8dd7202641cc15a80619bd247dc6f3404f800e010c66780dd034237440d6801b1be611f4033805b0a8a15346fc86a30372013c6f880571eba41cc77a803b1bd20ad436b87311bcd013e00381a11ba206a46b38043199e15146fc81b90a7605946d281c30072006c252880101f202146f983ff01ba11f403d8f5f1062114c36e82c908ce3e543cd8fe11bea130424d86091bf5010e00381632251006e00381632252001c00d80379e16359a00dcccf02c605946d281c309da44dc74c8fdf093a144a003c05b02c6010c6f880071b4a03241854007806e010c6f88d3b01b212940b181c3003605b40af815b226e359c1ab802d004e03d46e8803f01c6066c0278df300ce3eac4008b5300c2141c2a28df9000e06e46fa809906ee37bc04a806281333bb47fb40618386057c1a085011035013e00d816d1ace34ec0b191371ba2066c0e1815b01ea010c6f88fd91d3237e40038df4803713b469d81c302c6013c1608d67007e44c46e8819b006e056401380e30036136406c84a500b637cc03380611bea4534040880080c3070c0b182c11ace00fc8988dd10336056407a802d00c237bc0db86bd1bce025616f809480c3070c0ac802707ce049440b404f9a76010c6f88037009e02640cc8d67007e136406c8083094a058c02d80c9199e018427684e91be620046fc8123229a37d4048840b016202e46f7822d037e0b5402e87870546425a05cc4f9103502c60cc8d3b1ace00fc34482df218e40046f781bf012902666b3840706ae070c0b1805b03e20f4c1f38def0e2646e41968dd10336061c6f382df053644ec2fa861e809f010c1624037808637c47d580431be20a042c3805d199e026469d816300b613546b381651b4a070c0278df308fa00dc23580e5084500de01b92710daa1b8406c80971062066429d81f2809f10240274099894a058c02d80c9199e200420484d51ace05946d2804f81d613b406b40439a7603640b1805b08e6010c222844b1be6333c13c808104fa375c00f8de9054a02641f986e71bf61d1c1688302808734ec2398043009e03bc05c80b1012237d4200841c8163333c239804301c602c441886d50dc2145c40c40b9809e333c69d876f017103be0278ccf1bd234ec07984730dc61e2c3cb87c7013232e414e82a11bae37ec6f382090bc60bac14a8df50b96452206bce9f087d013e69d80d7003e013c0778dd6820b02b46d240ef88e6010c13e8de901321b8c374876d0f3632e46fd83f31eda37ca06bc16301ad038e240847f1bf640846fc40e180b603246f8913709b2204413c827d1be644a46eb8de91a760a9476c40d780b60202031cde705aa018a04ac083052609d414e8dfb012a0b7478b40bd9d3237d205cc6dd1911018e042818b07821c6c292405b80b61434031819901c202e480d406381e237dc02d8df901c20a4406980e31a76020c07480ef199e37a4030803700c6035c6f980bd01d6369409f90931ba20c5408280951bde426c36f413f81e61c62082c0ef1bd203a466780e10522348418a819f0fa605946b340eb821213b405640bd80b6035c6f98df901c206e40de81bf1ba236946f7836f20fd018e07480e31a76016c6fc80bd015e018c1698df301d637d205ec0d301e237dc148805b1bf211fc0718d3b01d2333c0778de9042a04146f880e10a4e136405e8da50a5a37bc167813e842b03cc3d340bd80b637e405e84d909b6409c6f9410588e63b1c40c40e5881637d202dc0e501c2199c33280b901d2333c11d8df100b6058c7ba82871b49016e11d8df1016a02f405d8fe71bd202e47f08d3b01d2333c0708665052203c46fb873b0da63cac18b846b1bea102c2848e1d1ba2172c18a87d30336359c082805b0066225c10a8dd72106379a18bc2910e761b5437080e10176432404c829d062d08ee05c80bb017a3f8469d80e9199e02d47f38de901c208ec14e82a5062f0a846eb8de704160a4a11dc0f11bee11cc11d431581c2199405d829d05420c52072c0e909b203946f880f11bee333c2728df3007a0d82072c0f11bee039423e86d11be50c5690c8de681cb136407080f11bee039427284e91be6369418a80e9199e209c751854510ea374469081df03ca376218ac0e90617333c143c165062d04fe667803701060a440698f5e81cb37bc05a80bd01763f9c6f482cf01c6)))) (q (q (q (ReplayFast.packedGroup 6 0x140c21740958342087a042cb7d122a050456d407b874e3e6a03cc515121101b602088f280cf19d433d8c5680c715842c44061837e0efa02fd1dd031d016e0208a7480970e7454340478c0613fa022c66f0c1e1652021c029011e006404882470bea17b201ec031003e091a008d19d19e1003e6ce829e800f02c401e8d670086333c01c8011000e01146fb80dd001e1b446fc8ee700d9003e00780111f0a170404c400f801e00446898011081213e421d40458022016c2a58fd0808700f49394011808600440e1817300b6152c8a180d68087010c6f9800f1bea00f46b380071bee011c8da877b0dba0114667803909a10116022819900c234ec023800f1bea010c6f991b50ee63b8c7d5804a808f01140cc80611a7606b40d088010d8e3a4a022c043002237cc0078df5007a359c00380471bee011474a8ccf100200e406e80ae808b011c6fb8011007a359c29d804502de3e8c69d8061033603846e84045808e37dc0078df51be6120c66788010089011e2a580110386016c0b981f2808b003c6fa803d1ace001c01c80dd00c601e46f886dd0f3612ec2358a431a75010e02184d90022070c01e805b015a05cc013810900760432021c4d90022070c01e8d67000e06640228ccf007202e40218dd1072e15142a58df91bee20040dc80dd22e1011626c80110386016c0b791eb02b500466f9805b1b4a011c00884d909b637e40c18f3f033244a469d80a500c10046008800f1bea37cc02287030f1220fa022c00f1bea37cc6d280110806120c023803d1ace03dc0338089000e052402f887524720d5c6fc8dd11bde09e46eb804500f611643c586bf04023ccc6f3407b80b6023474b800f1e6643b2023cda51be6003c6fa803d1ace001c6678039008e01ec04a91b480f7011c01e8d67199e00e40088da501ee003c6fa8df30806120c0338089000e20040bb8dfb017a37e40de805f0d821c0c38581fd0f121dec22c84350b9643b4309877501b603546f48d3b055e3662023cccf002236946f984d909b637e40e38545008e45144004047807a359c01c800f1bea37cc00381711bee037403c86d30ed220fa008c03d1ace369407b800f1bea37cc2418007010a37dc03d8df108de34ec7488ccf21de00446fc81c70a8e011c26c9144808f011c7f180958eee1dec75186dd1e7244b203dcda5010a37dc6f980e31a76031406a803d1ace03dc0078df509060224003805b0a96131c85b80951bf206f403d877481c736940428df7204a06b406bc54b003502160078df508d6119c69d8df100ae290c46381991ba2021406e80c59f56333a042c4a5007a359c0038fab199e200401c8079010a1b4a03dc6530c8e01ea05ec05b236502e601e8d6701ea03dc082404b80b6012c01e8d671be2011c0038ef3118e06648028dd0801f003c058c03d09ad02962a58183006e141a008c05f09b61c2c3bd8fe2801f00f46b38007001e34ec0088e991be602946fb806101b2066c6e88fab199e20041a386d30086369412c83808087041c056400f80ae016c779901307d23d440078df7091e1524264400f80b6404c02b8ef308160fa42b8803d1ace3eac66780390332010c74c8df3053a0244003844901ba01e436a8ee30d86046407a800f0462089c6eb40af9f0e01e2055c4c30ddd01866fb80d9007a359c01f8007015e333c0308df51efa4262030c0af199e02ac6fb803d1ace00fc00380111d32200403040af9f5602ae6fb803d1ace00fc0038df10fd2206466786e31e221bec08c803d1ace03dc07c8da51ba205d44089137059637ca030c47500c102662048d150a0d01b601e8d67000e1364276923d1b49010e00384f907d213f42e180e70085004626c803d1ace001c02d80110132401c2768df91b4a06f48968ea30db21cec0364011802237dc052c48f0ddd004602d801100db029466740119be600f46b384d9000e209c37e801102f63742008c4d91be602ac06c8007007a359c01f807908fa1b4c3b8842d002202bc6d281c909d237e403380830122016c0b980b10936034403682c900e637ba058cdf308fa001c01e8d67007e036403c86d300ce020c6fd80b11bde0b7403940b1800e00f46b3803f01b201e436e879b0dae02e46f485d11042148c49540af800e209c751887500be0eb2055c4a500b62004052c4fd019102668038df90a1a125c74c805b01320d646fb409989b200f46b3800700b611fc2768da5043212dc04c8d3b0342408a04cc083007a359c003805b01ee06f43ba82c91095025602d8fd1216e4682031d1971eb60aea027c041026d00f6162805b007a325c66780631a76001c0278df70a8237e404a8df5090a100423780a501321e2a052c4571be9026636b8fea812b00f404a8098809f026402d8c97199e013c23f847b1bf2401c6fa406380b6018c78f409980b6325c6678df3013237dc23e804f058902662a5803c809f018c01e853b000e013c8cb8f5b0fe1018e03181a91a75018e03182c4812b13e474c40858e2a425203dcdfb05a237a2031c03d0332001c02d8c97199e1fa42a58df680c31cec06a8ff4809f016c2398f1f1a75010e1958df6807b010c6fb804f008637dc26a8df100c2001c03184fd02fe333c01e91970daa1c847b6841d1be6100405e4063808637dc26a8df100c2001c02d8925232a333c01e91970da61b5438087211eda) (ReplayFast.packedGroup 6 0x108426b805380a62efa04ac02f220615846ce85fb047212c432c84f902aa13f409b84fb0012452c04a80a782ee05ca04ac5fb047209b202cc3b501160e9428a8709186900be02c8009065a00bc6ce85f901fe3eec2484059805e016427d866710ce172202cc009065a00bc27e84f90cce367402c805701fe1a7438281eb012a046c64e4095803e006419780d7061e0ba425e408b98ca31b460f8c6917f210a462d407da37214a202cc02f0012007c26b813121b900be27c807d09fa3fa427d807d00b217e401784fd1ffe17ec004808b0c5e1724196832f006610e4053880a811701642fd832d0012346403e802f09fa3ffc0e38fe11fce0af427d85f9065e00cc33386890f9e022c80b8511081e3c3a045c32d065e00cc333868914ba3c3a02cc07d00b23a141aa407d80b200241c6807d1d0a13f44318d1909c2330203ec32d065e0c9c27e807d0e3a493203ec30f005e0cb40f285f91b3a01640eb838d011613ec19780330cce1a241fd8fdd06da0f0c06884371e4201f42e4408b8cce17ec017832f04e62122017cd9d011e13e4017875f1b3a13e4061802f219e133427d802b064e108c26b810f00bb0244045830f071a0aa46a1821b115e229487e885280b313e434e8d9d00b23fcc1a683f9005d016634e80091b3a13f402c900300ba218c68c84de80bb1a7402c83eb20060174004809509ae03ac1bc820f04ca3102075c32f065a13a4049409580ba1a7402c900307d600246ce81a9202e0b0c107837909d2143202cc4fd00ba1a740048d9d03ea016407581a9012a032c0ab81c51a3209841bc40eb89fa07d434e80091b3a29740a283f5118e02560fc86eb017605c202cc32d09fa07d434e80091b3a016202ec69d065e0cb40048d9d07ee00bc01984fd04ee07d402ccbbf1e16025452e8144805f45b42d5400980ba0cb4197802f0012024423180328013002426a802f00ba0cb419785f50cce17b40478033082a1394285402f8012016402985f51b3a13e435184fb01d5002602e832f065a199c2fa86891b3a13e401780430a6e13ec26b86a31a160024075c49108be1ad2021c0190bea3674742809d1a16054c0758710805f0174197832d0cce17d46ce80430962135c3ae85ed051a00bc74281532029051685590191b4500be02e832d065e36742fa8043096200bc0194137a2520d2c040404380ba199c0208137248e010a09bc05d065a0cbc0198667026e00bc2fa8d9d09ae06c43ae82b30bd904de02e832f065a02340198137039a297480c413780ba0cb419784f90cce17d46ce81971d0a08d427d83490a1217b400181e511a61ad202ec145026e440c26b805d01cd051609b91030ad6157c8a981372206135c6ce85f509f6015c0ba82c6826f440c2b5856d00821a240a2813709f605d618982e0826f36747b98d011f3a04c409b4145a206367427d817f030605d4881856b071617d4459817b0289060e0aa86891e62415a0bfcd9d23520b820bdd1030bca048425f417787ba0cca0bac1d30ad615b42fa83cd208e13c47e58f450182014c0198121197d04de2fa8f73085e225c85f813682e70c4c35a41719a320b0a0b7c20719b10196032921082db171461f415f8a2a292a0a4c40d0875051e69782f8826b1a1c09a412584f619f2091c0411511043613b826682170ce4543407d8186129c03e410780ba0d8a082d0cd150d025604a81a11b5903d61d78f9a80db008428080f48043042c489891700da181c48780210d0e2454091890d021a15942ff81050cd20c9c4798d4f11ba17d41a84021922a048c48681070fd639d4082890b122e23e4038890500420f24406851d1c62142c092813f80820e8a092cdb909b63a64713406d827e048c4868915122e19b4852812500d904fe091890d1212106c4834125922a042c4898107021a245c3f58e750fe61b2c31d82f31976147410d823d00d10436091810d1219048e483810b1226041c3f986cb1212245c8e385bd121d042e2e180f5121a042c086c10d122101b603688dc821b041c3f687bb120e3e84484410b8be21abc486891500da23748c888f3122a3a1409d406d9e8601b2083c9171d8a2452082c9090a2a13e405840f580f202c2079c393008213ec00040dd9d8a180c72087f30a2e0f2c00b82cf0a321b2c06e8638812b070404a40ef82160cc2075c5f50491019e337806681cf157c1a740e58aca0f42017c02f1125017e02f8db881c72d5c56585c51df62d845af8ec50fda1d2c071813d0436387c19e40e38b860df407285c301c62d72072cb5d07521acc23c838d16c216f42c891ce81c72d8459e8a2b05f602942de8b5881c3145405840dd81be11fc10b40d7871a330206ac6910fda1fcc39e86cb018b399c1018e20817b44fc26b40b98d36360a058c0af0b7a02bc5c180b10b862e1a058c0b1171219bc34787f30d962d545b291c7171502c62e280af971602c45c48b8116aa2d9420d85c7170e12bc15680ae816301045c080b116aa1a345b2841b15022e2c3368ec51a9e341c01287ed0fe628c45c28b830f761b2c2fa86870af6086c0348e850b7e09745c386b521c20e342ff906309fa04d2059d1690f761f6c3dc8e750c0e215415688c322ca0ef431d40b195022d542b88ad105ae031c5b28ca90836043c0128b8309ae02cc2b2866923f60dca057c5c1170502963038d6a8133)) (q (ReplayFast.packedGroup 6 0x396c2f385ff16c6076c5b480c705ae03d4038868d0b7e1ad201ec311047900ee02080fd0082353c0514033863200b4019803b219617c4358816b0ca900ee0558033807600cc40e403b806600b42e3803b00fe1ac403d89c30d120ee422780688077058c18c802d0066170c02785bf0d6201ec01d80bb007a04741c3923a807b00ec0b1802d0b860c6402785bf0d6201ec26b80bb00b900ee0b180331d4e218c79f8742806746b4016c1630b8e170c2df8053006600b401d83a919ca07a418c82131386135c0a78d47009900ee01681630b8e014c01d89c30066135c2e185bf21e201f201dc163005a13e48658004805b00f42e385c320ea432c0b18053006616fc18c83d30c6a00b40f781dd007601ac2a5854501521e341b48d8508fe13e40d1867d013e01bc041807505920c143a391170fb232ba03ac31900bb3c140a7923a807700ec0ac8eb7021213ba016c163007a218c2e38053006616fc2e183190a0e01741d384d7005a0a04782825e805b113c01690e3061101ae6bb8db302ca337202ec75519c9016614082110d8900f60b185c700a600cc2df85c306321ac41d484d704263c140a786c4806700cc2e1907500b20f7c0e285bf06320fac7e685f9007a0bb4140403d807a0e1c0a7820d04163e7c33e40598b7e170c18c8ce505c60ea408e83870502097c06782ef0dde0d4a019c5bf06321ac401983e11d06016400284f901d9016600c8dda8067170c01983eb0bf20e1c014820d0416440c00240339e160c64140836d06ea0f7c0e283b10b7e170c35888d31f9a095426a86690c46057465b803304b6128c6a1867d0a3a2fc43ff8bf280a7058c027c04f00a2430a027c0e90101010e04780910182030c6614031801e13e41aa400f8012367427e800f008613e426b81b100621a140278fc5215613dc02e84090199013e00680310d0a003c6ce804309ae0f5400485bd23f100c6007804309ae14a40078d9d008606c41ea84d709f213ec2fa8f9b01ce013c02e86b507d200c2027cd9d0bea3e6c27e800920060fdc3ad8043001e36740d88f9b07ee17d426b83d501ce002415985ed00d60fa2021cd9d001e0f54099812109f6002402183c90426014c02c85fb2196172478c92550509010e26a8d9d001e0f54099812109f6013c109830f0352432c02180090d0a3c641989255218e12f202cc00f1b3a0f54099812100ea022c18780588117432c25340758426135427d90cb0085014e109800f09aa36741ea8133024213ec00485f51f360394114907500a60164021405389aa084c2fa817907da014a02cc0091b3a1a144f48331041643a2029c4f9001e131c33e84e50a19013e26a84f91b3a13f40bc8133021e13ec004813f009e3e6c35a85c320ea014c6978d1b0b7e45647a685510fda1eec87f87b080a73894673844b0c9e38a2027c13f001634bc7128ce7009e112c2238e291c4e03c47e8404f975e302457b8321154d010e0b485c8801f067c00740318c8a179a007c0310a5e135c007841f003e00c400684fb09f200242e484fd0d0247e2007c03109ae0c3c02184230472068400740438012135c20b84fb09f2367400e809d0086342c2108245009e0b5c875404f8256022c28a8059185100c627e8009226200c40278009001613ec697805300bb13ec27c818c80a700241e484fb09fa04fc26b8199053a108c06680511a820e24112404f89f6002c27e813f09f2135c00f84091ffe3fa479481c11d260f3c0a39074806313ec26b84f91b3a3e6c35a85c30062007c205864504d500c626b8043084500be7d58368801300c413b8689001200bc04a8031009e440c74d8cb704ca0dfc274850a809f00c411b802f21121a240188e9b09fa025427d84f90846135c0878053112e3a7405a84c9009e495c02e8dce80a700bc844800902060a12018c4fd00a600c404a802f0d12367484480750d3a135c2118057014e0c3c06b83c30141029e01884d7005e014c84480950846015c6ce84f909f61a2405b81b11fd2070437580a080eb014c01790890062025427d8075217a029c066d08f09ad029e27c80b680eb36742588053005e440c2cf8ae3001201d478c80a722561a2479d40a79b3a00c468782c680eb1a240aa912b0705014e6ce802f0062025427d80090b9217e418982bf0d12440c863856f1ed6135a026c689067e440a018c09509f600c42fc85c904ba014c04a8031005e422427c84fb184201d488185f90b36029c026827f025a040440540a7898e029c092827b025e203c4dd40a78552203c05b4053812a00c427d805280eb00bc04a803109f63a7c029c5f90b9100ce80682110b5e15ba018c0091b3a00c400e80528063025401780090d12440c0188033042201d2019c031014e36742588033024213e427d80b6814f029c0688689005e0e0c88180311b3a15a4863843d057e033c06681770799029e0688689005e0e0c881919f0062367427c809509f6002427b81d30d460f6c35a80a7218e03aa053c5bf0add00c6017910301a2367400486890062104427b86a3014e467c1c183db03a644ac075cf451881029e01780d1220613e427d80091b3a1a8c10780a7188103460ab8155012a00bc00486891a3e04c427486691b52142c2868cb7034a431c85e409589f2367404a84fb22960e342e186b4812b00bc88185630bf600246ce8239012a) (ReplayFast.packedGroup 6 0x5c12082530731005e34a87f30d9601340208e0d03d2005a072c009019a002c1d4821b1936043c86a91630ab64412071c04d15b201340208a89072a002206bc8650861033609e8008809b170c004c0410012038c0728c931599002600180d701c63b143f687bb019a0394005841b0af6086c07380c7009a03d424f82e521960022073cec50fda324c53786b71429038e066800b01ae031c026849f05ca432c07286950fda442c063800b151a1adc69985f501ea0ebc538821b01c503960668041169e1a3400180d7018e01342818ec50fda033409f849f00160b9486583c901ca1ffc28e84f90b4a142c6dc8e991c4e136c5a040e58f760d0c53c841b0d6e15ec6cf821b0bea03d41d780e386223104163828d0409035e06680d716890376685836281af2e546498ad281ab01a40a78194819b033403890ea81a316fc5c640cd83d2033403880690436328c4c440cd801a01c454140c58cfa000a060c41b0005027e257800281073aac26b407b80d2086c4e58a7112e5012662c803b14b500fe5d48ba50c062e8201ec0410009000e77d85010005005e03d8a8080072d7c00180411df6005c5ab86950fda1eec01f810515522a1c88080490d2a1fb43dd87f30d961f2c01e808316b900fe5af8003002e2d5c34a87f30d961fb43e587bb1df629c41118b6101062d745ad803da202180c0e78e0c802f2d7c0018efb002e15c41ca80e2802f170c5ae8041109e2a1c00b8971013e2aa200bc1e900820df45048a870b862d7454782fb1c822aa2001cefb008229ec0628b5f002e2d5c7a18a710436000c44d8a45004717d41728e85093e00262a1803c80072d7c00b80c1018a00fc73f8b570bea010c1d78b5d008a29c410d86950fe61b2c5ac800904ba1a1c2b28139026a19a424f82e5106e0cbc1888003004503165af8017132a010428c8a9f02762d5a060cb5f1cfe005c06280c1132a145c05740c181822d7a062c0c516be005c060807d007d031600b803f024e01042f883af03be110c26b8f0523f6075424591af069103060418b56802f2d7c02080c101a2005c2e18b5c802f1a543f986cb0fda1cf400b813d0436031406640d181820d5c2b880e316be01041be8a08819b01fc54740c18b8601045af8b5d01822b2c066813d043619cc34983d30fda1fdc3a58767199a05446cd40cd96be0104565813d043608e46518a0881832d7c0208acb01821fb43a580cd027a086c6668aa0819b2b2c09e821b199a2a3c54f84792101030657c8b5e817f08fc09e40bb8be612aa05bc517150102ce05f80c30a7102ae19e899f022a243a052c3b71edd02461d08032808b181c2a883570d2a011442d80a519f20f2c3f982cd0f7e1b2c39588291aca11f406f809080c7107c03140a984ba336c89b9230814f0c7c19d40a38cda0bec06a8e41150d01965098a0b030a2822030ce6d1c1a2a7200bc017027900fe515804116be2d5c5b08d4f14f5005e10d80650e7e1f7406292471e8618d414e806105060a9c15582f505fa029c2528017220a028c12b401780fe086c0328805071e0dec34887ed0e960cdc19e865d0646067401f8016814f01fc10d85bd00ca1f745a38d65169d005e03f838f06f61a443f987bf06ae18dc23a80970dc61b7c395824d0b2a16f45ef888d0d5201cc00b40618436019439f87dd018a01fc9238f4306ae46c47ed85ff0c7618e417a82fd094a028c882838f06f61a443f6874b066e0cf41918061055611d40ce803f012e1b8c395824d0b0e029a030c21b00ca1cfc3ee80c51e863f6c8d885ff0c721294051863b05ea0182053c0e307e609e4132884281470d5c207840b04ee09e433e80e280c301fc11f855f248e172c10d8065100a0d5c882838f06f61a443f687f30e961efc19b865d06460a2439b87390e561d647bd859501461aa40308016814740b45ef40658e9a39ba029c05300c9027e02980dc8027014c009407380a601ca04dc0530a5502560298eee8123014c40f408f80a61aea045c0531e9d022602987fc810f014c7924083811617c48298087010608840448f9700d1022e2df82430fd639d43f687cb0082022c5548a8708d22a8a045c08701121abc11080690fae28aa044c21b010f29c4041c04114f501f6004850680f7378c552406f808201ba03ac053016501762f487611ba9014e029805d00d71fb434a405d80ba0104426405d80a601ac420805d14e20df443b405d90de01ac42080530f220224041821b027a01a443b805d082e009423b887b0b7e21fc257886c80bb017407a805309ae043c09881211952145442c80b10766150c145406b8e7a014c04180870d7201d41af887680bb01743f687910f7601ac03d88a70112020c44c8779083621ec23b84af0b7e232203dc06b00a601ec81a406b90fa014c035807b8fde1f32035c07b10f601f403585bd118901f603d887b10fe16ec43b407b8112021c2ab85d480eb020c04382aa80df002403b406b80a6022404388391d89017634a80528007026c04e80e50bce17b414780030469014e02985011105014e029805d0162221c27d887110da35442e0887a80bb171c43f405391761454456404fa19e010a026c571015e145401d8a2d0d1a41d406382d700e20ebc07a85f50d1a013404e8d0b058e194435a404d818e1a34038857100620b5c1d7916d1a223c148fd85f50eba))) (q (q (ReplayFast.packedGroup 6 0x2c002800f0652156c865802d0a52064405484d321123d1c823809d097900b6865800b0d1a135c09884d30b9100a62ad90cb00820df409e85c3043608bc81480bd000a1a543f986cb000601045448a87005212bc0308064805300140208a891522282c0518ab2800b001400490eb0016001401490cb0d2a1fac73a87f30d9600cc020813d00fe170c10d822f016200b405e855b205100b60208a89150e092c54640299b2e00160f484f90a06002c1ce838d00660104011802d000a01a40208029003202d4061812d048e132c0a48587025d00ce005803303da02c4019837d001207844d7403386fa002443c806e806302fc11a822f027900960ff8a7c80471a34010401da1d600260198571008200c4034800f2196017400481e100ed002600e8009006600c486580690ae2145401180ae803b1a543f687bb006600c403483af0012009400e809d026246bc26b80031f5643fc7d087790a2a195c02182f3057a00ec14d8545019e363428540438d2a1fdc3b387f30d960f649148be080771a3403e8bcf18be0e446308687060e0bcc0504025804a135c08780030d2a1fb43a587bb0082002487f8fa10cba042a012c03100d21a543f687bb001215c420b9101004a15d42a7803b0a06049c782842323f6297428a8c5f01261a1c12e851d098a319a01dc0330d1a01f42b88f0523f6151404940318012086c34a87ed0f760332004c0330ae2002403886950fda1eec3a58031070a010c01d821b0af643343148105082e22a434380a7009500ee18782a90075010e0188033001217d402780710ae200ee0f0806e80130024018c0690436031c34a87ed0f7615ec20b85770a9e33e42b88d0b09ae010403d8b690132045a004c57100121a543f687bb0e96011c18f8327006229f45b5833913c24402018c03301ea17d402383270d2a1fcc36580310c6a1a3402186b505ca127c5b88a7d008a29c45b4821b062200ea023cb71008e0124018404796e200c434a806b0a761fb43e587bb03322dac8808603008e22747c0847f04c501ae3f687cb00660ebc34680310c6a1ad47cd808f16d5012e186866880632db401980310a5e2cfa018cb711d8a1fb40198b6d006206ac0fd83ab00d2265c53e821b0a0645ac08a806c80632db42df8b691e6a02c41e9868d006600c428b8d11132d01260228b690aca421a01dc3af01ea04e411e8153051a14cc6ef403380d601c434a87ed006600ec041839d146d00ee020803300d601c434a87ed00761adc025403380d601c434a87ed0f76433410d91c100920e340198073007601a40f0807911c901ce03586950fda1eec866821b03d201a2024c073147201cc0248a3700e61a543f986cb011218e43018a3c811f180c44e90a11f010226024806b00e61a543f687cb0f760f4c51e8a37219a16cc92c8e40809301ac03880410d2a1fb41ce8089009202c425980ea811712d4001408980d601cc03880451479012603580710d2a1fcc36586390bfe01cc31f82d1073a15c4044815f009102260358071071a01cc34a87f30f020d5c1e9868704ba159400385b904a21094001872b0e8a0c0406d845080e701ac03886950fda00ec35b8073011201041ce8a870c062a32044c6950fda1adc09140738d2a1fb435b812300d6010403886950fe61b2c31d863901be1fb435b803b0f961eec1e9839d150e488c082406b80e601ac7a180d680e728a403580d7147a1a543fb876707b21a3403580e701c61a543f6874b0fd639d4538821d147220f40228a3504ba19b411187bb06ae0bfc17b80731da21a9c1dd860b0112022c003800307221064010809501ca2eca039c6950fee1d9c1eb806b0d1a039c29d80e30d2a1fb43a58a7114720bdc17f8045146a097441e866d043a088c3f986cb0f760d5c1dd86a50c7201cc23f87930112022c00383910042039419c865d064a15d40478471083212ea072c83d043a088c19a8111011e13e42aa87e7145d038e07186910fee28f40528a1481c719b43398a2681070104058851501d501ae041806b0f76038c2df80e501da030451640e580d61adc07240eda2022982075ca2d0d6e29f2071c0e301cf00ec8b040e3800617c4872806b0f76038c35b8a2d0ef216fc51a40e58082038e2df8a7d0006106c0128a8481af010434a8a890fe61b2c0018a0714f241bc53e408380821a543f687bb00d2086c04180cd818215ea041c0c700d2086c34a87ed0e961eec2b8857720da197419b8aaf0d0e42b202ec571001101367318002802f275c4c28e5912c5002e00582790199002e00b80cd043601048ae80cd001208fc005801700821a342c3857f0b7a13e434580828017033400485870a060134263805d09fa002400580cd0006035c13b867c80bb13f402684c70012000c1cf867d0b7a125200bc01705ce00242c380cc802f00240668587002d015692390290242064c02a4017809a002400b805d08f2131c2af80cd0082000c26b827701c5017600480170abe033402680410d1a000c09f805d098e161c26b80e3824209e433e80d72092082c198405d801203342c38009019a08bc00484f9002e035c346813f0be6157c92380cd04360134020800309ae38c4087812104f20dac2de8265220a217433e8695094a1fb43f981610e961b2c02e833d0bfe18e454440178012010400580e301ca2a1c34a87f30d96) (ReplayFast.packedGroup 6 0x30c89284cd025d002e00183a920ce000c2e380030b0617040488f850d2e1a6c1d484d521aa105c00685050a02079401e80c91c62489400588f3001e0074187826907ce0044009801b127625144a08937128e022c267401b844223b4474807511e1004e46d822111f5004600186ad0c86240c47d890121e623f2007c003012214141d484d521aa00f42c18697001a037411b91f88017000c048850507521a6c26a90d5007a38c40f280c90a0200442c185c11f0a1a5c006800f00160da4044801b191e327c67580d908fa004c04c80dd0456163c07781288027000c07b86970d36086c00e83e704d23234003801303760b641ad8083010d007600186ad00b1006e00184d50d5a06c40c080888023192c263400f80060244657800f1b7601f403c8dbd1b7e170490f400f995e002e00184d5012217047c2809500360da2004c5c1000500162e38003801e01c4001839b0082011c0078003000a002413384170abe17cc7de80632196170c0428091004a00a4011804f013e39b473b87dd00ba1dfc816804d00d5002603880910012140c89b8021010a000c2e1800503ce15140cf81a10a16135c8b184651f56033c14b831d029a0092004c00b00061434288851d08aa16f40358d05005900160018005083e458c087821b0b8600440868043067a1d3c36580090052008c01f82fb013e18f2004c74f0d96011401d8009013e18e2008c2790122000c002841f0022458c0d3801d0d4634442a485430062031200ec5850005004600185c30a22023c65582790006107c2de8010800b024400281932282144424c8814800b000c8659104800701c40018065010a007c02e8357013a019c0018635003a001401282210066172c2df805700be1adc3e1879f0ea20cdc11984dc8067027400280250442000c01685bf00aa017a018ce990a15007e001800f0082011c002804303f6009411087b70ec60f5a001c003013a011c00280250052008c060809f1aa9000e023801d000a02440078503006200a401180c1013e1c241568003001601ac3c287830bea02943f18069003d00c600e8005012200c402880330182027c001877d0f061eec3f19169220218e4025806a80d318e42ff835c80cf0244027405f803a0014048806b00ce164a02bc0a30009011e042804680a30214048805d079201a409f805e8097002c2ff80a0803b0244027804b003a01dc035404b801e021402e83c90096140c038404b810a024409f806f00bd0076007802d009600140388029003a002c06085bf0046027c384401d812200742fa862506b9012e042800f013a00140488025044200b4027801d00ee01ac03885030042029c343802901820374055865d063e15e4334908900961f0c2b28423050a1d4414c805100ae44dc66581cb1e8e02a2055c221040e0cda053c085008e024400f806f0e91028e836806a814317d41ae409d8082010a042c09d010a02c204ec515005102666628da102ca357a04ac07b0b623602044c3e903421442030cd491ba6066c6c1401180d6044c030826501120042049ce3319da01f471c409189f613e4038408f88c61442044ce3700fa38f2042c1e90a02003a001c44d0005020e213800280ff1114001407d888e000a03dc449000501e6225800280ef10ac001404982da0122039c0410121003e0148519001d01960328519005101c6070802880cb01940d54005800a2e4a01fc005007d01be002808480d700145cd4069800a078a032c0051d610186002871e80bb00146974055800a428a027c00516f901260028c42808f00145a64045800a2932021c005151500ee0028a6a806700146424031800a30f2016c005175100a60028b6e804b001451d4023800a2e9200fc00515b500760028884801f00144d2400b800a2e82004c00514d6299c3018a6c800b00242e180410016001406a8503001d002600280090ae60014034800f04361a543f6874b09f2140c2de80030046007416d80ab067a0cdc08a865d133205f44d3401d800a0104012400f800a365a005c00500d208e40048572800b001400584f90039002e002800f003e002c001813d248e0e3c2af85c304e6095c882810d017613e42078660800b007c0018041005200b4002837d027a157c2f985bd045e0154218810d01762172002c01f005200b42798005003e00a42a680f4805b00a400f83af005a00142df800300121a7c35086950fe61e0443c8b75171a127c172831b00621294731841709ae150439a40318caa18840ec40058012001434a87f30d96000c0188b45146641bc5c8403180122d9a016c029003e15140184029803e00a435083af003a04f42af85c30b7a02fc11785350196033c29c82348053007c00e80050d1a170c2f98f82803f0024014801f0d2a1fac73a87ed0f962e545c7846901a1007e014801f005a00245c886950fe61b2c0018009006606145b3403380122e3a016c6950fe61b2c0018005001231d46158a5f20de2f6200fc0290d2a1fb43a58041001200b418f801f09ae043c19c8a82803f00b43338029065214a40c88033013a007a019c02d0cce002c01480090d2a0ca4571825d0d0e156c3f986cb0006108c04984090a3a16e426285ff18ea4384615401f8016097434383af001e156c002868d003e08dc056803306f20e4413d807d014215140678ec280670bc41e6402d8052)) (q (ReplayFast.packedGroup 5 0x141400c84d70006002c00480171c72140404880191b06004c34b8fab19da00e47ff81f51fd2066400f8077127a006c6e980f902321bdc37e87150db200746df81b50311007600581f51b9e3fa47ff80130082007200fc00b03ea373c0cc8fe91ffe360c01c80910082004c49a801b1ba603e408c86f70dfa1c0436c88751b7e00760e1928120723dd470b83af0b0212a46ee401b8332024400991370342212c6df8d4901a603dc08c86fb0a2a1b8c04b4019800600542e08017a0f64184285401589aa05e40624013802600541b48091002e3a6426a8092802f000c280800b002a004c1b4816303ea067c2884015800613ec00580030386058c0ad8e31004e0cbc34186690a0207d40a180f28027000c280816301d2004c01a80808027004c13780068027002c6438dbf02c647bc0e28e291ffe03a47f4884b1ba603ec0d98fab1c66004c8548ddc80270d6c04d929d07fa0ffc3968e391d4610ec26c814a801f1414001400d8a02000a005c00307420034007800b148500360018091001e135400585050a0200342c78ea706ca0ac2006c003006e000c005800d0a0a005400980170b8e00744768a11022a25a200bc0030a0a005c2e388ec802f000c005800d012201cc5118a57142214844b4401380060054048800b001a141428080172492004a00bc003002a170400784170016141428085c5003a047c00b8115133625ac4b2896701160ab200ac003001e002c00685050a02024400a868304e2171c909801d0032006c0364019934600640b3401d8006024400785c11f0a13542828d831b0200f403d812d193d006e00185c50122003c2e08f8509aa105c005800d0a02005c00d801d0116266a00ec0030b8a003c26a800b0a0a024405c8ddd007a0454110883a802f000c00784d500160034282850101222a04045802f007a44dc0308834802b000c2e28003002a01cc0068091001e17047c284170016141400b801d00b62b1455c8077028238c46de401d803a2c9c4f88521189100760b78e53022a263a00bc003002a1a5c0068091001e17047c284d5082e002c280801b1336022c71c80dd1bba3bdc03b801712e9006e05b81151b063604729808b0972012200cc115016d005600185050016170400784d50a02218c7d580050656005434b85c5020e3c1412f82811dfa0182007c00f02f2135a009c8e11432282c523852112c100462e28002801f000c28085c7098e000c2e0869b00160034282809103460312005c0030a0a07941b880030b8e14042638003001e0244005869b0b821a5c00680c50dca10fa007c0030d2e1a6c2e385c1001614142808091007a09c400c80270056) (q (ReplayFast.packedGroup 3 0x3c04880210012003400e80170882002c00a80130122003c00e84410036066400c8095000a007c01391291f56008c0038e34804f36141c486a519e1002e007800d001500860148009001a00b40b18027005600140588b39011600840094027801a001404880b1004e3152016c00d004b0014012402b82c6136403b81411b7a0074220402980122e72013c08b098e004a012c00f098e0cac009400780fe36f46a28e3b0376036440c847f04de1b7c02980068047389403f8e26802f1f7c00b400b801607da010c00b035d007e005824e803b002c7ff401b801607d2001c69b000500660058566802f002c7d240138006) (ReplayFast.packedGroup 1 0x3001a02440078011000e0014020850d011a0002003c005008202cc00040058122003c718800d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30201 : (runProg 6 (evenMask 217) (s30201,get4 s30201 0) p30201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h64 h80 h84 h93 h100 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z5053 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5702 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,Z7607,Z2826,Z2826⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4412 u29 29) u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1017 84),(R (R Z5333 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),Z5869,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z415 65),Z4810,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R Z5459 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6858,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3422⟩,⟨⟨(R u108 Z588 108),(R Z4954 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1392,(R (R Z5566 u29 29) u93 93),Z1392,Z1392⟩,⟨Z2596,(R Z7130 u28 28),Z2596,Z2596⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z5218,Z882,Z882⟩,⟨(R u106 Z1758 106),(R (R Z5737 u102 102) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2855,Z7713,Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),(R Z4526 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1079,(R Z5356 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z6739,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u106 Z473 106),Z4836,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1239 57),(R Z5493 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2408,Z6892,Z2408,Z2408⟩,Z3489⟩,⟨⟨(R u80 Z680 80),(R (R Z4975 u29 29) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u84 Z1438 84),(R (R Z5582 u29 29) u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2644 116),(R Z7205 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4199 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R (R Z5247 u100 100) u102 102),Z908,Z908⟩,⟨(R Z1816 u100 100),Z5799,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2905 116),(R Z7760 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4683,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,Z5403,Z1125,Z1125⟩,⟨Z2055,Z6794,Z2055,Z2055⟩,Z3323⟩,⟨⟨Z503,Z4889,Z503,Z503⟩,⟨Z1317,(R (R Z5512 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u108 Z2485 108),(R Z6992 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4998 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1579 u29 29),Z5619,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7254 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5303,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u109 Z1911 109),Z5844,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7834,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4773 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5434,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),Z6831,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3373⟩,⟨⟨Z545,(R Z4926 u102 102),Z545,Z545⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5531 u29 29) u93 93) u100 100) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),Z7086,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨(R u80 Z796 80),Z5036,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1637,Z5647,Z1637,Z1637⟩,⟨Z2758,Z7539,Z2758,Z2758⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5196 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5707 u100 100) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2832,(R Z7645 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4434,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z5337 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1995 7),Z6717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4815 u29 29) u93 93) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R Z5463 u102 102) u127 127),Z1212,Z1212⟩,⟨(R u109 Z2336 109),Z6864,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3428⟩,⟨⟨(R Z621 u45 45),Z4960,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1423,(R (R Z5570 u29 29) u93 93),Z1423,Z1423⟩,⟨(R Z2611 u122 122),Z7138,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),(R (R Z5222 u29 29) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1768,(R Z5741 u102 102),Z1768,Z1768⟩,⟨(R Z2872 u127 127),(R Z7736 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4540 u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5362 u100 100) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2035,Z6745,Z2035,Z2035⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z480,(R Z4846 u100 100),Z480,Z480⟩,⟨(R u121 Z1270 121),(R Z5498 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2425 u45 45),Z6896,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3500⟩,⟨⟨(R u80 Z689 80),(R Z4979 u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u126 Z1542 126),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2649 116),Z7220,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4234,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z5261 u102 102),Z917,Z917⟩,⟨Z1825,Z5804,Z1825,Z1825⟩,⟨(R u116 Z2911 116),Z7781,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4711,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R (R Z5418 u29 29) u93 93),Z1129,Z1129⟩,⟨(R (R Z2078 u100 100) u102 102),Z6798,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3333⟩,⟨⟨Z517,Z4894,Z517,Z517⟩,⟨Z1326,(R (R Z5517 u29 29) u93 93),Z1326,Z1326⟩,⟨(R u108 Z2497 108),(R Z6996 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3563⟩,⟨⟨(R u71 Z742 71),(R Z5003 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5624 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7265,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5309 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u46 Z1926 46),Z5850,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4779,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1169 71),Z5440,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2222 108),(R Z6840 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3380⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4934,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1375,(R (R (R Z5537 u29 29) u93 93) u102 102),Z1375,Z1375⟩,⟨(R u121 Z2548 121),Z7098,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨(R u80 Z800 80),Z5040,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1641,(R (R Z5657 u100 100) u102 102),Z1641,Z1641⟩,⟨(R Z2767 u125 125),(R Z7578 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3931 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5205,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R Z5721 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2837,(R Z7688 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4455,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,(R Z5341 u102 102),Z1062,Z1062⟩,⟨(R u71 Z2010 71),Z6722,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z443,(R (R Z4822 u29 29) u93 93),Z443,Z443⟩,⟨(R u84 Z1220 84),Z5478,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6877,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3437⟩,⟨⟨(R u109 Z629 109),(R Z4965 u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u84 Z1428 84),(R (R Z5574 u29 29) u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2633,Z7153,Z2633,Z2633⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4038,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5228 u29 29) u93 93),Z897,Z897⟩,⟨Z1789,(R (R Z5746 u102 102) u127 127),Z1789,Z1789⟩,⟨(R Z2876 u127 127),(R Z7742 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4610,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1107,(R Z5370 u102 102),Z1107,Z1107⟩,⟨Z2043,Z6755,Z2043,Z2043⟩,(R u126 Z3305 126)⟩,⟨⟨(R u106 Z484 106),(R Z4855 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1282 u93 93),(R Z5502 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u109 Z2429 109),Z6905,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3506⟩,⟨⟨(R Z703 u110 110),Z4985,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1553,(R Z5599 u102 102),Z1553,Z1553⟩,⟨Z2656,Z7233,Z2656,Z2656⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4269 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),Z5279,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5811,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2922 116),Z7798,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4744,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5424 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),Z6810,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3341⟩,⟨⟨Z525,(R Z4900 u127 127),Z525,Z525⟩,⟨(R Z1338 u122 122),(R (R (R (R Z5521 u29 29) u93 93) u100 100) u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2509 57),Z7017,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨(R u71 Z749 71),(R Z5009 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5635,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3822⟩⟩,⟨⟨⟨Z141,(R (R Z4387 u29 29) u93 93),Z141,Z141⟩,⟨(R u84 Z1007 84),(R Z5315 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u46 Z1935 46),Z5858,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4783 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1175 71),(R Z5449 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2232,(R Z6847 u28 28),Z2232,Z2232⟩,Z3386⟩,⟨⟨(R u80 Z578 80),(R Z4940 u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1381,(R (R (R (R Z5541 u29 29) u93 93) u102 102) u127 127),Z1381,Z1381⟩,⟨Z2560,(R Z7108 u28 28),Z2560,Z2560⟩,Z3642⟩,⟨⟨(R u80 Z805 80),Z5044,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1646 80),(R (R Z5661 u100 100) u102 102),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2800 126),(R Z7589 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3955,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5211 u102 102),Z859,Z859⟩,⟨Z1715,(R Z5733 u102 102),Z1715,Z1715⟩,⟨Z2849,(R Z7696 u28 28),Z2849,Z2849⟩⟩,⟨⟨Z270,(R Z4499 u100 100),Z270,Z270⟩,⟨(R Z1074 u93 93),Z5348,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2018 71),Z6731,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 (R u108 Z3114 108) 116)⟩,⟨⟨(R Z462 u42 42),Z4832,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1226 84),Z5489,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6888,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3445⟩,⟨⟨Z652,(R (R Z4970 u29 29) u93 93),Z652,Z652⟩,⟨Z1433,(R (R Z5578 u29 29) u93 93),Z1433,Z1433⟩,⟨(R Z2638 u52 52),Z7166,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R (R Z5232 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,(R Z5750 u102 102),Z1805,Z1805⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7749 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,Z5387,Z1119,Z1119⟩,⟨Z2049,Z6761,Z2049,Z2049⟩,Z3318⟩,⟨⟨Z496,Z4872,Z496,Z496⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5507 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2452 u127 127),Z6912,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3522⟩,⟨⟨(R u7 Z720 7),(R Z4990 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1562,(R Z5604 u102 102),Z1562,Z1562⟩,⟨Z2665,(R Z7248 u28 28),Z2665,Z2665⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4315 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R Z5284 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1894,Z5838,Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z7818,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4748,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R Z5428 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,Z3355⟩,⟨⟨Z540,Z4921,Z540,Z540⟩,⟨Z1355,(R (R (R Z5527 u29 29) u93 93) u100 100),Z1355,Z1355⟩,⟨(R u57 Z2521 57),Z7061,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3610⟩,⟨⟨(R u80 Z788 80),Z5024,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5642 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2748,(R Z7502 u28 28),Z2748,Z2748⟩,Z3826⟩⟩,⟨⟨⟨Z163,(R (R Z4400 u29 29) u93 93),Z163,Z163⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5327 u29 29) u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4799 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,(R (R Z5453 u100 100) u127 127),Z1196,Z1196⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6853,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3413⟩,⟨⟨(R u80 Z583 80),Z4947,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1388,(R (R Z5555 u29 29) u93 93),Z1388,Z1388⟩,⟨(R (R Z2585 u54 54) u58 58),Z7119,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R u80 Z809 80),Z5049,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1652 80),(R Z5691 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2813 126),(R Z7594 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5055 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R (R Z5704 u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2827,Z7613,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4415 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5334 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5871 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z418 65),(R Z4812 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R Z5460 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6860,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3424⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z4955 u102 102),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1393,(R (R Z5567 u29 29) u93 93),Z1393,Z1393⟩,⟨(R u116 Z2598 116),(R Z7132 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4002 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z5219,Z884,Z884⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5738 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2858,Z7715,Z2858,Z2858⟩⟩,⟨⟨(R Z296 u102 102),(R Z4527 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1082,(R Z5358 u100 100),Z1082,Z1082⟩,⟨Z2024,Z6740,Z2024,Z2024⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u106 Z476 106),(R (R Z4838 u100 100) u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1244 57),Z5494,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2411,Z6893,Z2411,Z2411⟩,Z3491⟩,⟨⟨(R u80 Z681 80),(R (R Z4976 u29 29) u93 93),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1443,(R (R (R Z5583 u29 29) u93 93) u127 127),Z1443,Z1443⟩,⟨(R u116 Z2645 116),Z7208,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4210 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z5251 u100 100),Z909,Z909⟩,⟨Z1817,Z5800,Z1817,Z1817⟩,⟨Z2908,Z7769,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z326 71),Z4686,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,(R Z5407 u127 127),Z1126,Z1126⟩,⟨Z2064,Z6795,Z2064,Z2064⟩,Z3325⟩,⟨⟨Z509,Z4890,Z509,Z509⟩,⟨Z1319,(R (R Z5514 u29 29) u93 93),Z1319,Z1319⟩,⟨(R u108 Z2486 108),(R Z6993 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3546⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4999 u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1584,Z5620,Z1584,Z1584⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7257,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4355,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5305,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u109 Z1914 109),(R Z5846 u127 127),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4775,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1163 71),Z5436,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2214 u44 44),Z6832,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3375⟩,⟨⟨Z546,Z4928,Z546,Z546⟩,⟨Z1368,(R (R (R Z5533 u29 29) u93 93) u102 102),Z1368,Z1368⟩,⟨(R u121 Z2542 121),Z7088,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R u80 Z797 80),Z5037,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u80 Z1638 80),(R Z5649 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2761,Z7541,Z2761,Z2761⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3895,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5197 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5718 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2833,(R Z7651 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4447,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1050,(R (R Z5338 u29 29) u93 93),Z1050,Z1050⟩,⟨(R u7 Z1996 7),Z6719,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z4817 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z5475,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6866,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3430⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4961,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1424,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1424,Z1424⟩,⟨Z2613,Z7140,Z2613,Z2613⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4022,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1773,(R (R Z5742 u102 102) u127 127),Z1773,Z1773⟩,⟨(R Z2873 u127 127),(R Z7738 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4542 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5364 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2036,Z6747,Z2036,Z2036⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u106 Z481 106),(R (R Z4848 u100 100) u127 127),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1271 121),Z5499,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2426,Z6898,Z2426,Z2426⟩,Z3501⟩,⟨⟨(R u80 Z690 80),(R Z4980 u102 102),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u126 Z1544 126),(R (R Z5587 u100 100) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2651,Z7227,Z2651,Z2651⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z5263 u102 102),Z932,Z932⟩,⟨Z1831,(R Z5806 u127 127),Z1831,Z1831⟩,⟨(R u116 Z2916 116),Z7782,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4734,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6799,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3335⟩,⟨⟨Z519,Z4895,Z519,Z519⟩,⟨Z1331,(R (R Z5518 u29 29) u93 93),Z1331,Z1331⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z7000 u28 28),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3564⟩,⟨⟨(R u71 Z745 71),(R Z5006 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5632,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2719,Z7267,Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4374 u29 29) u93 93) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z5310,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,(R Z5851 u127 127),Z1928,Z1928⟩,Z3018⟩,⟨⟨(R u71 Z366 71),Z4780,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5441,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2223 108),(R Z6841 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3382⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4936 u127 127),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1377,(R (R (R Z5538 u29 29) u93 93) u102 102),Z1377,Z1377⟩,⟨(R u121 Z2550 121),Z7100,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩,⟨⟨(R u80 Z801 80),(R Z5041 u127 127),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u80 Z1642 80),(R (R Z5658 u100 100) u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2769 u125 125),Z7579,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3939,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5207 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z5722 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2838,(R Z7689 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z247,Z4459,Z247,Z247⟩,⟨(R Z1070 u93 93),Z5343,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2012 71),Z6723,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z446,(R (R Z4823 u29 29) u93 93),Z446,Z446⟩,⟨(R u84 Z1221 84),Z5479,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6884,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3439⟩,⟨⟨(R u109 Z632 109),(R (R Z4966 u29 29) u93 93),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u84 Z1429 84),(R (R Z5575 u29 29) u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2634 u52 52),Z7155,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4042,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(R (R Z5229 u29 29) u93 93),Z899,Z899⟩,⟨Z1790,(R Z5747 u102 102),Z1790,Z1790⟩,⟨(R Z2877 u127 127),(R Z7743 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4614,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R (R Z5372 u102 102) u127 127),Z1108,Z1108⟩,⟨Z2044,Z6756,Z2044,Z2044⟩,(R u126 Z3306 126)⟩,⟨⟨(R u106 Z485 106),(R Z4856 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1288,Z5503,Z1288,Z1288⟩,⟨(R u109 Z2431 109),Z6906,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3517⟩,⟨⟨Z705,Z4986,Z705,Z705⟩,⟨Z1558,(R Z5601 u102 102),Z1558,Z1558⟩,⟨Z2657,(R Z7238 u28 28),Z2657,Z2657⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4272 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5280,Z943,Z943⟩,⟨(R (R Z1844 u44 44) u52 52),Z5814,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2923 116),Z7800,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z334,Z4745,Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5425 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z6811,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351⟩,⟨⟨Z529,Z4901,Z529,Z529⟩,⟨(R Z1339 u122 122),(R (R (R Z5523 u29 29) u93 93) u100 100),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2512 57),(R Z7043 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨(R u71 Z751 71),(R Z5010 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7357 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨Z156,(R (R Z4394 u29 29) u93 93),Z156,Z156⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5316 u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1937,Z5860,Z1937,Z1937⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4785 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5450 u100 100),Z1182,Z1182⟩,⟨Z2233,Z6848,Z2233,Z2233⟩,Z3388⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R Z4941 u102 102),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1384,(R (R Z5552 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2570,Z7111,Z2570,Z2570⟩,Z3644⟩,⟨⟨(R u80 Z806 80),(R Z5046 u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1649 80),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2803 126),(R Z7590 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3974,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5213,Z864,Z864⟩,⟨Z1724,(R Z5734 u102 102),Z1724,Z1724⟩,⟨Z2850,Z7698,Z2850,Z2850⟩⟩,⟨⟨Z287,(R (R Z4512 u100 100) u127 127),Z287,Z287⟩,⟨(R Z1075 u93 93),Z5349,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2019 71),Z6735,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R Z465 u42 42),Z4833,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1227 84),Z5490,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),Z6889,(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,Z3446⟩,⟨⟨Z657,(R (R Z4972 u29 29) u93 93),Z657,Z657⟩,⟨(R u84 Z1434 84),(R (R Z5579 u29 29) u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2640 116),Z7181,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R (R Z5233 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1813 u100 100),(R (R Z5751 u102 102) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7751 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4667,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,(R Z5389 u127 127),Z1121,Z1121⟩,⟨Z2052,(R Z6769 u28 28),Z2052,Z2052⟩,Z3319⟩,⟨⟨Z497,Z4883,Z497,Z497⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5508 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2454,(R Z6961 u28 28),Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u7 Z722 7),(R (R Z4991 u100 100) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1563,(R Z5605 u102 102),Z1563,Z1563⟩,⟨(R u116 Z2693 116),(R Z7249 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z5293,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1897 u45 45),Z5841,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2945 57),Z7820,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4769,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z5429 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,Z3357⟩,⟨⟨Z541,Z4922,Z541,Z541⟩,⟨Z1358,(R (R (R Z5528 u29 29) u93 93) u100 100),Z1358,Z1358⟩,⟨(R u57 Z2524 57),Z7083,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3611⟩,⟨⟨(R u80 Z790 80),Z5025,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1633,Z5643,Z1633,Z1633⟩,⟨Z2749,(R Z7522 u28 28),Z2749,Z2749⟩,Z3827⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4403 u29 29) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5328 u29 29) u93 93) u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1981 7),Z5866,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z398 1),Z4807,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R Z5455 u102 102),Z1197,Z1197⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6855,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3415⟩,⟨⟨(R u80 Z584 80),Z4949,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1389,(R (R Z5556 u29 29) u93 93),Z1389,Z1389⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7121,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R u80 Z810 80),(R Z5050 u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1654,(R Z5698 u100 100),Z1654,Z1654⟩,⟨(R u126 Z2816 126),(R Z7596 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5056 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),(R Z5705 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2828,Z7615,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4416 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5335 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),(R Z5872 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4813 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R Z5461 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6862,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3425⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z4957,(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1421,(R (R Z5568 u29 29) u93 93),Z1421,Z1421⟩,⟨(R u116 Z2599 116),(R Z7134 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4005 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),Z5220,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,(R Z5739 u102 102),Z1765,Z1765⟩,⟨Z2863,(R Z7733 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z297 u102 102),(R Z4532 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1088,(R Z5360 u100 100),Z1088,Z1088⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,Z3231⟩,⟨⟨Z478,(R Z4842 u100 100),Z478,Z478⟩,⟨(R u57 Z1245 57),Z5495,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2418,Z6894,Z2418,Z2418⟩,Z3495⟩,⟨⟨Z683,(R (R Z4977 u29 29) u93 93),Z683,Z683⟩,⟨(R u126 Z1539 126),(R (R Z5584 u29 29) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2646 116),(R Z7217 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4218,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R (R Z5257 u100 100) u127 127),Z910,Z910⟩,⟨Z1819,Z5802,Z1819,Z1819⟩,⟨(R u116 Z2909 116),Z7771,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4691 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1127,Z5409,Z1127,Z1127⟩,⟨Z2076,(R Z6796 u28 28),Z2076,Z2076⟩,Z3326⟩,⟨⟨Z514,Z4891,Z514,Z514⟩,⟨Z1320,(R (R Z5515 u29 29) u93 93),Z1320,Z1320⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z6994 u28 28),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3547⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5000 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1585,Z5621,Z1585,Z1585⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7258,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4356,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5306 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1920 u102 102),Z5848,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z363 71),Z4777,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2220 108),Z6834,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3376⟩,⟨⟨Z548,Z4931,Z548,Z548⟩,⟨Z1372,(R (R (R Z5535 u29 29) u93 93) u102 102),Z1372,Z1372⟩,⟨(R u121 Z2544 121),Z7090,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3617⟩,⟨⟨(R u80 Z798 80),Z5038,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1639,(R (R Z5654 u100 100) u102 102),Z1639,Z1639⟩,⟨Z2764,Z7547,Z2764,Z2764⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3915,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5201,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5719 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2834,Z7660,Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4449,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,(R (R (R Z5339 u29 29) u93 93) u127 127),Z1053,Z1053⟩,⟨(R u7 Z1997 7),Z6720,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071⟩,⟨⟨(R Z436 u105 105),(R (R Z4820 u29 29) u93 93),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u84 Z1215 84),Z5476,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6868,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3433⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4962,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1425 84),(R (R Z5572 u29 29) u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2629,Z7145,Z2629,Z2629⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5224 u29 29) u93 93) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1787,(R Z5743 u102 102),Z1787,Z1787⟩,⟨Z2874,(R Z7740 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z306 7),(R Z4547 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z5366 u102 102),Z1103,Z1103⟩,⟨Z2041,Z6751,Z2041,Z2041⟩,(R u126 Z3303 126)⟩,⟨⟨(R u106 Z482 106),(R Z4852 u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1276 121),Z5500,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2427 u45 45),Z6900,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3503⟩,⟨⟨(R u80 Z692 80),Z4982,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u126 Z1545 126),(R Z5591 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2652,(R Z7228 u28 28),Z2652,Z2652⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4259 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z5266 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5808,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2917 116),Z7790,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4735,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u100 100),Z6807,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3337⟩,⟨⟨Z522,(R Z4897 u127 127),Z522,Z522⟩,⟨(R Z1336 u122 122),(R (R Z5519 u29 29) u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z7009,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3566⟩,⟨⟨(R u71 Z746 71),(R Z5007 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5633,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2735,Z7273,Z2735,Z2735⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5312 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u46 Z1929 46),(R Z5852 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z367 71),Z4781,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5442 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2224 108),(R Z6843 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3384⟩,⟨⟨(R u80 Z573 80),Z4937,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1378,(R (R (R Z5539 u29 29) u93 93) u102 102),Z1378,Z1378⟩,⟨(R u121 Z2551 121),Z7102,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩,⟨⟨(R u80 Z803 80),Z5042,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1643,(R (R Z5659 u100 100) u102 102),Z1643,Z1643⟩,⟨(R Z2770 u125 125),Z7581,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3947,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5208 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1706 u105 105),(R (R Z5724 u102 102) u127 127),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2842,(R Z7690 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z268,(R (R Z4472 u100 100) u102 102),Z268,Z268⟩,⟨Z1072,Z5345,Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z6724,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z452,(R (R Z4824 u29 29) u93 93),Z452,Z452⟩,⟨Z1223,(R Z5480 u127 127),Z1223,Z1223⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6885,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3441⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4967 u29 29) u93 93) u100 100),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u84 Z1431 84),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2635 u52 52),Z7158,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3690⟩⟩,⟨⟨⟨Z35,Z4060,Z35,Z35⟩,⟨(R u84 Z901 84),(R (R Z5230 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R Z5748 u102 102),Z1791,Z1791⟩,⟨Z2878,(R Z7745 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4654,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,Z5384,Z1112,Z1112⟩,⟨Z2047,Z6757,Z2047,Z2047⟩,(R Z3315 u127 127)⟩,⟨⟨(R u106 Z486 106),Z4869,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1296,(R Z5505 u127 127),Z1296,Z1296⟩,⟨(R u109 Z2438 109),(R Z6907 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3519⟩,⟨⟨(R u7 Z716 7),Z4987,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,(R Z5602 u102 102),Z1559,Z1559⟩,⟨Z2658,Z7241,Z2658,Z2658⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4278,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z5281,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5815 u127 127),Z1871,Z1871⟩,⟨Z2928,Z7802,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z335 7),Z4746,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5426 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6813,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3352⟩,⟨⟨Z535,(R Z4902 u127 127),Z535,Z535⟩,⟨(R Z1340 u122 122),(R (R (R Z5525 u29 29) u93 93) u100 100),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2515 57),Z7046,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3579⟩,⟨⟨(R u80 Z785 80),(R (R Z5011 u102 102) u127 127),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5639,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7370,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩⟩,⟨⟨⟨Z159,(R (R Z4396 u29 29) u93 93),Z159,Z159⟩,⟨(R u84 Z1010 84),Z5324,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u46 Z1939 46),(R Z5861 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z3029 57)⟩,⟨⟨Z387,Z4790,Z387,Z387⟩,⟨Z1186,(R Z5451 u100 100),Z1186,Z1186⟩,⟨Z2234,Z6849,Z2234,Z2234⟩,Z3390⟩,⟨⟨(R u108 Z581 108),Z4943,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1385,(R (R Z5553 u29 29) u93 93),Z1385,Z1385⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7113,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3645⟩,⟨⟨(R u80 Z807 80),Z5047,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1650,(R Z5674 u100 100),Z1650,Z1650⟩,⟨(R u126 Z2807 126),(R Z7591 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z5215,Z873,Z873⟩,⟨(R Z1734 u42 42),(R Z5735 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2851,Z7705,Z2851,Z2851⟩⟩,⟨⟨Z290,(R Z4518 u102 102),Z290,Z290⟩,⟨Z1076,(R Z5351 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z6737,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u106 Z470 106),Z4834,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1232,Z5491,Z1232,Z1232⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,Z3447⟩,⟨⟨(R u46 Z670 46),(R (R Z4973 u29 29) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1435 84),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2642 116),Z7203,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4197 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1814 u100 100),(R (R Z5752 u102 102) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7753 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4670 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,Z5400,Z1123,Z1123⟩,⟨Z2053,Z6771,Z2053,Z2053⟩,Z3320⟩,⟨⟨Z499,Z4884,Z499,Z499⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5509 u29 29) u93 93) u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2456 46),(R Z6972 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3528⟩,⟨⟨(R u7 Z723 7),(R Z4995 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1571,(R Z5606 u102 102),Z1571,Z1571⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7250 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4345,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z5296,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u109 Z1908 109),(R Z5842 u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2946 57),Z7824,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4770 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u44 44),(R Z6829 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3359⟩,⟨⟨Z543,(R (R Z4923 u29 29) u93 93),Z543,Z543⟩,⟨Z1361,(R (R (R Z5529 u29 29) u93 93) u100 100),Z1361,Z1361⟩,⟨(R u121 Z2535 121),Z7084,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3612⟩,⟨⟨(R u80 Z794 80),Z5026,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1634,Z5645,Z1634,Z1634⟩,⟨Z2755,(R Z7526 u28 28),Z2755,Z2755⟩,Z3828⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4407 u29 29) u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5329 u29 29) u93 93) u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1984 7),(R Z5867 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z401 1),Z4808,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1198,(R Z5457 u102 102),Z1198,Z1198⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6856,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3417⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4951 u127 127),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1390,(R (R Z5557 u29 29) u93 93),Z1390,Z1390⟩,⟨(R u116 Z2589 116),Z7123,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3653⟩,⟨⟨Z811,Z5051,Z811,Z811⟩,⟨Z1659,(R Z5699 u100 100),Z1659,Z1659⟩,⟨(R Z2821 u102 102),Z7598,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z5194 u29 29) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),(R (R Z5706 u100 100) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2830,(R Z7633 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z5336 u29 29) u93 93),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R Z5462 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6863,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3427⟩,⟨⟨(R Z620 u29 29),Z4959,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1422 84),(R (R Z5569 u29 29) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u116 Z2602 116),(R Z7136 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4006 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z5221 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1767,(R Z5740 u102 102),Z1767,Z1767⟩,⟨Z2864,(R Z7734 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z298 u102 102),(R Z4539 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5361 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2031,Z6743,Z2031,Z2031⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u106 Z479 106),(R Z4845 u100 100),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1265 121),Z5496,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2423 u45 45),Z6895,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3498⟩,⟨⟨Z684,(R (R (R Z4978 u29 29) u93 93) u127 127),Z684,Z684⟩,⟨(R u126 Z1541 126),(R (R (R Z5585 u29 29) u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2647 116),Z7218,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4230,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,(R Z5259 u102 102),Z915,Z915⟩,⟨Z1822,Z5803,Z1822,Z1822⟩,⟨(R u116 Z2910 116),Z7777,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4698,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,(R Z5411 u127 127),Z1128,Z1128⟩,⟨(R (R Z2077 u100 100) u102 102),Z6797,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z3328⟩,⟨⟨Z515,(R Z4893 u127 127),Z515,Z515⟩,⟨Z1322,(R (R Z5516 u29 29) u93 93),Z1322,Z1322⟩,⟨(R u80 Z2489 80),(R Z6995 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3550⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5001 u100 100) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1600 u93 93),Z5622,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7259,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4358,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z5308,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1925,(R Z5849 u127 127),Z1925,Z1925⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z364 71),Z4778,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5439,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2221 108),(R Z6839 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3378⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4932,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1373,(R (R (R Z5536 u29 29) u93 93) u102 102),Z1373,Z1373⟩,⟨(R u121 Z2547 121),(R Z7097 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩,⟨⟨(R u80 Z799 80),Z5039,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u80 Z1640 80),(R (R Z5656 u100 100) u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2766 u125 125),(R Z7568 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3927 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5203,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5720 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,Z7668,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4453,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R Z5340 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R Z6721 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z440,(R (R Z4821 u29 29) u93 93),Z440,Z440⟩,⟨(R u84 Z1219 84),Z5477,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6875,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3434⟩,⟨⟨Z626,Z4963,Z626,Z626⟩,⟨Z1426,(R (R Z5573 u29 29) u93 93),Z1426,Z1426⟩,⟨Z2632,Z7147,Z2632,Z2632⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R (R Z5226 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1788,(R Z5744 u102 102),Z1788,Z1788⟩,⟨(R Z2875 u127 127),(R Z7741 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4548 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5368 u102 102),Z1105,Z1105⟩,⟨Z2042,(R Z6754 u28 28),Z2042,Z2042⟩,(R u126 Z3304 126)⟩,⟨⟨Z483,(R Z4854 u102 102),Z483,Z483⟩,⟨(R u121 Z1277 121),Z5501,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2428 109),Z6903,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3505⟩,⟨⟨Z695,Z4984,Z695,Z695⟩,⟨(R u126 Z1546 126),(R Z5596 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2655,Z7229,Z2655,Z2655⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4265 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R Z5267 u102 102) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5810 u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2921 116),Z7797,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4740 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5422 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6808 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3339⟩,⟨⟨Z523,Z4898,Z523,Z523⟩,⟨(R Z1337 u122 122),(R (R (R Z5520 u29 29) u93 93) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2507,Z7011,Z2507,Z2507⟩,Z3568⟩,⟨⟨(R u71 Z748 71),(R Z5008 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u127 127),Z5634,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7275,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4379 u29 29) u93 93) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5313 u29 29) u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1931,Z5857,Z1931,Z1931⟩,(R u57 Z3020 57)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4782,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1174 71),(R (R Z5443 u100 100) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2225 108),(R Z6845 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3385⟩,⟨⟨(R u80 Z577 80),(R (R Z4938 u29 29) u93 93),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1379,(R (R (R Z5540 u29 29) u93 93) u102 102),Z1379,Z1379⟩,⟨Z2556,Z7107,Z2556,Z2556⟩,Z3641⟩,⟨⟨(R u80 Z804 80),Z5043,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1644 80),(R (R Z5660 u100 100) u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2771 u125 125),(R Z7588 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3951,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5209,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5732 u102 102),Z1712,Z1712⟩,⟨Z2848,(R Z7692 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z269,(R Z4486 u100 100),Z269,Z269⟩,⟨(R Z1073 u93 93),Z5347,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2016 71),Z6726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨Z454,(R (R (R Z4825 u29 29) u93 93) u127 127),Z454,Z454⟩,⟨(R u84 Z1225 84),Z5488,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6887,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3443⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4968 u29 29) u93 93) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1432,(R (R Z5577 u29 29) u93 93),Z1432,Z1432⟩,⟨(R Z2637 u52 52),Z7164,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4078 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R (R Z5231 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1802,(R (R Z5749 u102 102) u127 127),Z1802,Z1802⟩,⟨Z2888,(R Z7747 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z319 71),Z4662,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,Z5385,Z1118,Z1118⟩,⟨Z2048,Z6759,Z2048,Z2048⟩,Z3317⟩,⟨⟨Z487,Z4870,Z487,Z487⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5506,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2440 109),Z6910,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3521⟩,⟨⟨(R u7 Z719 7),Z4988,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,(R Z5603 u102 102),Z1560,Z1560⟩,⟨Z2659,Z7243,Z2659,Z2659⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4306,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z5282,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1893 u45 45),(R Z5816 u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2939 57),Z7809,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4747,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5427 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z6818,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3353⟩,⟨⟨Z538,(R Z4903 u127 127),Z538,Z538⟩,⟨Z1341,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1341,Z1341⟩,⟨(R u57 Z2518 57),Z7048,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3608⟩,⟨⟨(R u80 Z787 80),Z5023,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5640,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2746,(R Z7491 u28 28),Z2746,Z2746⟩,Z3825⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4399 u29 29) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5326 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1947 u54 54),(R Z5862 u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z389 1),Z4796,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R Z5452 u100 100),Z1191,Z1191⟩,⟨(R Z2241 u105 105),Z6851,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3412⟩,⟨⟨(R u108 Z582 108),Z4945,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1386,(R (R Z5554 u29 29) u93 93),Z1386,Z1386⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7118 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3647⟩,⟨⟨(R u80 Z808 80),Z5048,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u80 Z1651 80),(R Z5687 u100 100),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2809 126),(R Z7592 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,Z5216,Z881,Z881⟩,⟨(R u106 Z1746 106),(R Z5736 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2854,Z7707,Z2854,Z2854⟩⟩,⟨⟨Z294,(R Z4525 u102 102),Z294,Z294⟩,⟨Z1077,(R (R Z5352 u100 100) u102 102),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z6738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z472,Z4835,Z472,Z472⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨Z2407,(R Z6891 u28 28),Z2407,Z2407⟩,Z3449⟩,⟨⟨(R u80 Z679 80),(R (R Z4974 u29 29) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u84 Z1437 84),(R (R Z5581 u29 29) u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2643 116),Z7204,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4198 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z5244,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1815 u100 100),Z5796,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7754 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4679,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,(R Z5402 u127 127),Z1124,Z1124⟩,⟨Z2054,Z6772,Z2054,Z2054⟩,Z3321⟩,⟨⟨Z500,Z4886,Z500,Z500⟩,⟨Z1315,(R (R (R Z5510 u29 29) u93 93) u102 102),Z1315,Z1315⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6982 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3530⟩,⟨⟨(R u7 Z725 7),(R Z4997 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1574 u29 29),(R (R Z5607 u102 102) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7252 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3780⟩⟩,⟨⟨⟨Z88,Z4347,Z88,Z88⟩,⟨Z969,(R Z5302 u127 127),Z969,Z969⟩,⟨Z1909,Z5843,Z1909,Z1909⟩,⟨(R u57 Z2947 57),Z7826,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4772 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5432 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),Z6830,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3372⟩,⟨⟨Z544,(R Z4925 u100 100),Z544,Z544⟩,⟨(R Z1364 u28 28),(R (R (R Z5530 u29 29) u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2538 121),(R Z7085 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨(R u80 Z795 80),(R Z5028 u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u80 Z1635 80),(R Z5646 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2757,Z7532,Z2757,Z2757⟩,Z3829⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4411 u29 29) u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5331 u29 29) u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1986 7),(R Z5868 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z402 1),Z4809,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1202,(R Z5458 u102 102),Z1202,Z1202⟩,⟨(R u108 Z2274 108),Z6857,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3418⟩,⟨⟨(R u108 Z587 108),(R (R Z4952 u29 29) u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1391,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1391,Z1391⟩,⟨(R u116 Z2590 116),(R Z7128 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3654⟩,⟨⟨(R u1 Z814 1),Z5052,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5701 u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z7605,Z2825,Z2825⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30201 ok30201)
