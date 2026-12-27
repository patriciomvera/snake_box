import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s18980 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 13959651408) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1053944578930204834) (lf 107763145932836) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 123159933780124) (lf 3457387)) (node (node (lf 10805715081) (lf 7674638242969750470664) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276715) (lf 8560226106682844512324) (lf 105015911276715) (lf 105015911276715)) (lf 135805324288199) (lf 9371981900930087698456)) (node (node (lf 50031738724379) (lf 936849886958714892) (lf 50031738724379) (lf 50031738724379)) (lf 1026937276495052932) (lf 1076488969238724782) (lf 9150638997438796218412)) (node (node (lf 123708011454609) (lf 7674566193072293806102) (lf 123708011454609) (lf 123708011454609)) (lf 16040714443) (lf 3260685) (lf 8412724209487914467392))) (node (node (node (lf 11074084997) (lf 5682263782215928414216) (lf 11074084997) (lf 11074084997)) (node (lf 96768634421388) (lf 108862791794726) (lf 96768634421388) (lf 96768634421388)) (lf 193520556818512) (lf 3416479)) (node (node (lf 14161207443) (lf 7674737322161552801800) (lf 14161207443) (lf 14161207443)) (lf 140200551866543) (lf 8121032807) (lf 105563585773596)) (node (node (lf 1279038238836817932) (lf 7305604288900155785236) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 57729796874311) (lf 2023603) (lf 128656283091016)) (node (node (lf 15235113123) (lf 127553416003606) (lf 15235113123) (lf 15235113123)) (lf 1728595) (lf 3244321) (lf 126457259802696))) (node (node (node (lf 109960827576452) (lf 84671522357256) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 7674728336952530599984) (lf 16040452263) (lf 16040452263)) (lf 15772475619) (lf 9371648634557661675544)) (node (node (lf 954848893111279762) (lf 7305577262904345001996) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115624272032) (lf 61030076604459) (lf 128653330300956)) (node (node (lf 4228112411) (lf 7231862348601457147924) (lf 4228112411) (lf 4228112411)) (lf 1044949476249747652) (lf 206716307161192) (lf 1835104)) (node (node (lf 11678310562) (lf 7674593220167616217120) (lf 11678310562) (lf 11678310562)) (lf 117112082825364) (lf 3350935) (lf 8634085152666482901082))) (node (node (node (lf 1433759) (lf 90169080578056) (lf 1433759) (lf 1433759)) (node (lf 102266595197074) (lf 13960151120) (lf 102266595197074) (lf 102266595197074)) (lf 127558718603460) (lf 109961363914776)) (node (node (lf 18143619751945) (lf 6125039685380314759180) (lf 18143619751945) (lf 18143619751945)) (lf 5704818755) (lf 7315693613) (lf 109962706092076)) (node (node (lf 53328528777241) (lf 8560081965106489327636) (lf 53328528777241) (lf 53328528777241)) (lf 7315529803) (lf 14093884496544902398014) (lf 109963645616186)) (node (node (lf 1333122667527831560) (lf 114359947362336) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 12765696389844702937114) (lf 3440987) (lf 9150639026026098540640)))) (node (node (node (node (lf 1335443) (lf 5903588682303826657288) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 828759099599880230) (lf 26941055131661) (lf 26941055131661)) (lf 15101321423) (lf 3482023)) (node (node (lf 14027071633) (lf 882806691161735176) (lf 14027071633) (lf 14027071633)) (node (lf 104466155454634) (lf 114362497499206) (lf 104466155454634) (lf 104466155454634)) (lf 135805726941351) (lf 7822194192156302082076)) (node (node (lf 120409073885339) (lf 107761535320076) (lf 120409073885339) (lf 120409073885339)) (lf 113812943986883) (lf 1007735) (lf 123157785346106)) (node (node (lf 8265006124671624773776) (lf 7010501420816051503126) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1712209) (lf 3244303) (lf 126456722931776))) (node (node (node (lf 13221601413) (lf 6493920521460625080328) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 114360350015526) (lf 3154468903) (lf 3154468903)) (lf 15101321425) (lf 3539325)) (node (node (lf 1220629) (lf 7674755336560062316552) (lf 1220629) (lf 1220629)) (lf 1144019871287689374) (lf 8121032777) (lf 8486457122796149047324)) (node (node (lf 10537361557) (lf 6051252713483388846100) (lf 10537361557) (lf 10537361557)) (lf 44535120437257) (lf 135255098540210) (lf 125358553464916)) (node (node (lf 368677) (lf 7231844337501482516506) (lf 368677) (lf 368677)) (lf 14698586323) (lf 3309867) (lf 8412697198885266473044))) (node (node (node (lf 9887652997286160605188) (lf 828750301493461000) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362477613) (lf 114361021104176) (lf 4362477613) (lf 4362477613)) (lf 15772442787) (lf 8486276976612030644248)) (node (node (lf 1252017190694215698) (lf 6051207673089068548108) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 13356277955) (lf 109412288167125515646877738) (lf 105564659515436)) (node (node (lf 10805829783) (lf 8781388850795878055956) (lf 10805829783) (lf 10805829783)) (lf 1044949476249747592) (lf 136905775456441) (lf 1867876)) (node (node (lf 126455515504802) (lf 8560081971703559094304) (lf 126455515504802) (lf 126455515504802)) (lf 14966907031) (lf 3547567) (lf 9150612001129799385178))) (node (node (node (lf 1187857) (lf 828753600028393480) (lf 1187857) (lf 1187857)) (node (lf 20669825044) (lf 1071984267011932264) (lf 20669825044) (lf 20669825044)) (lf 127558718357668) (lf 116558433779736)) (node (node (lf 101715631349911) (lf 7674566187574735667212) (lf 101715631349911) (lf 101715631349911)) (lf 5704818693) (lf 69826438291535) (lf 8634031084182186917932)) (node (node (lf 87046200935750735069642768) (lf 7453367392674450538516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1495254455284219972) (lf 140204243271870) (lf 9150566947541339553850)) (node (node (lf 10994520702001000833058) (lf 6494001601647080685604) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14698504347) (lf 3408225) (lf 9150639028225121796196)))) (node (node (node (node (lf 1089541) (lf 6493884492663606050824) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1044936279760633894) (lf 97318390292645) (lf 97318390292645)) (lf 140202833862815) (lf 3424633)) (node (node (lf 1543675923) (lf 7305766411889671651336) (lf 1543675923) (lf 1543675923)) (node (lf 855786745484361882) (lf 114362765934666) (lf 855786745484361882) (lf 855786745484361882)) (lf 9076843046387410583718) (lf 105563585773596)) (node (node (lf 981886983952629915) (lf 114358605185036) (lf 981886983952629915) (lf 981886983952629915)) (lf 13893165251) (lf 1007715) (lf 136351925076026)) (node (node (lf 11208532131) (lf 96767089967126) (lf 11208532131) (lf 11208532131)) (lf 6510223433) (lf 3277079) (lf 116561655005256))) (node (node (node (lf 7231862348606289805445) (lf 7305577260705321746440) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 96768432144426) (lf 11879702699) (lf 11879702699)) (lf 123709957996704) (lf 3539327)) (node (node (lf 5704491029) (lf 8560226073697495678984) (lf 5704491029) (lf 5704491029)) (lf 35738356162593) (lf 136904835899593) (lf 8412697168098940895260)) (node (node (lf 10537312397) (lf 7305631310497920057364) (lf 10537312397) (lf 10537312397)) (lf 128106595147973) (lf 8523800679) (lf 139652204838996)) (node (node (lf 125905692565667) (lf 90170288537626) (lf 125905692565667) (lf 125905692565667)) (lf 1728707) (lf 3391797) (lf 123159530176596))) (node (node (node (lf 774704907479523460) (lf 87970057289736) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105564995961004) (lf 909834889216999492) (lf 105564995961004) (lf 105564995961004)) (lf 13134568226422340206628) (lf 119856968712216)) (node (node (lf 10268893331) (lf 6051225687487578062860) (lf 10268893331) (lf 10268893331)) (lf 13624729795) (lf 130857656139978) (lf 125355869110316)) (node (node (lf 12819095707) (lf 7674593213570546450452) (lf 12819095707) (lf 12819095707)) (lf 129206509461699) (lf 1007723) (lf 1884262)) (node (node (lf 3288653833) (lf 7674701306558673305632) (lf 3288653833) (lf 3288653833)) (lf 135254830104726) (lf 3375445) (lf 9150639022727563657306))) (node (node (node (lf 2214731785) (lf 7674593206973476683784) (lf 2214731785) (lf 2214731785)) (node (lf 16644513944) (lf 114361960628286) (lf 16644513944) (lf 16644513944)) (lf 57731273252903) (lf 8412724187497681911832)) (node (node (lf 101715094446217) (lf 6494001588452941152268) (lf 101715094446217) (lf 101715094446217)) (lf 125908377215173) (lf 131407411994831) (lf 8412724198492798189612)) (node (node (lf 123705863954585) (lf 108861583835156) (lf 123705863954585) (lf 123705863954585)) (lf 7449747535) (lf 3227907) (lf 126456320278586)) (node (node (lf 102815948431523) (lf 8781397866791225835556) (lf 102815948431523) (lf 102815948431523)) (lf 120410684874907) (lf 3391845) (lf 128658296356966)))) (node (node (node (node (lf 2483134469) (lf 7674476113383164837896) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470564) (lf 7674728331454972461094) (lf 96768634470564) (lf 96768634470564)) (lf 17114587295) (lf 3187075)) (node (node (lf 12013707411) (lf 7674728314962298044424) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405471) (lf 127558247841886) (lf 106115691405471) (lf 106115691405471)) (lf 66527500755045) (lf 1277980)) (node (node (lf 18143888236557) (lf 6051225691885624573972) (lf 18143888236557) (lf 18143888236557)) (lf 1646665) (lf 811059) (lf 136352327729216)) (node (node (lf 11476983971) (lf 107762206408726) (lf 11476983971) (lf 11476983971)) (lf 114912791167120) (lf 3440925) (lf 8486529204579442917448))) (node (node (node (lf 110511187370117) (lf 8559955857719852957704) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452199) (lf 891813893100847152) (lf 11745452199) (lf 11745452199)) (lf 15504023779) (lf 8412417942723020161048)) (node (node (lf 86321931657349) (lf 6051198665889813790732) (lf 86321931657349) (lf 86321931657349)) (lf 106115691389089) (lf 1117020816129425608) (lf 125354795368476)) (node (node (lf 2214846487) (lf 6125057704176870785044) (lf 2214846487) (lf 2214846487)) (lf 128107132035269) (lf 17114783975) (lf 128657491050586)) (node (node (lf 1026915284114751620) (lf 828752502127362080) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1531270608053633044) (lf 3522869) (lf 126458065109076))) (node (node (node (lf 1216014783430770704) (lf 6493992579054663139336) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1466419) (lf 13289062470) (lf 1466419) (lf 1466419)) (lf 128108474425541) (lf 8412580072309605793816)) (node (node (lf 1253401) (lf 7305604284502109274124) (lf 1253401) (lf 1253401)) (lf 15235375299) (lf 7315742821) (lf 7822284272944942678060)) (node (node (lf 14966841503) (lf 6494019607249497178132) (lf 14966841503) (lf 14966841503)) (lf 128657491869899) (lf 25502367852) (lf 136355146301546)) (node (node (lf 7046832165) (lf 8191237162221244547104) (lf 7046832165) (lf 7046832165)) (lf 1794139) (lf 3490133) (lf 125359358771296))) (node (node (node (lf 9731940489) (lf 6494019600652427411464) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 8191246189211708604484) (lf 34638576050203) (lf 34638576050203)) (lf 128108608643271) (lf 125354526933016)) (node (node (lf 828746454143238280) (lf 96766418878476) (lf 828746454143238280) (lf 828746454143238280)) (lf 1026937276696404162) (lf 140203773452495) (lf 8634103141776224976940)) (node (node (lf 123708011454621) (lf 122055723565076) (lf 123708011454621) (lf 123708011454621)) (lf 14966989007) (lf 3383707) (lf 109964048269376)) (node (node (lf 129205167022243) (lf 96768029491236) (lf 129205167022243) (lf 129205167022243)) (lf 1794205) (lf 3539301) (lf 136355146301546))))) (node (node (node (node (node (lf 1204357) (lf 15570264168) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422562) (lf 108862657576996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1826911) (lf 3285391)) (node (node (lf 11879456905) (lf 96766150443016) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276699) (lf 8781695121958818873412) (lf 105015911276699) (lf 105015911276699)) (lf 128108608413863) (lf 9150638986443679940632)) (node (node (lf 10404224882845128286226) (lf 12349177868) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1026937276696404100) (lf 1144045712696787118) (lf 136350985551916)) (node (node (lf 7084274890716363292816) (lf 87970996813846) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 14966972615) (lf 3293453) (lf 123158187999296))) (node (node (node (lf 13221568645) (lf 5903624711100845686792) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 111061815083046) (lf 3288719403) (lf 3288719403)) (lf 193520556818464) (lf 3441021)) (node (node (lf 12013756563) (lf 108860778528776) (lf 12013756563) (lf 12013756563)) (lf 140200551866527) (lf 7047274569) (lf 9150449837458353291292)) (node (node (lf 1279039888305586188) (lf 7674539170375017906196) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 44535120453641) (lf 1859795) (lf 1638472)) (node (node (lf 8338730055520019054755) (lf 6051252716781923729434) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107603027) (lf 3277089) (lf 128656283091016))) (node (node (node (lf 109961364447364) (lf 8191047997842755108872) (lf 109961364447364) (lf 109961364447364)) (node (lf 16040583343) (lf 107763951239216) (lf 16040583343) (lf 16040583343)) (lf 15504007363) (lf 7822194189957278826520)) (node (node (lf 954846693886673028) (lf 7453151215494289850380) (lf 954846693886673028) (lf 954846693886673028)) (lf 106115624206496) (lf 109412288176133265261609034) (lf 136349911810076)) (node (node (lf 6375596059) (lf 7305649324896429572116) (lf 6375596059) (lf 6375596059)) (lf 936859236700815496) (lf 206716307161192) (lf 139653010145376)) (node (node (lf 126455515504802) (lf 91270202834976) (lf 126455515504802) (lf 126455515504802)) (lf 14967005383) (lf 3408193) (lf 9150593986731289870426))) (node (node (node (lf 1695903) (lf 8560027915313891016712) (lf 1695903) (lf 1695903)) (node (lf 20669939748) (lf 1044949475108126800) (lf 20669939748) (lf 20669939748)) (lf 127558718603428) (lf 8412670144302153367576)) (node (node (lf 88520954929301) (lf 828750301761896460) (lf 88520954929301) (lf 88520954929301)) (lf 5704851525) (lf 892973) (lf 8043735273822407524396)) (node (node (lf 53330676293661) (lf 12349243412) (lf 53330676293661) (lf 53330676293661)) (lf 5436432397) (lf 140204310388927) (lf 116560715481146)) (node (node (lf 1400875) (lf 127554087092256) (lf 1400875) (lf 1400875)) (lf 12765696388194831515674) (lf 3473755) (lf 136354475212896)))) (node (node (node (node (lf 1597587) (lf 6051162634893771505672) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 96768163708966) (lf 24741897609229) (lf 24741897609229)) (lf 17114603743) (lf 3252619)) (node (node (lf 14027202705) (lf 936849886690279432) (lf 14027202705) (lf 14027202705)) (node (lf 104466155454618) (lf 8191291226307494019142) (lf 104466155454618) (lf 104466155454618)) (lf 9076870068535266394310) (lf 8412490002516081475612)) (node (node (lf 120409073868947) (lf 8191237151226128269324) (lf 120409073868947) (lf 120409073868947)) (lf 13490512067) (lf 974947) (lf 125356808634426)) (node (node (lf 8265006124671490523280) (lf 7305649325995941199894) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 5436465225) (lf 3293455) (lf 136352327729216))) (node (node (node (lf 11074183301) (lf 828743704423596040) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 8560226090190170095654) (lf 7449468971) (lf 7449468971)) (lf 15101321377) (lf 3359103)) (node (node (lf 5704425491) (lf 111059801817096) (lf 5704425491) (lf 5704425491)) (lf 1144019871287591070) (lf 136904835916005) (lf 8634031075386093895708)) (node (node (lf 10537361549) (lf 6125039689778361270292) (lf 10537361549) (lf 10537361549)) (lf 57729259970569) (lf 2023543) (lf 126458065109076)) (node (node (lf 6778363941) (lf 7305631313796454940698) (lf 6778363941) (lf 6778363941)) (lf 14295916739) (lf 3326251) (lf 8634058127770183745620))) (node (node (node (lf 95117487743109) (lf 7231844327605877866504) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 8781695110963702595632) (lf 3288702993) (lf 3288702993)) (lf 8634112179769926238370) (lf 94568200896536)) (node (node (lf 1252017190694215698) (lf 6272568601973985820684) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 13624713411) (lf 131407411962059) (lf 109962706092076)) (node (node (lf 12819112095) (lf 6494001592850987663380) (lf 12819112095) (lf 12819112095)) (lf 1044949476249731208) (lf 16712122600) (lf 136354743648356)) (node (node (lf 3288653861) (lf 909828290536620064) (lf 3288653861) (lf 3288653861)) (lf 16577519767) (lf 3375437) (lf 9371972930014716657754))) (node (node (node (lf 1140957193) (lf 7010510420318724866056) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184537) (lf 107764890763326) (lf 136902151184537) (lf 136902151184537)) (lf 1892455) (lf 9371900836136794882072)) (node (node (lf 101715094462601) (lf 87970325725196) (lf 101715094462601) (lf 101715094462601)) (lf 117111478853827) (lf 69826438291503) (lf 116559775957036)) (node (node (lf 87046201075363972919787536) (lf 7674728321559367811092) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1695823) (lf 140204243140798) (lf 123157785346106)) (node (node (lf 10994736874783114616866) (lf 828753601907441700) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 122610245066955) (lf 3440993) (lf 9371999957110039068772)))) (node (node (node (node (lf 872488965) (lf 7231754255613330292744) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 1071957877524906022) (lf 97318390292621) (lf 97318390292621)) (lf 17114587355) (lf 3449251)) (node (node (lf 1812127763) (lf 104462731952136) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 8781695125257353756746) (lf 1564735) (lf 1564735)) (lf 9076870068535266164902) (lf 123155772080156)) (node (node (lf 981886983952621714) (lf 127552744914956) (lf 981886983952621714) (lf 981886983952621714)) (lf 15503777987) (lf 1007699) (lf 116561118134336)) (node (node (lf 11476967587) (lf 12349259798) (lf 11476967587) (lf 11476967587)) (lf 123709085573321) (lf 3162395) (lf 8412697192288196706376))) (node (node (node (lf 1122313) (lf 7674512142180183867400) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1044936280029069354) (lf 11879702695) (lf 11879702695)) (lf 6913040483) (lf 6346382606463792283672)) (node (node (lf 5704425477) (lf 127552476479496) (lf 5704425477) (lf 5704425477)) (lf 175926223028272) (lf 1117020816129425608) (lf 8412724189696705167388)) (node (node (lf 720662262378037388) (lf 7674566191972782178324) (lf 720662262378037388) (lf 720662262378037388)) (lf 110514274869385) (lf 17114800375) (lf 123159932829786)) (node (node (lf 125905692565637) (lf 8191237158922709663770) (lf 125905692565637) (lf 125905692565637)) (lf 1728659) (lf 3424565) (lf 9150593983432754987092))) (node (node (node (lf 85771571798148) (lf 8560009900915381501960) (lf 85771571798148) (lf 85771571798148)) (node (lf 97318457409680) (lf 936856486981271620) (lf 97318457409680) (lf 97318457409680)) (lf 13134550210374361710628) (lf 125354526933016)) (node (node (lf 10671562903) (lf 6125012663782550487052) (lf 10671562903) (lf 10671562903)) (lf 14161600707) (lf 130857656139946) (lf 1409068)) (node (node (lf 14966579355) (lf 91269397528596) (lf 14966579355) (lf 14966579355)) (lf 129207314768067) (lf 1007707) (lf 136354877866086)) (node (node (lf 7046832167) (lf 7305793446681575456800) (lf 7046832167) (lf 7046832167)) (lf 135254024700054) (lf 3391829) (lf 9371999951612480929882))) (node (node (node (lf 3288473609) (lf 91268592222216) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261784) (lf 130854635290686) (lf 136352328261784) (lf 136352328261784)) (lf 61029808136231) (lf 123155503644696)) (node (node (lf 101715631349897) (lf 91268860657676) (lf 101715631349897) (lf 101715631349897)) (lf 117111478853765) (lf 131407411994799) (lf 8634085127377715462188)) (node (node (lf 123708011454623) (lf 7674755343157132083220) (lf 123708011454623) (lf 123708011454623)) (lf 7449731147) (lf 3252619) (lf 9150639005135377612858)) (node (node (lf 129204227498147) (lf 93469494558756) (lf 129204227498147) (lf 129204227498147)) (lf 999919527894007962) (lf 3424613) (lf 9371999958209550696550)))) (node (node (node (node (lf 4630683653) (lf 76974940848136) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 107763280150566) (lf 792728653582860428) (lf 792728653582860428)) (lf 9371954918371161129118) (lf 3219847)) (node (node (lf 14161191059) (lf 107761266884616) (lf 14161191059) (lf 14161191059)) (lf 140200686117051) (lf 57731273498697) (lf 139648446742556)) (node (node (lf 15944730714125) (lf 6125012668180596998164) (lf 15944730714125) (lf 15944730714125)) (lf 44535120453701) (lf 679987) (lf 119860189937736)) (node (node (lf 12013854883) (lf 108861718052886) (lf 12013854883) (lf 12013854883)) (lf 123159329751184) (lf 3490077) (lf 8634103157169387765832))) (node (node (node (lf 110511187435657) (lf 82472499068936) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226795) (lf 12349472816) (lf 12819226795) (lf 12819226795)) (lf 15772459235) (lf 8486204919017992585240)) (node (node (lf 117108525703317) (lf 6124985642184786214924) (lf 117108525703317) (lf 117108525703317)) (lf 106115691323553) (lf 136355080093896) (lf 9150611967044938924060)) (node (node (lf 4228128799) (lf 6272631656766815633428) (lf 4228128799) (lf 4228128799)) (lf 114912455598217) (lf 2089207) (lf 1785946)) (node (node (lf 125355399856260) (lf 7305649331493499338784) (lf 125355399856260) (lf 125355399856260)) (lf 186922681532436) (lf 3359035) (lf 128657088397396))) (node (node (node (lf 1302673) (lf 828752500516749320) (lf 1302673) (lf 1302673)) (node (lf 483379) (lf 1044943977549987910) (lf 483379) (lf 483379)) (lf 128108474425509) (lf 9150449835259330035736)) (node (node (lf 18143619768341) (lf 7674539165976971395084) (lf 18143619768341) (lf 18143619768341)) (lf 8338874188302428700867) (lf 893035) (lf 8043645201829859950636)) (node (node (lf 1318945) (lf 93468420816916) (lf 1318945) (lf 1318945)) (lf 128657491845314) (lf 2089087) (lf 2031736)) (node (node (lf 7046733833) (lf 7674737335355692335136) (lf 7046733833) (lf 7046733833)) (lf 52232909840411) (lf 3539285) (lf 9150612004428334268512))) (node (node (node (lf 10805715085) (lf 828759097586614280) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909034) (lf 8560181070686570725444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 135805726957799) (lf 9150611964845915668504)) (node (node (lf 828750302635278472) (lf 8560081960708442816524) (lf 828750302635278472) (lf 828750302635278472)) (lf 954873085387358340) (lf 140203773452463) (lf 125355869110316)) (node (node (lf 106113677861009) (lf 127553281785876) (lf 106113677861009) (lf 106113677861009)) (lf 16040730831) (lf 3260681) (lf 8412670166292385923136)) (node (node (lf 837765199746654370) (lf 8560081973902582349860) (lf 837765199746654370) (lf 837765199746654370)) (lf 1843413) (lf 3457383) (lf 139653681234026))))) (node (node (node (node (node (lf 1335429) (lf 5460866824533992112136) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 114360215797796) (lf 1417261) (lf 1417261)) (lf 69825498701915) (lf 3309935)) (node (node (lf 14026940553) (lf 8560081958509419560968) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 8560199086184591867974) (lf 105015911211163) (lf 105015911211163)) (lf 131407143526567) (lf 136349643374616)) (node (node (lf 102815008792731) (lf 1044936278015803404) (lf 102815008792731) (lf 102815008792731)) (lf 1630279) (lf 1144045712428351662) (lf 139649520484396)) (node (node (lf 8264866511433774596240) (lf 6272631657866327261206) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16040714439) (lf 3162383) (lf 9150593972437638709312))) (node (node (node (lf 10000375941) (lf 6051198663690790535176) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 8560199068592405823526) (lf 3288719399) (lf 3288719399)) (lf 1585320401457250336) (lf 3473789)) (node (node (lf 14161240211) (lf 8191246156226359771144) (lf 14161240211) (lf 14161240211)) (lf 864796144299262110) (lf 66527500738633) (lf 7822320292945868685340)) (node (node (lf 88521223397517) (lf 84672327663636) (lf 88521223397517) (lf 88521223397517)) (lf 57729259986953) (lf 1859763) (lf 136352864600136)) (node (node (lf 1351717) (lf 6125039693076896153626) (lf 1351717) (lf 1351717)) (lf 6107586579) (lf 3408169) (lf 136352864600136))) (node (node (node (lf 109961364504713) (lf 6125039683181291503624) (lf 109961364504713) (lf 109961364504713)) (node (lf 1450033) (lf 7674737344151785357360) (lf 1450033) (lf 1450033)) (lf 15504007331) (lf 8043555118842196099096)) (node (node (lf 954848892909928580) (lf 7674512144379207122956) (lf 954848892909928580) (lf 954848892909928580)) (lf 869299194036617376) (lf 109412288176133265261609002) (lf 139648446742556)) (node (node (lf 4228112407) (lf 90169885884436) (lf 4228112407) (lf 4228112407)) (lf 8560226109437932765320) (lf 25233924214) (lf 126459138850916)) (node (node (lf 15436406946) (lf 8560036935707285307424) (lf 15436406946) (lf 15436406946)) (lf 14161600663) (lf 3440961) (lf 8634103167064992415834))) (node (node (node (lf 1695919) (lf 8781388844198808289288) (lf 1695919) (lf 1695919)) (node (lf 20669939732) (lf 1071971072872398928) (lf 20669939732) (lf 20669939732)) (lf 1044961022799544484) (lf 8486457120597125791768)) (node (node (lf 84122774184073) (lf 7231844329804901122060) (lf 84122774184073) (lf 84122774184073)) (lf 6778593349) (lf 1957999) (lf 8412670155297269645356)) (node (node (lf 53330676293657) (lf 104463537258516) (lf 53330676293657) (lf 53330676293657)) (lf 5033730061) (lf 140203773386943) (lf 8412697184591615311930)) (node (node (lf 58826892337187) (lf 130852622024736) (lf 58826892337187) (lf 58826892337187)) (lf 14967070923) (lf 3490139) (lf 126459138850916)))) (node (node (node (node (lf 1597603) (lf 6124949611188743929864) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8560081975002093977638) (lf 26941055082509) (lf 26941055082509)) (lf 15101321375) (lf 3375481)) (node (node (lf 7674638256168252833928) (lf 12349145096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104466155389082) (lf 8560226107782356140102) (lf 104466155389082) (lf 104466155389082)) (lf 9076870068535266394278) (lf 94568469331996)) (node (node (lf 837756402579759250) (lf 108861046964236) (lf 837756402579759250) (lf 837756402579759250)) (lf 13893181639) (lf 974931) (lf 126456320278586)) (node (node (lf 1335331) (lf 91269531746326) (lf 1335331) (lf 1335331)) (lf 6510223439) (lf 3211543) (lf 8043735289215570313288))) (node (node (node (lf 13221666949) (lf 7010429355525432049672) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 127554489745446) (lf 4228243495) (lf 4228243495)) (lf 123710025113761) (lf 3383707)) (node (node (lf 1946361877) (lf 114358336749576) (lf 1946361877) (lf 1946361877)) (lf 1144019321196232862) (lf 128108608659657) (lf 116558702215196)) (node (node (lf 88521223348365) (lf 828750302298767380) (lf 88521223348365) (lf 88521223348365)) (lf 57729796874249) (lf 8523817079) (lf 128657088397396)) (node (node (lf 827429) (lf 7674566195271317061658) (lf 827429) (lf 827429)) (lf 14295916691) (lf 3457325) (lf 119860995244116))) (node (node (node (lf 95118293082253) (lf 7305631303900850290696) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 909831590682116158) (lf 106114751783085) (lf 106114751783085)) (lf 57731139018789) (lf 105563317338136)) (node (node (lf 152834129723415) (lf 6493929530858903093260) (lf 152834129723415) (lf 152834129723415)) (lf 14161584323) (lf 131407411962027) (lf 116559775957036)) (node (node (lf 14966595743) (lf 7010510426915794632724) (lf 14966595743) (lf 14966595743)) (lf 1663051) (lf 16712122552) (lf 139653278580836)) (node (node (lf 2617548809) (lf 12349341728) (lf 2617548809) (lf 2617548809)) (lf 135254830104774) (lf 3457357) (lf 8634112174264247173210))) (node (node (node (lf 2214731789) (lf 7231871349203642138632) (lf 2214731789) (lf 2214731789)) (node (lf 12886417560) (lf 108864402407486) (lf 12886417560) (lf 12886417560)) (lf 61029942616135) (lf 8634058094784834912280)) (node (node (lf 88520954912905) (lf 7305649320498383061004) (lf 88520954912905) (lf 88520954912905)) (lf 125907571876035) (lf 13503516619794991923246) (lf 8634058105779951190060)) (node (node (lf 106113677910173) (lf 107762072190996) (lf 106113677910173) (lf 106113677910173)) (lf 5436465227) (lf 140203706269886) (lf 125356808634426)) (node (node (lf 102816082665643) (lf 91270471270436) (lf 102816082665643) (lf 102816082665643)) (lf 122610245066907) (lf 3490145) (lf 136354743648356)))) (node (node (node (node (lf 1409359877) (lf 7305541231908302716936) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 8560145025396877279270) (lf 95119232770189) (lf 95119232770189)) (lf 14967070879) (lf 3506553)) (node (node (lf 10134659219) (lf 7305793433487435923464) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 127557308317776) (lf 69823350956091) (lf 69823350956091)) (lf 9076870067985174806694) (lf 125354795368476)) (node (node (lf 1286173) (lf 8781695091172493295628) (lf 1286173) (lf 1286173)) (lf 15503843527) (lf 1007667) (lf 125357211287616)) (node (node (lf 12013838499) (lf 7674701301061115166742) (lf 12013838499) (lf 12013838499)) (lf 123709085524113) (lf 3195163) (lf 8634058121173113978952))) (node (node (node (lf 4899151881) (lf 81372987424776) (lf 4899151881) (lf 4899151881)) (node (lf 12819243183) (lf 104465013653546) (lf 12819243183) (lf 12819243183)) (lf 7181475939) (lf 85772107743256)) (node (node (lf 86321931657363) (lf 130851011411976) (lf 86321931657363) (lf 86321931657363)) (lf 175926223028256) (lf 136355080093924) (lf 123155772080156)) (node (node (lf 1302559) (lf 87970862596116) (lf 1302559) (lf 1302559)) (lf 128107132035271) (lf 16712130791) (lf 125358956118106)) (node (node (lf 94569074278532) (lf 8191246166121964421146) (lf 94569074278532) (lf 94569074278532)) (lf 186922681647172) (lf 3473717) (lf 8486529211176512684116))) (node (node (node (lf 94567664820356) (lf 6125057697579801018376) (lf 94567664820356) (lf 94567664820356)) (node (lf 105564995960976) (lf 13154844740) (lf 105564995960976) (lf 105564995960976)) (lf 13134568224772871192612) (lf 1245208)) (node (node (lf 10671546515) (lf 828747003226963980) (lf 10671546515) (lf 10671546515)) (lf 15235342531) (lf 130857655943338) (lf 136350985551916)) (node (node (lf 12819095703) (lf 8191102047635353419796) (lf 12819095703) (lf 12819095703)) (lf 119860593516738) (lf 1007675) (lf 139653412798566)) (node (node (lf 7046750217) (lf 7674728328156437577760) (lf 7046750217) (lf 7046750217)) (lf 135254830006422) (lf 3424597) (lf 136354072559706))) (node (node (node (lf 3288604689) (lf 8560036922513145774088) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261784) (lf 7674737355146901635140) (lf 136352328261784) (lf 136352328261784)) (lf 108203214782563847118798918) (lf 9150593950447406153752)) (node (node (lf 720660063086346376) (lf 8560036924712169029644) (lf 720660063086346376) (lf 720660063086346376)) (lf 125907571875973) (lf 140203773485263) (lf 123156845821996)) (node (node (lf 106113677893785) (lf 8560199058696801173524) (lf 106113677893785) (lf 106113677893785)) (lf 14027448523) (lf 3260675) (lf 9371999934020294885434)) (node (node (lf 129205167038635) (lf 828759099465662500) (lf 129205167038635) (lf 129205167038635)) (lf 1843419) (lf 3457381) (lf 136354877866086)))) (node (node (node (node (lf 9463472261) (lf 8559919828922833928200) (lf 9463472261) (lf 9463472261)) (node (lf 96768634470540) (lf 7453376409769309945894) (lf 96768634470540) (lf 96768634470540)) (lf 1843297) (lf 3375485)) (node (node (lf 10403111059) (lf 8191237149027105013768) (lf 10403111059) (lf 10403111059)) (lf 140200686117039) (lf 7047274597) (lf 102265050841116)) (node (node (lf 18143888187405) (lf 828747003763834900) (lf 18143888187405) (lf 18143888187405)) (lf 57729259987013) (lf 2023651) (lf 123158724870216)) (node (node (lf 15235080355) (lf 8560181045397803286550) (lf 15235080355) (lf 15235080355)) (lf 1008921229322158224) (lf 3178785) (lf 125357748158536))) (node (node (node (lf 83572548509828) (lf 5903651732698609958920) (lf 83572548509828) (lf 83572548509828)) (node (lf 16040452267) (lf 1044936280431722544) (lf 16040452267) (lf 16040452267)) (lf 15369789635) (lf 8633778871607937433624)) (node (node (lf 117108257235077) (lf 828743704692031500) (lf 117108257235077) (lf 117108257235077)) (lf 106115288670369) (lf 136355080077512) (lf 9371972895929856196636)) (node (node (lf 6375612447) (lf 6493992585651732906004) (lf 6375612447) (lf 6375612447)) (lf 128106595131529) (lf 2023655) (lf 136354072559706)) (node (node (lf 1026915284114751620) (lf 90170691190816) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 117112149942421) (lf 3391803) (lf 136353669906516))) (node (node (node (lf 1433745) (lf 7231862342004387381256) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 1071965575314260038) (lf 12550824099) (lf 12550824099)) (lf 125909316706469) (lf 7822320290746845429784)) (node (node (lf 13745439023113) (lf 84671790792716) (lf 13745439023113) (lf 13745439023113)) (lf 1613893) (lf 7315742765) (lf 105564659515436)) (node (node (lf 53330676293663) (lf 8560054943508725055508) (lf 53330676293663) (lf 53330676293663)) (lf 1053962173398212802) (lf 14093884496544902529118) (lf 2080894)) (node (node (lf 7046832137) (lf 108862389141536) (lf 7046832137) (lf 7046832137)) (lf 12765696389844703002698) (lf 3359067) (lf 126458870415456))) (node (node (node (lf 11879456909) (lf 7231916385199915925512) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 114362363281476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 131407277777095) (lf 8634112137980363456536)) (node (node (lf 828750302635262088) (lf 882806691430170636) (lf 828750302635262088) (lf 828750302635262088)) (lf 1026930679425286276) (lf 1144045712696983758) (lf 9150611975841031946284)) (node (node (lf 123705863905425) (lf 130851816718356) (lf 123705863905425) (lf 123705863905425)) (lf 13893198023) (lf 3178765) (lf 116561118134336)) (node (node (lf 1053937981860438178) (lf 8781442902787499622436) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1843357) (lf 3359083) (lf 139654620758136))))) (node (node (node (node (node (lf 1597573) (lf 5682227753418909384712) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 8781695104366632828964) (lf 26941055131685) (lf 26941055131685)) (lf 53332690034719) (lf 3342703)) (node (node (lf 11879587985) (lf 8781442887394336833544) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 8781560015069509140550) (lf 102816351084699) (lf 102816351084699)) (lf 135805726941383) (lf 94568469331996)) (node (node (lf 102814874558611) (lf 104463000387596) (lf 102814874558611) (lf 102814874558611)) (lf 43435608825923) (lf 9372022478413690945710) (lf 116560715481146)) (node (node (lf 8265006124671624773784) (lf 6493992586751244533782) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 16040845519) (lf 3211535) (lf 125357211287616))) (node (node (node (lf 11074117765) (lf 6124985639985762959368) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 8781559997477323096102) (lf 4228259887) (lf 4228259887)) (lf 193520556703776) (lf 3506557)) (node (node (lf 7748434236364146507923) (lf 8560181037701221892104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1144019871287689390) (lf 8121032805) (lf 8412670146501176623132)) (node (node (lf 10805813403) (lf 8559982885914686996500) (lf 10805813403) (lf 10805813403)) (lf 57729796874309) (lf 1728691) (lf 119860995244116)) (node (node (lf 3020202019) (lf 828750302701420570) (lf 3020202019) (lf 3020202019)) (lf 1745107) (lf 3522857) (lf 139651399532616))) (node (node (node (lf 1155085) (lf 6493974564656153624584) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 108863462883376) (lf 35737416622125) (lf 35737416622125)) (lf 15772442819) (lf 8412490000317058220056)) (node (node (lf 954848893111279748) (lf 81373255860236) (lf 954848893111279748) (lf 954848893111279748)) (lf 106115221553312) (lf 109412288176133265261412394) (lf 102266124582956)) (node (node (lf 10805829787) (lf 8191093040436098662420) (lf 10805829787) (lf 10805829787)) (lf 1044945627757707400) (lf 25233924200) (lf 128658162139236)) (node (node (lf 15436464295) (lf 96767761055776) (lf 15436464295) (lf 15436464295)) (lf 16577716423) (lf 3522881) (lf 125358956118106))) (node (node (node (lf 113261375897744) (lf 6494001586253917896712) (lf 113261375897744) (lf 113261375897744)) (node (lf 169328146415636) (lf 15570763880) (lf 169328146415636) (lf 169328146415636)) (lf 125909249589412) (lf 8634031073187070640152)) (node (node (lf 101715094462613) (lf 7305631306099873546252) (lf 101715094462613) (lf 101715094462613)) (lf 6778691653) (lf 69826438324327) (lf 8486457131592242069548)) (node (node (lf 87045020344130017658339344) (lf 7305793440084505690132) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 5436383245) (lf 140204243271902) (lf 8634058113476532584506)) (node (node (lf 58827831877675) (lf 8781695102167609573408) (lf 58827831877675) (lf 58827831877675)) (lf 14967070875) (lf 3318163) (lf 128658162139236)))) (node (node (node (node (lf 106663500726404) (lf 6272523563778688778248) (lf 106663500726404) (lf 106663500726404)) (node (lf 11068532859376786292772) (lf 12349390886) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 140202833862863) (lf 3408249)) (node (node (lf 1204243) (lf 1044936277747367944) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 127556637229126) (lf 102816283967642) (lf 102816283967642)) (lf 8781695141208057757862) (lf 102265050841116)) (node (node (lf 981871590655615122) (lf 111060070252556) (lf 981871590655615122) (lf 981871590655615122)) (lf 15503794375) (lf 974899) (lf 1523770)) (node (node (lf 2886000675) (lf 6494019608349008805910) (lf 2886000675) (lf 2886000675)) (lf 53331750412361) (lf 3227927) (lf 8634031099575349706824))) (node (node (node (lf 13221798021) (lf 7231790284410349322248) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 8781695105466144456742) (lf 7449468967) (lf 7449468967)) (lf 15101206689) (lf 3408255)) (node (node (lf 5704458261) (lf 8191291192222633558024) (lf 5704458261) (lf 5704458261)) (lf 1581121) (lf 136904835915977) (lf 9371900838335818137628)) (node (node (lf 10805813389) (lf 7231844334202947633172) (lf 10805813389) (lf 10805813389)) (lf 114912455614661) (lf 8121147495) (lf 1736788)) (node (node (lf 6778363941) (lf 87971265249306) (lf 6778363941) (lf 6778363941)) (lf 1794259) (lf 3375413) (lf 8412724220483030745172))) (node (node (node (lf 95118293049477) (lf 7674566185375712411656) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 12752191550) (lf 106114751766673) (lf 106114751766673)) (lf 13134568226422340206660) (lf 116558433779736)) (node (node (lf 152834129715218) (lf 82472767504396) (lf 152834129715218) (lf 152834129715218)) (lf 15235326147) (lf 131407411765419) (lf 119858310889516)) (node (node (lf 10671579287) (lf 7231871355800711905300) (lf 10671579287) (lf 10671579287)) (lf 7181393995) (lf 1040507) (lf 128658296356966)) (node (node (lf 7046750245) (lf 1044936279357980704) (lf 7046750245) (lf 7046750245)) (lf 122059885166742) (lf 3490125) (lf 128657491050586))) (node (node (node (lf 3288473613) (lf 7305658325498614562824) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 111063425695806) (lf 16644571321) (lf 16644571321)) (lf 61029942616103) (lf 9150566928849641881624)) (node (node (lf 101715631349909) (lf 90169349013516) (lf 101715631349909) (lf 101715631349909)) (lf 125908377182403) (lf 140203773485287) (lf 119858310889516)) (node (node (lf 106113677910169) (lf 7674737328758622568468) (lf 106113677910169) (lf 106113677910169)) (lf 5436465223) (lf 1148553160883421374) (lf 9150611983537613340730)) (node (node (lf 129204361732267) (lf 8560036937906308562980) (lf 129204361732267) (lf 129204361732267)) (lf 122610245001371) (lf 3514795) (lf 139653278580836)))) (node (node (node (node (lf 1409392645) (lf 7453115184498247565320) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 7305793449980110340134) (lf 97318390243469) (lf 97318390243469)) (lf 17114587343) (lf 3539321)) (node (node (lf 10403094675) (lf 7453367386077380771848) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405487) (lf 8781695128555888640080) (lf 106115691405487) (lf 106115691405487)) (lf 1908841) (lf 128653330300956)) (node (node (lf 18143888236565) (lf 82473304375316) (lf 18143888236565) (lf 18143888236565)) (lf 1035941177416278210) (lf 811091) (lf 1572928)) (node (node (lf 15235063971) (lf 104463671476246) (lf 15235063971) (lf 15235063971)) (lf 123159329751240) (lf 3244315) (lf 119860189937736))) (node (node (node (lf 9740205143287027277828) (lf 8191020976244990836744) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040468655) (lf 114360618450986) (lf 16040468655) (lf 16040468655)) (lf 7181492323) (lf 7379400274593406222360)) (node (node (lf 117108257235091) (lf 8781695088973470040072) (lf 117108257235091) (lf 117108257235091)) (lf 106115691389105) (lf 128108541542600) (lf 9150593952646429409308)) (node (node (lf 2214846491) (lf 8560009907512451268628) (lf 2214846491) (lf 2214846491)) (lf 128106595147913) (lf 2040055) (lf 126458467762266)) (node (node (lf 125355869642914) (lf 114359544709146) (lf 125355869642914) (lf 125355869642914)) (lf 186922681647124) (lf 3506485) (lf 125358553464916))) (node (node (node (lf 94568470126724) (lf 6272631650169745866760) (lf 94568470126724) (lf 94568470126724)) (node (lf 105564995944592) (lf 1044942878038360132) (lf 105564995944592) (lf 105564995944592)) (lf 13134568226422339960868) (lf 102264782405656)) (node (node (lf 86871620378770) (lf 7231817308207136849932) (lf 86871620378770) (lf 86871620378770)) (lf 14161633475) (lf 129207784521898) (lf 139649520484396)) (node (node (lf 14966579351) (lf 8560036929110215540756) (lf 14966579351) (lf 14966579351)) (lf 128656686538946) (lf 1007725) (lf 1917034)) (node (node (lf 3288637449) (lf 107762877497376) (lf 3288637449) (lf 3288637449)) (lf 1108007568218308758) (lf 3473749) (lf 9372063002007264231514))) (node (node (node (lf 5436088337) (lf 8781397851398063046664) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 108864805060676) (lf 1531963) (lf 1531963)) (lf 131407277777123) (lf 8486529178191163850776)) (node (node (lf 828750302635278484) (lf 93467883945996) (lf 828750302635278484) (lf 828750302635278484)) (lf 125908377182341) (lf 140203773485231) (lf 9150593961442522431532)) (node (node (lf 106113677893777) (lf 114359142055956) (lf 106113677893777) (lf 106113677893777)) (lf 14027448519) (lf 3449251) (lf 7822320312737077985344)) (node (node (lf 129205167055019) (lf 7305703376888051138596) (lf 129205167055019) (lf 129205167055019)) (lf 1794261) (lf 3506533) (lf 139653412798566)))) (node (node (node (node (lf 10000343173) (lf 5534689829625983565832) (lf 10000343173) (lf 10000343173)) (node (lf 95119165653132) (lf 7674737338654227218470) (lf 95119165653132) (lf 95119165653132)) (lf 53332689952801) (lf 3391869)) (node (node (lf 12013723795) (lf 8560172030501967134728) (lf 12013723795) (lf 12013723795)) (lf 140200686117023) (lf 66527500755017) (lf 8412580074508629049372)) (node (node (lf 1279039888305635348) (lf 7231817312605183361044) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 40136939708425) (lf 2023635) (lf 125357748158536)) (node (node (lf 12013887651) (lf 114359276273686) (lf 12013887651) (lf 12013887651)) (lf 123159329702032) (lf 3211553) (lf 9150611991234194735176))) (node (node (node (lf 900803498022609028) (lf 7231817306008113594376) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819226791) (lf 7305793455477668479024) (lf 12819226791) (lf 12819226791)) (lf 15369789603) (lf 9150287705672744402968)) (node (node (lf 702645114753925252) (lf 7231790286609372577804) (lf 702645114753925252) (lf 702645114753925252)) (lf 106115624272048) (lf 1925227) (lf 126454307012636)) (node (node (lf 2080595991) (lf 7010501419716539875348) (lf 2080595991) (lf 2080595991)) (lf 128107132035209) (lf 2039929) (lf 128657893703776)) (node (node (lf 125355869642884) (lf 6494001599448057430048) (lf 125355869642884) (lf 125355869642884)) (lf 14295802005) (lf 3522875) (lf 139652204838996))) (node (node (node (lf 1695889) (lf 7305649318299359805448) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 936859785516154954) (lf 12550824083) (lf 12550824083)) (lf 128108474179749) (lf 8043681219631762702360)) (node (node (lf 18143619768329) (lf 6051252709085342334988) (lf 18143619768329) (lf 18143619768329)) (lf 4899512387) (lf 893029) (lf 8043681230626878980140)) (node (node (lf 35736342732825) (lf 96766955749396) (lf 35736342732825) (lf 35736342732825)) (lf 5436432453) (lf 14093884496544902529086) (lf 139654620758136)) (node (node (lf 1333122667527847972) (lf 8560181050895361425440) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 12765696389844703002650) (lf 3391835) (lf 128657893703776))) (node (node (node (lf 14026940557) (lf 7305703361494888349704) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 8191291225207982391364) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 131407277777063) (lf 126454038577176)) (node (node (lf 1269787) (lf 909828289194442764) (lf 1269787) (lf 1269787)) (lf 8412670170696942895236) (lf 1144045712696983726) (lf 128654404042796)) (node (node (lf 123708011454617) (lf 8781695095570539806740) (lf 123708011454617) (lf 123708011454617)) (lf 14966972619) (lf 3195149) (lf 8634058116775067467840)) (node (node (lf 1053944579064430763) (lf 1044936279626416164) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1745053) (lf 3441003) (lf 1507451))))))
set_option maxRecDepth 524288 in
private def p18980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa925cec15500cd2e6e29d840b0ad52e6604a80e7017d2e5e0ab80d6842f085c0138054972b13d42b34b93887611825c8c02500a52e3e00e8052971b05641524b8b8532019a567c159159d2cfe0aa8b3e8b3f15e42cf4b89859e0bfa567c243159d2e1e21d84d68c33116c294406b802601ac30c427b84b609ea5c2c46b096d2e0e00681ba8b232b4c0dd400181961644000413180fe04c40294b8185920bea5bcc00d05f9167602c859c969f090c2824b2f95fa06d2316c62d05492c5656981bc95e70e14164831683070ff40c14ae7804200f2316c2430acd18a629d85668c4f04fc5a7462185920cc417f45a38aca090c155457b95ae115201bc015026e00dc2bd85a3165e09b230fc33115b9164e013858180fe014a049c093026e15f42c085930b46040c0b38277055e0a9230cc0490b0607aa309c08903090b3e16782cd0a51182e0138b788c1314ec20585668c0f18942f68420825b00940968b788ac3153c2b040cf845a033a154c54f055118161ff8af28c0700ac57340c9827203222f9c555162913262a884c8898b154426244c38aa2130a1f0c55307c10f762a983dc8abb153c2ae427b8aaa09ea1f1c55307c50f7e2a983de84ff155413f427d8aaa09f22afc54f0abd17be30985f28b93188430f45718c1615c202cc61900b1171e2e485c68b7f17242df45b98b9216e22d3c5c90b4d17b62f785ec8bcb17bc2f245d98bde17622e7c5ef0b9d166e2f7859a8c03182430045fb8c1217ea2e6c6090b9917d630485f48bfb18b42fe45c18b82181a2f3c5e70c09168e30185a28ab318a42ac46258c4e156230fc61f0ab1188e31285588aeb188c2ac40018aea00022b8c571000106fe03c81be963714d458d4b7f8a6e1532578c02b15e110b6044842c96fb039c5a94ac380422b0a565c08515952cfe1218b3e8293052407480d696f7111c00745ad8b6a18242d64b7980f6014a5bbc00b062d2dd6044839895eb008457a4b63803e2d8a2c9c6190b25032604880db01912dce10f8b7180fa09525b7c19115412db606983d296d70c3c1e94b69804201025acc06316b1062e010818a96cf022c5b2c37900cd2d8e072803c96c308dc12a4b5f8562059a0a0c2350559033e0a080ce96bb017c0328252819f024c0674b5b80be09522c2c05b00c2094a02cc58500b12d66030850296af016c030825496ab064c10e4b53812a2ce210ac027042a2d460c981b48b0f01642c38102969f024c0644b4d846a086259bc295056516f631085bc8d5716242d045a9810e09522c1c5a90bce160a333c07d042e2cda31ec63d015a02bc355463d8cce02c431e4b4b88360e0c1e94b49846607022a1c543168f156430786210c3d2d1629685428bbf18842ef46118c2618422c5c58b00b1174e31085d29687096c1324b4184b6098a315c37b0a0516ce316862b0b652cfe1bd8066967b05441564b3b832206d259cc15501ad2c5612d82630b7609f230dc063055915fe1318b150a8515e630d857e8ac315e42b04b37804e014259ac14b05592b2e0108aca8b1f007c01e45738ae601622c4c60b0b1d15ce2c7860b0b11033e02c85890ae6163c0674b33847e0702598c32f05f92cbe1578166965b12b40dd45958326080a2c3c5950c36161a2cec59d02d12c8e02c8b230b392cae1568235058d2ca60498b2780b216242b9858f01952c9604a80d6837f007401e41b7836e00140df4b238c321612590c05b00ba0ab258fc23f161f06440e04aa9800e00340da45798c5615e430ec61d0ab10aa62968aa8854f0aa403082a68b772c3c2dd4b1d833606742944b1b895e152a08fc101023d16ce29685b2962b183c2d8c6210b6110962ac8425162a187a58ccad3001d2c5e21085d3162b18842f44b1382c60ad22d9c54f0ac115de2d982b50aee1712588c62b161f18b42d74ad584ca156456a85b28bab184c2ea4b0d8a6615a2585c089058d17462e885dd8c5a1772584c28b051a09740fe45998b322c1e30985b288970024005844a960b068411e81fc960708ec0fd4b01847207f22f5c421073f184430985ea872f0e5c02f839e95ff000c00582fa95fb06540c9828e95f70a2c147819315f308ec0fe4af785360a2a57ac08300792bce1fd8187030a052c15f4af1813202fa1eac2d107a92bbe1be82d106b9038e0718aed812a02fa575c4790a511dc6250877095d322b419088a295cf02fc00481ba95cb016c02f841b0a760f4a571c05f00c60612570cadb07a52b7e29e83168b23180c2c84add862e120623c84810a512b6e0a6853b08352b6622b8ad78ab217cc56ac6130c452b4e0ca81970a512b4629b854a959f0e1c0334acd8a3a148c1e8418b810203cc01e41878316016c0c34acb867e0102564c5330a9910b62168ac786f20e72562c06103112b0e041804095830cf40204abf846e14121eac37d06a90f3e1ea851f079d2af60a6842b03092aee1ba835495731564159861f0c42170a55bc553069e136c1ee85590bba18b430e4ab5833207ea263c55309b60d3c2634ab38a86114430785f18c4217c2558c20f0ab216b43048624955f154c1a783e2955b0e4c1ca8066955714b42a78491092a125c2728aa98a86157c3068aa78c5a18aa552c0a5021d2a8e291851f0922122c550c24103812a7e2548546875b0eac1d6800e953b151454dc50f04c507260cc82390391) (ReplayFast.packedGroup 6 0x8825edc55117b517ce14a85f2993b153c2e4860f1689326e29b8528993308c412a465982c21962614c3bb185209a263dc56d0ad614e463d4c978a6615aa64ac1930375320e2a884d9190525e649a8977083e25e2649c3b70a360992641c43517b52d1e2a7852d178929d65a38546937f053c1eb416980da05a20f4c07514e901be03781e88b8326fc2e04c698a4a0a2a574c087190523ae26c88ea87130e245744127828e049a18ec3250639129624c84a48337066c0e24c3182a630c260ac15318d12ffe26c8bfe80e701cc60a45a382b2168a5d8c09d176113b600e84ec87db054c1f64b05899a2c1255ac23915693246293828e991f14841444c8d8956152a645c29b0ad1322624e81ab09c2031a119c233038d321e004800303753216001800b05f9320e15e8188990306440e24c7f86aa2e1a63ec43b08c52cee0108b3a98f70e0411e84cf0a0115961c381590aca106a63cc53b075e104c1e649af80560312475c2e717fd1f9e26d84df0fcd237646e88eb135d3186045808708612ba6191884e8f331e645744a8f81060952459c28f04222bea3cfc8b30f333184547449f8f3e127c3cc4b8f80f22e3a63bc1f3043d31d60c981b898e711140074c7188fa2722580c199160130c61bf83ef08351a2e0d481ad0d15049e0938c31021d13fe29e848a89fb13f403284fe98df07d410c444f89be113a53ac11d14e929ee53d854698db0c6c4574125824a014a635c3a3076929ee30783a314f531a61f7810e8b3f0474036859e94f7174c1da48dd823a045c46e40cb8122032a53ac20d0091213e427832906562a32427ca75065a29ea426c3f5021d212e425884f0636213218ec3210639319e30b854698cb16e41344c638a420f5a630c323064a2a522d9c5b316892756299854a915322a41b2881893a7274c19189d4951f2a241968a8e98bf0ff4087431d863a22624d5c43908c521d6291851d07a5211e423887491cf12f425d843908cd124e2d88268891f124c28e848e91b323644d5811b11cd236608e811711b12ca606f8916907b14b42ae40cd845a033209fc13f1651208630788098b62098a403c1ad168120164038823100a04644104807900e202408d883c900f047408b880688af06bc270845692cf0c8c1948966906320c418d882e98bb072c0e6888298b72dac13148858566171c318484783962212422c84503a6211a4dfc1d503ba26fa62cc29b0585315e4b0882903aa252a62ac1d1039a27d2629c4390921314606183ff017d313e00e8079007d27261c283168b8327240e889c48b570b2c1aa4223963a07020f4c22303d1162e1d882d90a5113b603c804083d713040c7858b03d616ac2e084ec8b17092c2c584ec8b8b0edc2ea85c4989b0e0426582d906ad312e31186010985178e30085e28d4f17f42d746638cc618e405786a68cc702b40588662989314e42b34c47803e010a622c4b70a95310e28c8266988310d42274c2b8a1a143c61545ed887217b25f1c46308c200bc5f14c3f887607bc2694c3d880a0f7217ac2ed05ea003a61dc02900ad077e2fc85a703bd30e621c830f092130de2ba8b0704c524762e48513076d17b62568460884717b421148bd925a247408c88bc986b183c2d88b4298672d042dc86170a892dae2fa85b48bcf14f45b5458b8bce162a45cc929023222e2618c3f5030930be30785b1168130b60578265185230b230fc3a70a6e2f741e9861f0a9530b61d183b698570edc1328c298b72176a0bac17504e111de23b8528984f09ac5bf4c258c4617d42274c238c021312610c25b15a9236e08e811711b5307e5f083b491d7046c4754c1d8466306260dc19f034214a260cc1910385305e045839a97430b245d04c1580de01d44044c138a62157a608c14b00cd303e0438c0d829a019a605ca5506522982604c23104a5301e1188211180b064c0fd4c03829608d415d82a48f3b020457344a5894a1e8224fc49f09321e722d9c5b30c1930061d883c705aa14a25ffc43508a92e260178b88917f0d8c1af88be97fb2fe41394bfb81ba26425fcc53704da15325fbc3850acd07a610481e88b0700ac06141e98092160c0f44bf5846a0a922f6c5ed0c492fce11d806697e3028c0894bef805e117c0dd457380ca017c0e1800500810c0e1be8302819b04e42b980cc97db0544142823b0549095e14981e30511094612b805d04a12fae58385c4818f10cc22840c1818e000c0604be989622b425f3c23b05550c0e168831685f30be4003830297cb01fc02a4be385960bea5f0c5d90c492f7e1788bdd874e0f025edc6230c021322166c52308c6118401782cd05f52f660fa828e97af10ec2684bd585e211825e9c40507c12f462968544979f10fc21e800e979b090c2804bcb83ea134a5e4c5590a1215125e3c25b04fd2f165a3854497871784308854487c70e8c1f14b3d84760a1459e4bc180f6019a5dfc0030369167e0b3859f00912ef60148052977700ac0dd4b65829a02245b24bb9888213425dbca47063e290a086c14f013a04321f6c3ed15492ed629d856882d301242cf81689767020c560c02315812ec60a780e701ad2ebe045825296f711245bd42d385aa0b4c2944bad846a0adc5d14bab859e0bea5d4c06507352e9e1bb8316826300940984ba595fa06ea10bc07d042d2e8e045825497430cc418b4b9f80b6)) (q (ReplayFast.packedGroup 6 0x1e543d5866d072202bc0a1455d85c60e4458b8c6a884b17842ea8c6a815702ac56880ab0aba1d041fc83ff09621bfc25585610a660a6c6808b0d184e100c20b8501047a08dc14482c304b2056c2128c3d0722165c6168660884b341421245618dfe1f4c2e685610f2e13243d346118f7e13243d64561872215642dc85c90bd2108430882e319da307c377851b0ac118463df84050f5917363dd87a30fc21f3a2aec3f90ab9165e1c8879087c30d3c55783e10a2e100c26184e519c90ace30a87950b8617a41c884210806325c14982b28abb157405583ff0e82275425884ab0dfe1d5c39d85970efa175c3bc4597869e17342b886eb0b2e1b822e6c7b90f42165e1d185cc8ae30d3c2a8861d0bfa18942f285590b7210dc5ed84c309ca3394586840305260f7455c851b040e098a2aec3f90eae1d043ae86ff09921cea203c2f508c10ba61478be705150b8629b8c8c83cb1724317855c834f0a6c58440ab87f202aa0a1c4210bd2174c48e410388721cca055c2e90c2202ac3ea40b3954213fa055c71b07461f4438086250bb233b41db80ab01661d640a186d507461f4438086250bca045413b8aaf05c20d3c55b80ff0806101c39281030ea6165c5ed81e50ae1050e16e83a30e020ffc3e88575160e18942f2811504ee1bdc3d982e1156e03fc0a18afb0206096413181a70b2d1c6e1ff87bc8c230ba430886ff0e361ce42a886cb183e0b745e2852b0a5e1cdc21c84ad061e11942488b3b068d07f60c981fc8e370ffc3d6461185d21c742a986ff0c4a15d467685e5160e184416e871b07462abc2a28547153a32bc3a7473d8872119238dc0ff15322a7438d85468e670c3c27f4725953212b4187853d09220f345808c908e3b0ffc68c871d0e5a0d3c2a9853b0aea184430e85fd178a151c285872b092e130c21c830f19c51c7638e83ff1a351c761ff87b08de714ec68045d787460d3c2e6c2e307220ed41b485cd0bad0ba608a87330de60ba439e870119da0b8c392471b834a31ea174c2e90dfe341438d862505c617641da86cb8a1a2f12174c6ff0746154c13b861519da18942ac860f05d20b8c17085d90bca16e439086cb076e2abc55b80ab080e040c2cb8a9d034f069c2b846f38f821bcc38e473387fe1cba38ec6250bb21c7439982e318d5346e68c8d1a8bd717ac2a24d1b8e5a13243984d1989c6136c3744afb95322bec23347e185c633b23e1c3a307bd1ece3d987c3155e1f8268bc005001a0bea30ac5d30b92154c28985510c2a0ed23e0c5530aa21f025e4c50d183d1f4e2a887d28a1f2f242dc82630a2a143c5e246f389b6138c379461585c61e522edc3b50bb617642dc8615153934562a985510f551cae297872a95f309741444a998a4a10fc57c42b384920aca3d9c7c307461eca54aca9513c6107c54c4d139a0e0a22688c52d1a1f14bc3aa4d0d86b20dfc1c08ce49a17341c1454d09874e333a683c25d04be003a584c28b0a422c22577caef06b233341eb47d18aa615443e84d058aa6154439c4bc98c2e2f220fec23103f92c2614d8b09051a340e11e8568960b0a2458285289a030a6c2b544c9869e132267cc25d087e14a261ec3910f2d1c0626d84e30e011bfe26d86fe910b05dc161460184b2098a2afc8850abd15860d482628993154430e85dd0c4618042028bd3187a03fc28b850d099215840f18cf899ff2b4c0da47d38a9e154c3e94ced8aa633b23a7c52f0e9d32be0d2843918f7125c23246ff89c61bfa62dc2cb06b52ffe1d38cae951731ec5ff48099566183c28c880894ff143c62d48af94fe2a2c18f88ae99fb124c2a34cfb96d6031a621cb0718851116222852895f30a3c57c828a99f30a4c1464cf78a4a0a22677c02d05f91ed60f8821e8dcf1ed466b86e68dcb1b9426c8cee8d9b1ca466b86cc99eb0ff4087828e99e72b5c6204cf18b722a6a677c435035a1142676c3a3183d323e0578c8e99d724e44a484731285335e0d78cd697ff0a6c63145f7816217dc5ff43f187e214a231bc0af0c6d33a6023812299cf14f418783cc99cb14cc2b3445598b611525f0cbe104d13196632855899c7139424546f989be138c37c4ce1835e23aa66fc0b1191d32d601380528bef17dc2fc85b90bb2337c1334c8f985632d24dfc9bf079a0aac6474cdf8a360ee25f0c5b70b7217642ac851307712f6e26d8bda87772f841dd4cdd85a20df41ab4c63991e15aa4dfc9bf02a20554631828e937f0a241468521137d336e1478cd9851205440874cd78aa210d426c8cd595ae1142625c551086a13646254cd38872334629e85288ce3058c0af86708cb3196434f4ccf8a7614a22ffc5ff0bde3102473c8e708d1333603180d6999708c41014cc98016001c0614cc78762003a16cc2d906b9331629e83cc998714f424a45bb8a7210e424a427b8b7609ea610c555184133061dc85d90bed32fe29c8494997b0b641658460997706840c98462978714b45e18ca8997303440074b119622157a65bc14f013a043a65ac5451967183c649c5b10ba6324a410c8210a8d31ee14d8c7a9963183c2a34caf8a6e0f32656c4e70f4132ae27387dc8c8302c4057864097b710dc5ed44938926183a654c3a318791e7e007825f0f330ecc29445d18f321e7a1f1c3a307c617441da4ca798162232652c0070375328e0a382c2994306cc2334c9f805e) (ReplayFast.packedGroup 6 0x68426848f78876134a477c441179523ae18f8a8091030fdc20d487b979607d467b45ed85e217b20f4c01703d11dd62a78774806f045c01b47e1849e093403347df881610c23e7c5330ace090c64b44fb8a7213ec2b447c581622d0a2ccc02d05f5047e08f859916851f0e2b4823d08aa0a34051810e8f8308dc60747bf853e0a7403347bd89b61fe23ddc221043e093410147b38046010a3d6c029005a04ca3d5c4d3156a12522bbc25b052a15da3d4c51f0a42029a3cdc43d05de11823ccc46908c610f417d4489891214a23cbc43f0362118a3cac14702251e4e00781071a151a9e06880a6884b1094654420f852a2c445a041e783ce083a262c1e70e421a9c262427d84b609f23bac5550aa21dd23c7c53d0f311e360ac828a8eff1dfc51888f9041627e23bfc77f040e083447b477f91de08244f946c7852a1b1a13ec29504f91df6118823709a51c4621d84630e221dee01784608ef309240f046f78a4a065437b414f829e027406b477780122efa3a9c35506fe0f3a3a7c74f126a2ca441a474f8e9e20ec07089828e9f036c06e88508e7308ec101473785ae0d52050c0a1198d15de2bb82628e6b223451d81d1141d141e12185068e670e0c18b472d852a0ad238cc88114820c7c52246e98dd2259236fc6df0e311c9e09c8b268e4b0b2400746e78dce216c62a89ea8e4306a45a0471f82b20f3a388c43b09ae2d4423146f980c60c5a373c6f90dcd07ae11781ea884f0e4421346f983ae072c43446ef911e28f40e88a108dd31ba44cb46ed949e28ec15889cc8dd3037444946e79412315443d46e584c20b3a371c02d01851b7e14a87108dbb026404d8528814b029429445d78bae28240ea887a8db70ec416d427b96820a5413d46d9985e2d12367c2950e1d1b36165865f87020d522ffc5290bdf027c1e945e3872217fa2ebc1d303ba21a22e7c3f907fa10ec0fa84d309ae0e041aa82cb08c20f542e785e309ee13bc2eb804d043a2a3c60b83ff0bde12c416587410c221cbc2ff87228c230e4439145ff85c629f22f1c3fd087607d426984d707020d5416b83d50b9e17fc10e823704aa016c2f145ff809a04ac147828d0a422b3c1e645ef868612ea2f1c41b137d175e27b80670546175a2e7c3f907fa07d421d84d709a60e042e585cf0a42149c1ea85e30bd20a3461883cc8bd30a5c5c545e389ee0a6c03385d7820a0a322e7c28f0512041414b80668b970134127821c8b5f08dc2b4458787a62e5c1e6455d80ba016c155449b89361fd2264c2350555115e14d8b9a88ab0a846818288889b1734577444394fe1142211c53d0a5210862218c7281570ffc05543698556090c11f848e82130ec42218cd081570da405586d1021202ac1b4874709ba0f8e0d4850e82130da405581090fd90da61fc80ab07c6108421183690d9e177428785c919da113465844238846108221ac52509fd108e27081af0a1d1086084875a883f105c2b343e381560f8c39684a70d990e962ff83a487c704243de43df87be16ba1f0c88500cd042608480ab0fb204243ef810907fe1bd42a884d90c4617d467087b08213042405583f90bba0f843e387ef09921d1a1f0c0ab0bba0f841f184c90ead0f8e084875c87c30fe437783f90f9e0fe408480ab0bba1f4c31185f5035e0ffc4758610874b10d4262438d8aa233ca1b4c5530aa21bb2184c5530aa21f12159c23d161908ae31184351845069e5868387192d057618482da8287178c2614127861a1402084c53301561774093815d034e0a6c68080ff02122c3420184e5184e0ffc11581430f1e34541c641438bba050c2ae82b305ce1e6a115c5dd0aa208ac1c685510f260f8430e422b84560e941c882e50e4e0d3c1f085cb06d10e963c6834f189508ae2a8822b071b0e4430342b3884a1f0a115c2e70456197c36f80af035e2f82115c2e7069e0f8a0aec15d056602ac1ff872882bb0acc09380ab0bba0574390838d0456144428a82e507f21bb40d78454871b154c115c5750bde0b9411583ff0dd108ae36c845682bb02ac2ee815d05ca15442ba85ef0db505760558127056605741ff83f90f19057620f85510bba045413b861d069e0f846418c4b09ca08ac6728403156e0e942e485e90842108c03b838d02ba161a20fc41f0aa2177431285cf07220b941a78368883f0ffc3bb42b3824e02ac2ee82b3083e1e6c1718ced07f21f1220fc2b30bba107c2b8c3f90e69107e2eb871e856717742b8841f0dba0fe415986ec8dbb15442ba85ef05ce1b6e36c8c40883f17742b8841f07f21dfa20fc551083e0fe436d46d9892e27522b8c2e719d9107e0d78724824f14cc20f81a7053634040838b0d070e309c56884af0a02017411b81270585107e05589d5092e12bc1ff83f9083e1f3c2b886e319ae1ea22b8c5dd0f8e154437c441f93aa125c20f87bb0aa6177436c86e70aea15c42f786e4883f1d5c1d185531a1a275424b85dd069e1b742e48ab70b86100c64b8ce505260a8428082b506f6107c54846dd8e2a335c36e46f985ce33ca36cc77b19ae1b622eec4db0df10f862ee85fd07c11c9656b88ea8e3b2d2c1e8471b804a030a380c24104451bde230802f03691b5625889d48cdb0b5c1ad4661847a2ed2317c5390ad11856031839a8bc30ec466745d587620c2c16d45cd86fe0d622b0c37506b10f7e2ee83de8287))) (q (q (ReplayFast.packedGroup 6 0xfdc060412982a6025c09483e690f321e44518a76847f08fc0e34b3185922cc2654c47d0a01049e29d856b19ce0f3414e8126994305dc1634c918a5e2f12646c04d0119320e05e82f3078131ee1f683d295130c3c29e83a70799228e4518a8898e7065c22d8bba98bf1fd427387f898af0dec1ce4c558a7a0f4a625c4ef1771261604f82609197135c268823d0a09081e4c28207119531063bb89ae987b2e2c1694c3187a602542c34c2f838e08fc1444c2d83f2068a613c2a7149d1f063e0856a95db0a6c3e08d008c4706b4228c6230ab217d42dc84508be313840d785f10b621146576845097a330bc5e8479195a209ba070c2e705ca1e4201bc0e1006d309623f850a984714e4207898f89f2159a3e0c2c1057e1f042b4489991320d8c44b4985808e081c4c2820d131d1aa635480b1015a199260ac5390ad518b6316856a98230f5455d8342981b039c5be89fb01ad2f9e0a5818900ba0a9204dc09b198d2f861bb83ce956707d45b385cf19b51b3604b810e8b0300942c0449f8d9a135a24dc49f0952126c3f64a2f835a2f8413441b98012000c0dc49f18042010a43bc1f5043d08ae26c822a90b321645178a07039a22da42cc85910ee076c4f8444f85ce113a288c51115652f865b58452958f002c00380be94b702bc05686ac94230dfc60649ff815a1b0a4f5c4df0f8d228e43c8329114527a6220843b0965268e0458ac681bf037c4e649878a3a2f524b9c1f905ea2e4a494c1f509ad12961218c10893f127c25287a491f713f4282838109ad23d603e8213181123c607a826c91b301740e048d5842209421f3c3e7021d2336011803c8ae701042b98852918708c4461489b8876119a2b1c2c9113512261458202890b121424444cd8ac6133429448c99836080a38fc1550e3d23160e4821e91870844129437385a60c5a0f5c37303d522fe19b84830ae60c5a45ec08300cd0b5e1bf82d688ef11ec23b489b866231c243cc87911360c8c53e487986360c7c45647678aa21d9a36fc3a707a11b2646a88bc8d8f1c54344c2950e15082e36486c70dad082636f875e840f08241058207119908264648209130d19ae320866a8c87190c05680af0d11190e32180b10c651d9e2a985550ecd21a645f896a90b7216c4b983651189216e1b3835f1185214e0038316903b02445934811805e0c020eac02d0189073e0e789ff1422073444741cf902207540e7885a902327ac0ed8868901b0a3c0a8828882e305c421846a98c7602bc35446ef8dde207440881d3101920760ea81dd11e11bbe47d88f51039175e2eb86ee908b054c1f381108b831704422885290cf01fc5634859839e07544324709852a1c2241ccc5710b220e40e8895690b323640e98826908f211c43388791252211c433887910b1219e42381d903b6073c433492983a6215244fc3230636227a492c0831233008c02048e18106011246fc3e514b52376002800d05fd0cbe197846087bb23744924143869e136c0a183dc91b307540ee894a909f082c104893c864b125c192884e917322e448c48c191be268c08d892890f307540ee81db13d1215e08d88e0901f2364460480b901e215c40582071021215e104820b10b1203e4078857041a21e2513c5390882289a5edc3af07e52efe25381ad09262d125c5c00d001609821aec43906b92e0e05b80d101f1111629c8444943b129c50e410b82162de60f88d128217003c0858d0a96cf10ec00581f504be2f2c5c3828f0702042c1aa4b4b85ee328259dc1f518de2ca610f8b1780fa014a588c4130c512c2657a82c6960302c431a4afb83da0a22577c02f17060bfa378c1ad03521bc2576c51904c50f863f083e0888713842214305860a0f32065c14501952b5e2198c24871b13641c64acf8882134a55bc44109de134a1aec23909290b5e16b83eb06b9110e0d78442950b07c41474a2789de122a512c00516f128760d68442941b02040c24a098652290a3e0c3870f8127ee29d84190ad527be1c3837f17711e360a9878c891b14e4277848c90c70ebc39b484793de211c43149ef93de07440e689fa93df27bc0eb8a0c907b101441e4169826e05a24d4c3f518bd0fc61f8828e934f00b405f40a383ea0a3414485250146305426b48d59352269c46a49a9823a2352469c11d022e234a48dc4fd0a020e1c2b548e5847a080a471c8e313fe28f40e58a1091c7238c0ec81cf1411238e4fa81d313d511be3df856a88db11b45128a8508e62a4a236c46f143a11b4513446f88e211bc54348d791ae046c08b88e491af235c08e89a89183246c46048bb91c622ea492c8c7124a046449a4921923e0464497491b9262046449048e39236046449548d591c6045c46a49a78236269a4c9c7e513251b460d681a90da11f9625084a70fc9264e3f6849d0fe923d60e888f481bf223406f8992953b002405f4a8188762a0254cc6dd017d2a465698bba95031df45b34a7f983607ea52dc37f0b5529161ec810e80b308b402c4a3180b6018c1cc41bd805e003c17781bc8dcb003400586e493e7008423081ba8473066411c81c09013007c576450b8482071a221c8090a16110a404c8090a8106f601781bc869b0d3427281e309a926fe1bf8354932f149c29083d092cb0ecc1e9409d9a160274007491d88e611bc52d43c7878e0f0c60d48f9963a07120d0c1ff03f6) (ReplayFast.packedGroup 6 0x1f9c29d83f70612122c24c8750891717242e187d90f0e1ae4589829314bd108e0cc8539090a1b2c1d3830f15120de460b839b084601fc2c38c87044112160cc86cb092e12841c985d70f2e22ec29c8439065e122c2488c53154612122ebc6cb0a7e1ffc4c944a18a7e09bc24b87a117461ca43cb81c10d96125c25088e30bae0cec4f987b891772e6c5e686088fff0e541878b9b0816182459f83ce8e531ca421accdf0d310da6250875083330664688853f04de35943ff4199892e1b2c0cc80b3861e1e5c21c80b318710666365830f0a7e09bc0cc8395072610d446941998d960c3c24b87a1134a18ac45d848f06d206640e04435892e124457d8b5908692bee24b836915f6019a45dc30f1176309a3a2c52f0e891c2e5a0870a984f124429e878d101a07c455183d702aa053c1454435886a123c11c880c91770c3c5b685271175269629f826f11a735c461348bb81a61e341e747cd8a76019c5ce841907a10c262a98551061212643e648579176234c42b89a49ab717746ad4d79801635de1d885869aeb05b438f82c296db14f41878b6c9ae70fb41e74d71894e1b1a6b7c00700a130e629e8c388847125c1d3830f1906179c24880d10845356e368850e8e53129c3944b0581a22f6a450cd5b04311f0e3e18220912b01ec10e432582a62c1218ec325063a225419388a08d9712a439145138a1e069436582dd0e790ed628983b482f305e40554d6d80fa2e426b5c8f7170e13d41aa4d69834a143a6b3c7e103020b0a6b2c4a10fe3136c3f847f38a9e15443f947fb8a9e15443fd4d6389421fda5d4c4a10f731afc66f87b88f4301745d446ab895212843d044658d561192585cc1716160e6a6b0c211170d357e0ac841a9abb2f3c2304d5985e2356207cc6dd01f1356e65a821c9ab3125c3cd84610a4610fc59646f78a4a1bdc2314d3381f2345407b4bdb887a33ca0c4c05f00c6062202ac00300a906860d084d481cb039462a410d87f204345ed4beb80b6017c20d46ab8d560d125e2c2191a6608722f5c52d080a17aa252c17d09492cde5a08beb166d1ffe3ff8bc48fd7153c2a887ea998f14fc6634d578762108a6aac27114cd2b1610e8ad31a65297e48d856894a30e9c211490180ba2b122b7c53909de15ba47fc1050fc123f620b8066915302343df4899920222641b1835f11f92266528836711fd205e44c88a906be0d9c40b49019202297c1b28a528adb1044280856c931f14ec20b898e9aa709c41634d518dca0bf25b9cb73043118de0588636960b0fb4087825f1609348e5b58d229a9f111c2f04c1f96f62f2a365c6cb183d353629c8c2308dd29fe1e18a7e9943080c4728b95847615a23d5c4410f551c063e0829f0e021f8465043eb8a3e1cdc1f58b9499ef07d467b89289a9712ec5f14d4988b214a26a3cb7b0a5123be27788ee85430a8427b8568989313bc6244d458826325a6a1c41307a1350625b89d499330a140884a19810e326244cc8991025252e4368473112924f618f8a189053252c41481cd12792fee18f89da8ddf2fec4af45c18b8204743774d3f87b20d524fbc47313ed34f62a985749a77137c56b4c5789de32fa475c1d710e522c6294828714fd1c063df87c086430c8445888eb1519124629285210a4e12443808434914f134426b823d14fd0e2611d8c5686430e2419088a68ec30e443b049338962152a468ccf90f3d230636e83bd1145064621f819108c522e646088b88237234408d811912652346463811711d12306460811d022e234269cc1330156044a69bc5670559338e01081910d5623624e8c139028a27421f5c3eb06fe1cda543c2490e051aae6408a870d563202596cc0d07811aae01086aa950f338c0c889f3804206ec21c89f28d57064459643718d5603221b6c36f06e20db45434ce3867a2dbc0c88c81066600840dd845d09fd279e16588f706ad277e01081ba938b279c4ef8473138926be21d8ce3119507564d781d508cd34d64948381179534ce01381ba8f8b1f143db48bf889207cc269457383ea08720e1c337117e120c006857300ba070a698c08b06f60e62697c2bf058e05ec2524d23886606b46914d2d888e11246064d2b85360a22679ccf31599236646c80409a5302d40994b0194b62c02427c84f118d349e045839c98bf317c3fe4d2583ea23da67dc1ad100e127467d4d23893a114a690c0e9030d347e0a981109a3b1df45d14d1b81ea01040418085149130d661a8a9e9a330b243994d1581022da2681c52f09421502335c26f01ed033e1b680ce8c83190433580ad0d5d33d6005800701891db626f876c99e71ccc43a4ce389e62ee2203c797080d0cbe19a832e87bf04041ef8b428c4300bc22f86208d231a44347469b866a31c2348c69b0d21338657f81d499b70ebc1e849ff93fe1a1234dc2950d351a763b180b10d39335e06888748e131c243c14cd18392070c12088f68e5b045c3964cc78d721edc66f87ec8d8f1b1c3a64c578a42149c4644bf7882e2fda606c0b7017a003a44fc09518190c86190889e83cf13740f348678116315a404c42910cd03960728808891b110424647c380fe2ef2038c2a10f8500de03880368333066457c4661853a198226cc3f519e90e9626c83a4834706dc0d14cb1836e2d540dd4caf80f62ef258cc3ff07ee043a092c07b0249228e0158b1887cf)) (q (ReplayFast.packedGroup 6 0x1a6439181f5073e1c3c12d8c35022e09fa1f1c3fb127e22a41cb83e30dea1b8453a839110012dee0b7817b15452d965518bd696b3027c6674b538822019a2f7c3b30bdd2cce59d802910ed17be29d85ef199d125629f84bb087612522e4c53d0f3d0ed61da85c8965311f41ea8bd6929b1e145c8805d040524fe24b8c7d033120b64a6882d039a24fa30ac05b0c29127e0f9849e961711e443a4769869e1da21f5c3eb170d2c2627788f696031e845d1466f869e19ba543caa5196e0f42092cb8f024a03d23c5ca870f151fa63e4834f0fd12bee22084ef091a120465f4af3892e12343f2434587aa2aec18e83450e452bae0fb8066954713dc27a8066892b14e42778a5718960f5424a4a9f9836328252ec29d09f5295e27788fd84722b3a454c4e30da50dd61738d3a837306e447e434186820d1c1ba8a5690d322a41614719892e2e4c0cc456d80c2018c14f856c8e07138c38146618cc23012317c4ef159e312431781ef14b90c8638c8869064129ce0fa86cc94df0ebc6674a698f9e14022b3c3810acd298e26b84d109ee3012490cd6b05962e1a35ac3b30d69235e46b8921118d297620882a492772e5c49d4a5b854a297a52cc9bf0acd274e26984d5088e0d5249dcb390ad5026e007809b012a0f42425c351101713d426847d79676009443b439b86960c341cd474389be1f62384c84f12751ade1c388ca8cb71c243a1415f82be196c0b286b68d47153c2a987d68cb7196c0af86a28ceb212c4e9832917f518c63188c12889f0b9c660844e85570a2440682aa840f0c0c57984d081bb081c06e880a8c7f19d431f496780c6259a1e5c0fb07960d0a326c3b11935147e06f864c85b7147c28e82da94af02141cd4a5389be1fb251ac05d00be14120f2c54f03c91e1659482188e271cc438982950e0d057e0b0815f0f0919d633a81630cb513065378a35098229ca51fc4df0cf1287e5388893064629b24e4c733132d068618b89c9060601940d0464d8dda193250bc14f16a60a2a20fc53b09ea107a2aac5530aaa1da23b2c5530aaa1d92509c2eb06160d1a504cd5f079d280e26f84e30df527ce1bf856687af105c1eb49a585c61eda3d7c2e30f5d26364c683d092df016c156486f8a7a108424a444d90de220a1adc44d00160d6a4b5c153079d1036218840d1351215e42b8804925f14f45758c30923f18241bd88ba907311044b545c18b8220e208cc80f100a0c7c46b88c7125e046448f496b8f1e355c0074969860627245eb49678b56232a498c96712d60c7c4b7486986520c8c51f4831906220ca42dc85b10d225a2497c92f063e24c2413c8250396209a216c42d17c20e624c6c0631649261e09782c290af22e40e68856927b0e44339490f8472309447b47a790f21c8a3d1c7a70f4523f663a8888914b23ec269489d913a31b445248eb847a07ea444cb7b09a521fe5a48b33058521f643e8c5d10c207444fc487d941623ac4f6487190c228141918a028ddf21c40e886ee90e3254c06e898c8c2710bc309486f94122922436c87314360ca45144819903221ca196c87314420c8c5144015802a0cb240cca1b063e28820c2c05d00c206120fec21103f920561bb8d26865b21c4436831b10dd005600a83290646285a00ac93d143d004e00a8013118d0cae409881906362052190c87d063621fa18ec31d06410c9e19588fd065a0c9c44448fd911e0ca452b48d3810a01122d2c5a514a91e9e65687a68c37019430d48c9846e1402445ca5d142611c453445a5911a0c7c52c432b94c6222c1958a5283c316940f047c78d7204043e3472d86be0d9c487427d84fa1cb45a1442789be32721cfc427073e2a7a3ffc75703321ee62a884db14e91e061d7853b1a850ee628b83b88e7b13b45d98220817702ec606872984ba07c4366c28f101a1b32256c15f0cb102ce25680b28d97087c66582208d6b112c66746699602296c334469f883223f2338c04d00cd196635081650d6916662cc86710cb21e0231cc43917b514462848510820712b4081462b895a30e20a8c151193105c620681708bdb12c44c345578a762fda1c4c2810711127e24f84d280e30184038422b8aa208aa288c5570a21166634f863902ca1aca1dec53d061e0e9c2c342cf8a520b3c1de85988baf06642a1451380160c4c6bb44ff833229d2250c30f0a7a0e9c6188bdc89231e74584448f976a105c3df448b8536297a0ccc4230eae154424b836909b606641ff85130e5d11962058b9b057210c21ddc29b182906661b4842303321b2c24b849083332ea421181990d96125c21c830f1872119416e872f0d321d5c05884db0aa20eea0ccc199091610d437f848f19221d42248c43917a9123e1fb8d048917066437f84350d96125c24582f11ad21cf2245c1991ab503f60bf80fc886b10d4397448587ee1cea0ccc6cb0332125c0598368833306641fd87288847129c3a4439387260e543df8d4d082213ec556419983321b2c29f8497084602cc5d48d59074e2f7c138898718620c345854423833214fc39483a70f42108c29d84851192122c4c944238d961e8429f862b0846264a245c98f182e0e6c03f821c890b1e8414d8d0116ca0de460b82c288470c3c29e849709fe123c291822286130de41bd8d36833312141fd84850d96125c0cc82f10bda11a46b28d6883331e8424281990846) (q (ReplayFast.packedGroup 6 0xec1e789650a4201dc07880ed012e02d4620822f09fa023c19dc88b141d023e04787f4845f14441bf85ab082a1f8403381ef1141023e201808f03320694459870d0db21d52047c199058a0a4c2d987f680ef0ccc06889650a420f3c1d9803b01b217bc19d800b19c6029c3848511123a062c3f8800b0766259429080a70e12023c03b812b0bed01de27e875b0332271403b8a2b152e11cc546407788da0db403b8915145a08bc2398727133924561b18914923b0ccc27e8a0f11161fc63fa87f30fe213fa445c91d11152f265c98ad115271ffc3ad4a838332299a1b2ca83122a0d945494bc7837e226200fc01f01e2030a142c2850e712d7e03a8b5e8d0b0f541e644998cf212643424aa183222a825c6c53319ca2e342b441df83be3222352c9b30f2e12c468b465d809e088231bc6370cba02b43524abf8a0a2a8c2804a8b8efa22821c0c1f510f633dc0518a8b070228d455f88a0978707d43e543b98bb20ee2271c4e30ae92efe0578c2897532dfc51dcba9086228ec5684ba988622b442a48a9c956310c44ea8a3b159214cc54ec3cd079e0ecc0a4475f8a621d7a120c47f0482306251dcc7116fe14dc00583b102920f42384c3ef137d037606e820d841a1c22428c00515390c8e4ee885106462782390c4a70e91125624a85428df706b437d46fd8b0a328a37dc1a90df915662ac8cf10a8516b62e78b33113508f614d85ad0ad2340426e88c900ba08f4161821d025e2af226ec5ad14bd131626e84c48b5b173c29641e78492079a12bc2571561079e0d481e70b5a1c822e3c6fb0f0d16fe0408ac084fb171c2dc85bf04f9074e5338a0f03a628ea4e1c9c713c6074c4e14ba3836606c400742919a0e0a424c2c19513092e7e294845b190d2d6e1e983cf075e2faa547c14f02651e0e10f822104622a3a32cc33d0f6512b632c8161095a1e0a3a1c7870e861ae25a3c02f00521b2a0ffc0ab03fd2b761e18adc8bd70a6c2f5852c968b2f64292892891a30e9c17782f711a1201e691880696770c3c29e8c30965728945f74b0580ba2e7a2c1c6dd0b052be61ff8bbc95e7052c0a68c96954f07bc10f4a7980ca2d6a534cbf5161928760df827f00891cde39b88ca87830eb41e04a11846a2c3246dc23f0a162c32407c37b11b5046e402811b0646203a37ac3910de927ae1bd8ce4936b0dec28246058c0a0b1a4d6c0a71a8d1bee12486fa924713c447b48db94d2339208dc11b135a046c46d8922915f226c3654329865222ba44ec2bb11290ca644e8323065229e24d9c43f0362119a4acc52316960eb244ac895114124c61c285f6909f2b4c25948039006150a0a1c43702851f2e21d88a489c3153c2a987ca835f13840d7420d918e213c1068958906324c44184843936a26cc18f884282bb0d44175815c92670bf41e047e3886615ea3d2c7e307221e92259cc1b0f0906be2a781af12650c76259831c935f07c457c494d829a1c7217fc02305fd1ade08987ac8a231adc26844a7894e1442499c57518863352451cb2b058121de0a9814f07a1159e508856690971f1c45145eb8bd615ca288c51100391f1e0068ca48f271f1c3c9483d956e08e424647c783f2344a3e2c29b0a591db6005810e8a230694288474d84b61c3a2f6c25d0bd91d0e0b187d8884f03f421346d7929a1b2a317c3d907a91836477862e8bef2e3c5de83428bdb11246164447888e212a2efc5ed126516f621c8b048ae301944d7401d803a045c2b8853f0332264c52b8af28ae3109c0d685118a22137c228452d83ea028c6314427822e1d221afc27102f60b0a1a6c7450a85007600e81170845073e17385f6803b007407ec4df143900763a6801d07fe14b42a780fd09be150a07ec0fd003a045c3ec8b450c1e174c3db835f0ae103f61fe801d822e00740e780fd084e2d143068aa70c1e177c2de8c9d0fce1d0c3b683f713d61f1c41e8bc7069a2f4a0e7c6d7084e073a1a2c9291a6a0d520e7c52d0a9e045c6638543022e1f9c59987d717b900761fd801d039e19a45df41cf822e14b42a78543147e323c3db401d822e00741fd80fd884e2d1430785b1193a1db43e286b8803b1b5c08b8b47022e14fc6378b3b16661f5c43b824d000a001c00e81c101fa12f463781cf07ea0adc1a28cf6968f14b42a7896f8fce150a3f7c05d0fdd23fe2f384b48fdf25bc16145eb83ea33dc146887b070223fa07ec0fd07ea304415b8cf686bf2f0c2f5835f18d51b5e08b86d7168e129c3f74b4794062d1a36bcba31752110c36b4ba997461d3608b874c82eb0b0c0ba82be9747327408b8a028f5f0b943d7458b9716162a1dac2e307692536012894c90030e9c59643b5876a183c2a0850917910ed62e983b48f7315045a28d0e83ab1b740ea47058062003a24ac4e30e090d861108caf058d045e08b83ff022e0d8421283f91a0a24fc53a442589b61d5a1b0c93f11360b743dc8801175210ec1b0849f18fa2e8c24a43618e5e1d0439d875d084a17ac1b08c9c9753200444d82dd17512ece21d8b2918ad2ea6397873b115233b25d1c2f5066217ba400c3f9022d1ee61fe81168dc302c46158cb30a81045e08b843487c7104c379439f875e100208bc11705e2226c49f87b90ead09fe0418220822f24fc2a3860f0b7a0f8c29f88e705ee1e141fd8741022e0fdc39d855314e9045e0f184db0eae) (ReplayFast.packedGroup 6 0x1d3c666836c87230ebc1d885230a6e2dfc0b68177153a26fc2688aa30a210b3e23584b7059e119c32c87ad0b661952167c021004e1954547874e847b14dc0e9c583059e119a0d3c46b16fe14dc2a584b707fe1a941fc823d057a0adc12681d30876173c0d387cb0cda1cdc60383b10766018c00786b708cd074e11e824d16fe0adc135853708d6074c1fe8655072e297c48d8723006a22b445a83910eba32ac39f423d88d614dc2a584b707fe1a9432e823d0cdb10ec2e78529171609844b4809f12c919761d883b317461974007423d96fe11ac29b854b096e09ac1ff86a5038a074c11e83d10cda05b40aa82c28cdb035c04f852908b621f211ecb7f08d614dc2a584b704d6074c1fe839707fe1a9411e83830b0e2bfc3d3423d87f208f46af841b029a0b0a11ec23d1942172c10e87bf130d192e5bf826b0c961c8c33683ff0dd519b601a8b7f04d602bc1fe83970dea1c0a227c951118e0d9c4a743e196fe09ac568849709620ffc3a4872f035a10cc32a84df015e031c5b5844e834f27ec5da81a707c10d6e336835a80ab053c59280d700aa04ca225c0090006112c3cf46dd812a33cc36e4097856e025c02e8a5e8ef70cc42c3477397961c3a3b4cbc30f96301c1638b35057d19fe13a86e68933126433f46ef8dde220a3afc829104e075c0e88938846f08dc5084755874e30c239ec9c71322036c4af43738aae0dca386cb2b17b91c2632c8c4717b91c0e4568c4712ed113e133851b089d1bee5a0876a8ddb10ec26987cb146a2a2a371cbb711051b7e2418c8083bf127412481ab03bd0ee605881ad04d228bc1dc85b68db31a7c64b462389be188a35fc43b0c9a25a2342c02d158e02fc67784590db90f8627b83e08d071164468466f97fe158c672464782762d7a28fcc2515410eae64088c482bb0eac0ae430980c60c22162c2c50a3d0c961928d1e824f049c3144607867a1cf2216c089085912365d9848c8613019418445f180b6359a2ebc2e30e4516ce0a7874e8b5f238444280448abf32f43cf412b90120872051c1f51a020a6c2f580a302560a32297c4ef156e23bc0f78b8c83bb13bc29c8c8b03b9140621d800705ee2d2c6b5889b180a298c032835489ff14ec36f448b9716353a231c3fb0b5a13fc17882f709760e5c3d2878508c607b428e848b18be13f41388a6489ff0fdc1fd89b308ce239c4ac85250a3a09c45768bdf142e0f443c6871c84a7094c2d6449587ee0ffc1d3800b0b7a02dc06884950a4227244b244958016029c294884502220f3c0318ade83c306b412485f103c1004e0098495118e20bc1b38832892b005c00d8812891f2a8c60f4471880a181a236c239163e0862221cac919ca203c51d44238cde1a0a20ac77b08c50fae3b4877286ff14c42af436d95522d4463f435385320b0a076c1ad01d90cee0c0817314ba308c03342ed861e14f44b283bc83bb13bc52e8c490a720772129c43b125206c40d98b6706a6003a117c1ed052e0a32111c53b1a121b74130829b0701079606b809f0d6907765848a7f0f55076e4a38955039a20da04bcb5d012d0766431868483a727c450e4191818e17e42dc82630a2a1142076c1a90c8d02d63a486d3016a110c21180b584a21e2c0db86fb04de27d204bc2530f7e16ba047c1c70a72088a03bc077011e22dc0eb8a06811f07740ec886480ef292c44381db13f900f60a38a86807300f401c808f066601dc075887508c5023e01e846880ef2b441388039807a01dc01c846908c60ccc66b8bce80ef01dc01e89ab0322071203bc03d00ee233423440778106238a01ec09708ba0bb4199803d007601dc671862b15a20bd45d1819301da134c04780b50287123c314408f8326134c3ad81430ff6023a0a1c1990dfe1fcc64e8d11092903b604b8ad105da01dc01e803b17460bd40c9819508ba0ccc671862b01da050c38f8243157e23ec20f8c791a561bfc3b384ff0eb5050e04b803d05da01dc5d182f50326065422e833319c618ac568828903a603ac1e78143045e100c2728d11115207946b1880282870f3c20184e50fea1c0c0a1875f06d9050e3fa8c79199e0fac1d0814283a703b403b809705ea06540c98ce309ca2b44176803d17461174199862b06761fd40e9853b18f2333c1f5856b0742100c0a1c7f902861f520e9c19303a50db60f287fc867706540c9828903a608be63c8ccf07d607ae3b386ff09fd074e47d84fd00ca1df469740ed99c6025c176807717462b44137825103a502d612887ff04de1fd43c58a0f147a11c451c409780ee00846ae408f8dfe14bc2eb403d80ee00845e7846100ee008401e8bcf080e017c02d805d0f3a2bd40df8ce30c562b4419982f105da0bd40ca81930dc602d451a87cb13ce023c3fa8199012e07ac35480ed12e907ae1fe8d3881db043c354897f12ba258449b8957124e04dc0f5408f807a28d404740b5837e29bc6b58501117634e4138833b0d52258a03bcce30c5600845688bc9066611742f78077016a03b401e8273146a0cea076cad119c618ac5e4845d00ee02d419985ef01a20f3c46f851109fa09bc19d40b5866617bc3fa87ff016a03441e788df0a2102d6010803d15ea1e74139855d0dda1e2203bcbc908ba0bc4671862b15a201dc57a879d1aa5025e1fa83f90fba1afc33f81611385023e138833a80ef0ccc2f78ce301a2))))) (q (q (q (ReplayFast.packedGroup 6 0x376293809f171605ac2c340cf815214dc5bf826b013b19a404bc3a717ba0f4c68c83d080c302a45bf826b11b6142c0e4819b038a08fc64081c704660014004800d033a0a2402e806100ca010c02880d70756187c32086a90c86134c06e863d0cae10dc27384c4808f14dc02a8b7f04d6011c0e4819b038a08fc64081c704660014004800d10a20a2402e806100ca010c06b831707a60f3c1d083af080601441d5820d012e2af43a740978cae18cc1ef864480a3086402840478a6e152c02a8b7f04d6069c023823d013a025c06781010b0e0f4c04f81228203199c29b854b0a4e0ecc1d3812116fe09ac0958b7f04d614dc11e83cf101220c439140cf812e2dfc1358537047a02743af80cf0b0e148c3af854b00fa12dc5de8466819f000c58b40978a6e152c25b8b7f04d614dc11e809d0202033c15b82bd012e093c126821f0426161c0ad83af00c60e6413c8857196e25aa13cc6350e9e055c21889790d25084e0048965013e04dc0a7843b0911025e5bf826b0a6e08f404e8101019e0af42a58b5d0b0a056c1d98137079a116421d809704260f941fa89a310b5084e21d82d9083610a442d415b8b0e035c1d78aa50e9e215c31a40cf96fe0af41358537047a35e42a584b708b604dc2c38ba3075e161406b8aa5019d04de1d985fe82032dfc1358537047a02742a5875f0202056c10983cf079a149c09b421396fe14dc135823d03a6084c3bb8587172e0fb406742138a6e152c22d845f16fe09ac6bc89b3036608741618ba30f3e08ec0ac85ef0559074e29b8c4482b714dc5bf826b157a2a72067c74f019d04de29b854b16fe09ac09183b30257052459c82c282472e7c2c34101847a1d7c02d810101ae0ecc04f8b9e8203016c3af83d30a4e0ebc1d38aa50242048c39181010c69048622f8b88820320c40448118813b23846278045008627c402d80810006161c06b83af154a0274067c3dd0c69027639e81cb1289011e29b805516fe09ac04d81d3008d026e56380c1062e1ccc1d3898c808f015404d81a70a6e152c5bf826b17ba04040a783c50792033c04e80470256056c09b8635056e199c109882d051a195c5a185b70b36048413c895a813b2dfc2a580cf04d6092c100814f06060fcc14180090016027c29484b708b622bc3af82b701390a0e5bf826b01ae0524031839908621002067c26b0506035c0a48063062e033c61e428380161ddc18b8b5d0ebd092e02d805f16ee035a0adcb7f04d608041e285370a9604ac0ad805100fa04da100c003000e05ae37c80d682b72dfc135812b078a0f2429b854b026e0adc333824d0426325c25b87cb123620d40e680350f46252209bc75f05862b4c0138b390376027c30c412b829201ec00180528203069c5bf81010e9e0af4091c6ef03a220d2080c05501360c0c5bf826b0c6a040415e875f034a09a42db859b0246216c1bb8b748247056c674410196fe09ac02a81a70c6a1c8c04d83030a6e0abc080824b0016001c1d8831105a60f4412c82650b6e166c1418047059e0d6c0908123026e08043af82c307062aa410a85e9083a04ac034816b089a16840e885890c4e207a100c2b704010e0e1618c591abd0d6e1e8872307ea202458b844d03a224f441942cf81fe0482141cb7f04d618d442d83dd0506054c161810f01160fd41ce424b96fe09ac29b809b0c6a04043918ba7062e1ccc4e4806307a2336c552828f05160adc3af844d042a07444024101860604040238c3d174e216a100c07d05160a344e482131add040632b8b430b6e166c61e873319b604840808650813714dc2a58b7f04d62e84164805f00c60e0c04d820101ae0f4466d83a7154a18843af82bd0e9e18d45de885684030ecc1e8809f1a92321204dc851005a026a0d3c53700aa2dfc13581a704020b244a986dd134d08065bf826b0a6e08f44a941a780aa2dfc13581a704022064391423d8eaa0302100cc4f188e234c22741a7834e074e022804300be214a0d3c72310da2e9c5638952818714a422c893280ab030c02a41798292027c3c7416d888211f41ea84d0819f16141a940c387fa2c6c39185370a9612ac5bf826b07fe033c58d83970a6e152c25583ff0e4605b43db8597018505b639182f90bc5033e33987d90f621ebc0d68bbe80ab01543a840c38a6e152c2558b1b05ca0ffc1cb82f914f901561f0846b16fe09ac29b83ff034e030c02a8cc918620e443998b2507a101561fc83fd08d614dc47c854b096e033c02a863907a60f44294873305922aa45c5889b015501565bf826b029e04cc0df8055058605e459c40558b0a01f402a40cf96fe11ac29b88f904d6152c25b82b9057a05b42d780cf01ae05e63bb887c819f05dc0b68b7f057214dc31c871d07a60f442948bb50e662a8c0558b8a81870f840d3864b08d62dfc13585370a9612dc1ff852307660ebc11e835b059e074c15c82bd02f210b43ca85af0186033c0e28c811a2e119a067c6550dd21bbc1258723006a210443988ad1156033c41d40c38a6e160c061871b000a08043bf41d388d62dfc29b854b096e149c291826b07fe074c5bf846b07620e44167823d075e0ecc13583fd1a7206fc3a786548723018c2c283171ae90b3e1d98b7f04d60f1406b85851ae908f65bf846b0a6e152c25b83af0766149c291826b07fe1afc11e8391059e010c5d586551136) (ReplayFast.packedGroup 6 0x16620f853b08de050c27b869e80ab14ec1d784130f022c4463c8d010ad60554185830d021a035c1ab84cb16b1011e09782c6808b06540c98cd915f900f642c823300ed00de11c8233043100c604d823c805b2e6c232829f053a2ab2012c3a70b0e02741e94019803214d42a584af00aa2dfc1358037007a00944708045188e010c4f8805d000a25140e0810112a5009629a854b095612bc3918b7f04d6144c0238b0b00b20e9c1e8803107ce19e401a8a99005a00941fd89bf072e205a018c5350a960e9c1e98483095612bc5bf826b0e1a00c433c4059807a14d42a584af0e462dfc13580c100b200d441a405996fe09ac29a854b095619e2023c03d0a6a152c5bf826b008e030425584af0e460be44d2896c808f00f429a854b095612bc5bf826b0a260e9c1fb80470eaa227c497816d09c209643f38ad4808f2dfc1fb83fb074e09ac0a7854b17ba24cc3868a25190a00a40a48b97127621fc42b81db0d7a1acc20286b0807b14d42a584ab095e2dfc13585130152198c5ee83a70e120bf46428587005e00a424184790cf200c40bc814f10ae1ae201bc01900aa00dc0d68b7f04d614d4289854b095612bc01e83a70e12011c0548bdd126600bc43040478e4606b41728709008e180c342885c808f1c34412403d835a2dfc13580c10cd2038417c882f13e2250201bc5350a9612bc5bf826b0e4600d432a4031818e1d3a00cc04700aa2dfc135853715a22fa401b803100321d544288603066e071402c803c818f0af443e40c3976204a41e84059804a2c5c43e403d808e00c4568853716fe09ac02a803700321d5419883f7158e0c341aa8851038a0cd419b8be90c0600f4502872d140100f640b81cd14361cb45144019874e2fa4568853716fe09ac5ee8331067a0bcc47c80cf07a62ffc2c38157190e00f415e82b7162e215c41688c7128a006434582050fc20dac061813b00b1030e49581cd10450166036804912a601642be4031806e00c4023870f17d22b4424b8749168616d42fa8751035a137c063406389be1d22030c5b70bb20eda01ec009190e07143af403196fe015413580c1006e011c5f48ad10a6e018c030803d0062030c19b8331066a0c2c18680ed05720af41c0875f089605240908123021e336c1f7860b10b5048e1178bc102b504860a68147132e0a2a076cb7f04d6030401880c3061a0c2c568833506620cdc0308be90a6e03b41c082c308961f84095819a81db2dfc031826b01820adc14c8297169e1d7c03381a5190e023459c80270e9e307c31d86650cee073c33e40c380c22dfc0318be915a214dc1358d7901860adc0918c6f0ebe112c0df8659067e2ce42c3885b05ae0f3a061c53716fe09ac1c0816a80632dfc031826b01822fa45688537036e00c415c82b70ebe06fc19b80c3019e0f72061c1b70d162512018cb7f17d206dc031826b01822b4429b803105160a240a786fd01860b0c3af8337141a02040b583cf08122baa018cb7f17d206dc13580c100c2018c56884970a6e149c12f80310b0e0a3419b814f0ebe0af43a786810cee06bc324406196fe018c5f48ad10a6e09ac14d8d0100c2351458681b7064a0a340188af6807b2dfc031805504d6030401b804715a22fa429b80ed02420e0401e816b066e0cc4185830d0ebe112c3f0819b83360a34144814f02a6265a0cdc1f111ea1c120b5cd79089605aa01ecbe90a6e2dfc1358c87007a05ae2c38527075e0a2c65b8d72807b0e045688be90a6e2dfc1358331066a0c3409582c302d6149c1d783c3007a0a2a0b5cad30376009c0adccdd10b504ae3f081fd101a0a342938876824301540238be915a200dc5bf826b018203b4031853705720adc14c8121190e1f1c0918337066a0c342f4808d004e08540dd8d0709b20e7c5694123990e2ce42c383cf075e0fb457e8bef037600841a183790852357a090c75f18de06fc32c833f066e13f42278ceb0203072c4af40ed97d203b2067c14f019d03b60db86d11289033e63d83ce81872dfc0db826b057a2d7411888bd0e9e03b44a240318a4e149412f825d0b0e0cdc198830b0ebe1e7c47a803080c707240cd8c2e806f01545bf826b015200dc06140618a6e0a6c2968d4500e2297a01bc05516fe09ac3348b7f04d614dc0238ad106620ce419e805517d2018418c83a705e62ffc1e988df029e23e401b887d162e018c0e6881b11560d8c45640639452288c1b188f2806f2dfc135887d10c226c415e8037137901860548c870cd20e9c3bd8bdc808f01545bf826b0a6e152c02380a900c2018c061cbdd0cd1018e22f84b680c302a45bf826b00c6018403e8669177a2f7204ec09f0185018e054853716fe09ac04e806316fe018415b853704d6053c067828d0516149c04f858704963022067cb7f00c209ac03185370a96037425b8b7f04d6238405485370a9616145ae80d700160ecc06183170c6e14a422c887901160e62031cb7f00c20adc29b854b04d612dc10f80cf0202037403187bb115e048421d852900060ebc49d896701ad018e5bf85370a9612dc135800913662e5c06b806317422ffc33441218a6e152c25b87bb115e10ec10386e5026e003a080c14f03e20a2c2938525013e161c23382010e490186054853716fe09ac04e8b7f04d601840808003008621f2061c3b30016000c0618bdc8203035c02d804510f9)) (q (ReplayFast.packedGroup 6 0x305c44c40c39146185444c40b787fe2f741fb803b008a084457a802b07f6061c5fc8273158e3144608809501be02745c3812e813b09cc0c387ff0846031c4e54045807602745fc803b09422f741ff80451ada087c0e483fb013a0fdc56380b707aa26fc1aa80cf182102de6b6811101c2022c2c7409d808a0ffc213803b09422f741fd8019049e2e4404e84b50b1e029e1cd8346813b26cc23188ae808b0ffc01d84a1043208840e48b8f007b1b9c5fe801904e21b9a01dc3a707fe320c01e8bdd07ee02dc01d80fb014e027440089b30e52030c3ff80450f0a048429b853d025501160228cb110962e3c098860b0795030e0718cb1109632d430580c281c708840908b91025a030e29d87ee813b0c2c06087c7044204c404e85f6814f038c187830d06160e9c64183ff162e00f45ee83f7007603ec05b80a70032093c46480c3084e06640a18ba30fa634444b740c39002050c4d98c5f096a264c1b240a7874e320c1ff8b17007a0424071830b17ba0fdc01d80fb016e044429b8be916fe212c06180a70241044613788988213038c18683fb182d038e084803d17ba0fdc01d80fb016e0e9c1fd8c8307fe04440698cb701ce038c60b8b0106f60de431488a3079a0b6c053411182120fec1e78379182d04261d38c8307fe2c5c01e8bdd07ee00ec07d834301e2226207dc56107aa17341ac8343019f0f3c02f8b6280770fdc01d80b3801a033a01dc03d17ba0e9c641803b1a5a0fdc1fd83ff10020c2c0ae80fb0166226c11186ed03de08443b480ef1732282416140fb807a0fec1858bdd074e320c01d8d2d0baa0d0400c83ff01f62e6447f40fb8f8e042201dc03d07ee0e9c01d80cf165900ee01e8bdd1a5a03ec08481a516fe02a41d383fb07ee0ffc18585d50682125c092803b16c60f4c290852b0a7629cc1538110824b00f41fd830b17ba34b42ea8341092e057407d8109034a2dfc05b80a9074e320c1a181310c2a1e8460b8573054a2e2c6a38d090a5604460888209149d04462498540821300f45bf8bdd016e0e9c1fd8c8307fe226c3eb87851a5a07cc400826102120c2c2ea84b5068103ee01e8bdd016e0e9c64183ff01e22e642f38d2d01f6226c3eb878503e620041308a130c9a12d207dc03d17ba02dc1d3804584de14dc5f4884a807b0e9c64183ff05e20bac01e804507f60fdc1df80cf1972179c07d8125195e06244808c0f029a2b6c570841b0ae6088408889ad066227540d28259028203f43a2870b0b72185c3f28540828f1f942a141418aaa294c61b412581ea03dc19e879081f70e9c67383f7007a0bac56683cf132e04041ea830d1a1207bc28284d0819f112407d4045808a00f417582f1074e320c1ff83f7077e033c657814b057622740bd857303de016415640cf825e1e140f98151001e034407a87a9019d01161788019007a0bac16e83a719060ffc0a083f7077e0b0c097824f162e0164213804514a61a8c5b68124828305ec0b783ff195e00f417582f1074e320c1fb83bf008a04be0dd819701f707cc0804045954e2ccc63b80670222003c18680d10f520f4a01ec2f1074e320c1ff8045084e03ec00c803d0216002409787848257078c0958c1a825f078c0cf8c1b14a204ae29d874b0eb2317c11541258fea048e4c98ad70e95042e0928784807b03ec00c83ff008a109c01e82eb05e20b741d38c831a16344c683810b196e078c0f885e7001e1ad43f68c5f13260e943ac40fb807a0bac1d38c8301f62de41ff83f718b603ec022803d05e20b741d38c830966109c29b853b0a7a04ac3fa40fb87f6011401e82eb05e20e9c64183ff077e1e1409180d10bce049422580fb0a6e062433541258d96080c02e8bbc81f703441d38c8307fe1e146858d0703da049430f82210b5219aa022c03d05d60bc41d38c83008a3254689404585e20e9c64185910a6e14ac1fb8767034a0bc402287bd01f504ae104826f149a1fa440383ea81f714f429b87f505e20b743f1874a808b1d9c0cc896e807b0bc41d38c83007a14ec2c883ff007a0fdc17582f1074e320c022830d061e0cc419980fb02560174582824f011e211a095cbbd0f9a08d411d821a81f714ec151844b021e029a022c3ff007a0fdc29d82eb074e320c1e980d1196e0114053c00f1a0e2a12022c03d0a760e9c64183ff153e1e1201ec2eb007a1c7c02283bf074e320c1ff8785167a0e2411d82ad03e21a9c0074045807a1c7c17883a719060ffc1fb8045079e32dc0dd8ba503262c840a088a0808b0fdc1fd871f074e320c1ff841b0c3606ec6438044807b0bc41d38c8316620c3c1988333007a05c40a5815902aa03ec07a83d10a6e264c095403d807a0ccc18682f1074e320c17583ff014e00240ca819316320a3c5908141177a32c2095c0ef152a1d02053c3a719060ffc1fd83f7181a003c20d80d11706265c07a80a70c162ba4142821c807b0ffc186803d02560bac1d38c831a0e04bc606800f01a2029c1428784825f0e9c64183ff03e21e12095cb2102822ef45f9821a807b109c186830f0a0e0ccc19883a702b205541e8853718be00f2091cbdd05e6003a090c6d7000a12ca080c4d30cbe135a076c8670f8500fe627827f007d0386213818704ea031c50789b9039a2122067c33312c9031e0af863e818310f436d409d80f20d0a04dc9af015501de01780210685) (q (ReplayFast.packedGroup 6 0x44455141218816047e5588608822301fc2b9410b8276089c5918646821310545a8410393e21ecc23340fb8366045a076c5590a1214542bf40e395fe345c13040e18ec21daa01bcc81006d037e299837281bb2bcc208843081470a6c05188ef070103561818bd68193162c1aa4049827202440648b270b1a16242bc85a10092091c0b340cf86361c8a063c53d18a5030e05689de817f0a7c12787bf1546134c26a851d13e502ee25a84bb08be0d0a05bc8a914e9029e3a6826281470a6c2f581f518c621ec026828d02a62a8a04fc5ad034a098c04cc259011f094c559407182062dbc315405589fa012e0fa86ec807f2f640fa825f051a0a8c247403187ea3432012c53f0169002e50f872280070ffc0128003005601c427783f700160f545dc400b956e13bc29d8a2706ba12f2001c025011e122c1fb8003001600fc0258c0c8007023c01280030056122c29d83a7006224cc04b843b01ba3422025c449093d00fe0018025011e122c29d802b074e24cc4278054801700ac1fd802500e2023c245800b007e3424001853b074e2f7442786dd04c100fe21d8441089227a424d880104e6061c4e780c701fa1662001c02b00e2009404780050006098400583a7199e1c8c4f483fb072e00fc3ad8427005e09bc193403f801600845c7878280170094047848b00e200ac20f83f70166016402d824f06aa312c005804b0a0208840518723005e008413884b9058e184c193400b804a023c245841f00560fdc1aa8c4b062e0164127807107f614ec0058397043a35ac5c787231aa20c72005c099004a01641fb80b3083e023c038853b00560d540078c4b062e027c5eb800b007d027e1fd83a70aca133404f84fe807f312c1278bd70e4635440dd8221007e01fc18e4099804a016420f80710a7627ec3f0835f0f81023e012808f07fe1f12047c3ff07ee00940fa853b083e14b44e982a30b462a1c0ec8b4480e3009400c80a7083e0ffc1fb807103ea14b42d189d280e300941fb80b3003214bc0158d4117f2140402ac49500a900961fd802b074e2a4c00c80a70832105c01283ff072e14ec54f89d500e20b8452d805d11422d8453440718a761c8c25b807117ea15a427d847d117a2dc443c8b2b043d01c65628218804b2a4c053841713aa0fdc564853b074e0ffc038808f0ad200945ee889f19520f4a012c3a7152614ec4ea83f700560ffc03883bf011e15a42b1802515921b641fd80a715ca03ac65b8c6911a21c8c04c8bef01da0064690832310e206b43a1408f9526275429d808f0d0602da047c08f016f02dc5ee408f95262b2401589d50a762cac1ff8607014e105c1fb8071074e1f3420c8c85021e0efc04787230032168c1fd8397096e02ec572832d10e221bc0e68d210052201434c40bb8792120447882810b52225205bc3a7152614ec4ea83f707fe2b2444f83d3008a02f439480a9016e06946398d0904b210941fb8267160e34142ba40b78f0a20041c482d50c99029e4ea8ac90a760e9c3378c9707a22df45ee40a3800e327c400409d8a761bcc2098419082e01c43f0869f02f63162005c00b190a200204cc53b00560e9c002800d19f224cc1fb80ba812b2be45ee4055801e09845e785e08077344c3b6828c80570e9c01d802b05e20bcc02a83ff0a7a0ef41fd8b3b05da00240a780d5013e20e458d8095131e02743ff8098813b2bdc3f08a9f178902661398187018e27fc4964095805601541ff8a8900760fec1d38b3b07ee2fac5de83bd05da035420d8ae31636053c1788c87084e09c436486c280ab0fdc04a809d0132129c02a802b05e21a8c3fa82dd14a6048a02ac3ff012a027401582f305d60bc401d83a70a760154427800f0146016412780b68147027404c84a7012a00ec02a87d109be0ffc29d87f5086600ac17982eb05e20b74004844b021606942bd409987fe0fdc051809d01320fec01582f305d600ec1d380a703ea0d1468985250a3a0a64147814f0e39029e01582f10076194c01582f101320fec04a82f305d6029c09784268147027404c83fb012a00ac178803b0a7601541ff80a30eca030c05f80a78fb61aec0b080a6817f1d1405f40c3893219ec51f834c817f018c0a340a78d761f243b780a7023d02de138812f06c1026604e83a7016e0264126824f0d3e049a04cc3ff005602dc29d83a700760bc404e8127083207941e9833307f60bcc33c80c301321d3c0c282b914bd026605f80990d69030e04e83a70a7600ac1638aed195e2a7c10e40b780560bc43f580950fce1fb40cc834c815b2d54110409d87f6027407e80950eb5027604a803b00560bc404e40a7815a0ffc35d409d8fb21e1c139867902ca27341ff8186812b00ec022c01917f100ae05b8bdd008a00ac1fb83ff00762b1c62880950c06029c04e83d50ea502765ee8bf904e60fec1ff818715e212841fb80cf01be0d0c1a5809d061a116c06140cf97f209cc5e340c39a12232a053c3ff007601145ee86030056314404a8ac7016e2fe413983fb030e0fdc55d80a7013a037c0428ae6814f029c5ee8131043a0ffc01d804515e212845eb843b03de34244da40b78032029c1ff803b17ba01141fb8ac704e20b1c2488605025a30440448898814f2f7402283ff00762bc425083fb07ee2bd46b682110d9a02dc00c824f04e2029c25a845b1a122b1c60880c315c6) (ReplayFast.packedGroup 6 0x2b0c03b81b50ae600ec39184a9075a3454047853f14ce12ec22f83ff07ee0f040b680e4811f14fc137801d0fdd01de21381a500761c8c0d884a900ee1bfc0764077884e064c01d843f001a23dc0808007084e13b439184a9032a14fc1d48077013a299c157809880ef11dc25d40078e4600ec213802d0952001c0d285470c1e16c45a0809f0e1d001e1fd84270a7e001c138803b0e460e5c541845f194d001e03b8007003a109c0d281990a8e183c2d88a9b0ff610942a140078076109c05f83fb072e117c22e8723000e081c2e840078e4612a401d8427000e02fc1fd8077003a023c0d280c10a5602842a040c185de117446083a707ee334c4c280f5129a0f42047c45f05de1174683808f16a21c4459783e9020101de01d87ff07f60e5c21380bf08be0bbc22e80070a7e1c8c2e8820701820e9c137807681832b7c243837d17ad02fe1fd803b0a7e1c8c1cb87ff172621e41fb816d0975001e01d8005000e0bdc40040b98aa6028a05bcc9d076a1cc2059c13d0b39028e1fc873a813b09bc53340998a7e09c407580f101e60364254897b13c62684489811d00da04e41b8816680ef14a45698d0704c2261407c406b8a3e23f2032c1a90492095c55c406388762e1c08082cb06a2001c1b6889a80b306ac3bc40538b9e012a027c0030049013613e8630804b00943ff403988aa1372012c03901fa1edc01c80fd004a337c34a4039804a013401c81550d1d00e601c8117034a096c1b48820809b01340fc88f709ea14ec5c3886319f1013621d853b009a2e1c02784150abd013e24b80250e5e1b8434c404d803a07d401c8cd10a7e045c128826f16a2008439a403f887614fc08b84bb021100e6012801d0a7e14ec01f84390ffe13bc5848bd703aa01641ae82d1007207e42e48117082a069424b890f04de208412c8cfd15f619a41e28d32807300fc3ff84ef0a762c241ae8059009a009421c81d50072007429f8ab504a209bc0278b0303f615bc48083c901ee040c162404f800a0f1c0cf8445032615bc1e28be7160a0104092404d8ffe13bc45f803f01f620f441c849704b2051c410403f804a03f4663402587f20074012803f0a7e02d43ff853b009a125c05b404d88762e4c63e84150dee1c443bb8b5111120fc427a85aa807f1ffc25f8115003a14fc10285cf07f207d4477803f0ae6087c60e84b50fca09bc3e38a33120a283c114818f00d6223c010812e807f0134027803f020e0414247402587f21ffc01280530076045c05981c1034a123403180a10a8e151438c850d05ba176a031c7630e5630ca029c53f003a014c05a405994ae18aa029c7ff004a14ec029893f0e3230143728d6a80a71cbc2a3873b0c1e174c2d887ff18d60b7444d81a5014d00963ff853b09ee00945ca88f6804b00743ff84f7004a01940f789d280730ff401c802d884e0694016404796821a741344039807200ee07e8748807300743ff860d022e069401c85b90c2e340c3a84039968209a413180990d3900b6454850e803b14fc390801d07f600b401d842b02e6060401c8aa3087631246a58bd680771c8403b84270362018c023887f091a01dc00e84270076011c52e8595184614e41fe810d0281011e01d802d0e4200741fd80630a7e12ec0a78047123e1f7a023c2cd08762e4c5f1892101c604c201dc0770e42007421381b307fa018c14d80a302860b0c2b6824f118600ea016c02d00720074205814b123e10c201cc077003a0ff40c084570c122e6c6018052805b0074016818100b100b600e802d00ee109c16082c7049e230c05f401d8e42011c01c809d018e007201cc497033220f401c86aa814b13b4561821c808f053c0238077049e007446180bf0332069404e80b88143183c2d880a6808f1c8408b81570a7e1c8403b8047058e09c40d981b1029e11b414f829d0a760274052873902a6172c0338bf702b20304050898501760d2429485bd024d030632e83d6814b1c8403b853f008e0b1c13881b30362053c14f853b013a018c21d815b0f7e01344348397065e0324052800f05ea0302052cd2917e202920adc4f5088e296440540478e4201dc0d8814f053e0a7429d809d0572055c02381770e0208742b38b651941056627c85ba82af018c03b80030801053e29d809d00ee14fc2b4814f02ea0afc161827102f62dec029414f80ee093c126853b0d3e15aa04ec29b00ee14fc29d89fb15da053c3f0827102ea02720aaccdf0e0d031e0d280b9814e16e463340ab8872031c5c0846080ef018c03b8721022e19845548d6b03d501de29d8721022e115c0aa80ab0542077421d853f0536053c6808aed00c62aa40ba827106da040415e82170b0a2a0405c8415026612ec45883c300ed0556390811708ae14ec14d85691a022bb4031853f064a2bdc57e852704be10040de827115522cb205bc73b0aa602da0a9c29d061216542e587be829f15ac1c38568829b1bc437d414b88160e4c19d8430828f069421341439846297414d83bb0be22d4a086c7e1049e04320a0c21d0b261f7a086c41108dd018e21381a5021a018c287410d87c62c443c08413021a045c626898514dd04c62668bd6825b14fc6aa412b800e2aa43cd8798824f10f421d87971746003c5a38468824b03d433f40539142239400280530159048e21d8b6703ea2e1c2038be2822314cc67284430c5a)))) (q (q (ReplayFast.packedGroup 6 0xe9c0148c5501a633141fd8ad117ba009424280150032013c02f89ef14f202543f3822100a100a600e801517ba32145128ad1004a121416e8497074e0ffc00c8563059218bc24089331772098401487e700a2087c110828714320f7435c838d0d2d01462a9849704a21b4422885c713f1007602283fb017a0e9c1ff801d00a202d462a4051874e14dc05b83d100320054047801d0626303418a80bd012e0ffc5488c1b1102016c5ab8051044102de05e83ff016b2e645bf401d803a00540e9408f8a6e152c00e83a70a6e02d400a8b7f01ce0f4c0db80f1011e12da05ac01904a1025e05e83a7003a005429b80191592000c4ea8cff01ce03c412884b707a6023e241887c803b00ac00a8a03015212142a9808e802b011417083a707fe177c29b8019090a2dfc5688015003a0bdc1778459077e025c06880d3148a02d402b800f19f20f7405b81a1114e237c5ff40b78d2e1a8434381e70d1d02d6427800e803b177c29b8b7f090a0e9c5ee80a901ce0f441e9863902520074399830308ce14a45548259168a154c2128ad48167308407040ab8aa611c2053c34f0aa234f4312861d160e17942fe84c3098e145c28c81e3155e098c07f81a5051a2d345b940a580d61d42050c3070e45027e16f8722813b0e2c3914073871e1c8a038c31f0e4501ae251872280c70f64200404f87b2106a01fc3d9022500ee1d7873a805b300456e402588be2caa00ecc3d0e65005607780e9012d004e209873a800f1d6c01d8117034a0054003801300d60054009803b022e1ee430785b1034a001c0534015809e009400e80070ffe14fc00a83f70a0202d200ac0250a7e007402787ff016a10ec08b8aa916a20fdc0804007800e00541ff8024802b00b43ff80150076045c29f80070b9e10ec009806303f207dc554877716a20bd44b9802118222f5c46589b5070a02ea016c3f9000d005601d800700261ffc29f843b0b9e005401f84bb0f9623dc20a82431a25001e0168007086900b6016802b086901ae6b18bd10ee1010603a810a806b13b456180c2804f092438b4013802600ea00acaa9022d004e01380070ffe01ac2208013082a02aa009c7ff084e005401387230952151c30785b1034a004c23e8d25014d004e0098027072e1ffc2138015036606c422f84410a7a20e405784ed158615cc09b826080630e5c0574015804e001c0128723115212a405b4013804e1ffc213806b088200c4020845f00261df45618015175e0fd459480ae802b2b0c22f821107ea23dc5948d31015d004e3ff8427088201ac01380070062010422f803502fe0ff415780d9004a01c41fa82c31652005427884f308f60754009821d014a164c0574013840a1c8c10a81f516420ab45b48399026a004a00ac2050e462f5c47b8d25187e085430d8b21055a0d545b48399026a33d4009c8310cea005419080130b3e074419540718ffe109c220806b004e001c018804107fa1ddc5548c4100e208545a88021084e064c22f803502fe0ff4391800701b2009404e8bd707fa10741fa82c316520d5455d89bf02a20dac33a80150642046c1948073044a02ca04ec17f088211f423d88eb06a60b0c4d4829302322aac36240718ffe109c5548b8712460fd41aa40418ffe001c5c98415008204ac17d40418ffe001c1fe803502fe01045c982dd004a1c8c254812317c633841fa82c317ae2e1c39d82931642139410a8a7b12320aa42e086ae80832f8c6b08710806314fc13780270e4612a43ff842700d61104533845f0082329c68e8734804f01c408b4011813a2c6c0088031004e236c00c825110f902765cd812115922eb42058031004e27546728c2510f900c6564801900622bcc0798081030500c64ea87df067e021421489eb073100be0788c46804f00440db86d50242009c00889d5036e1b54391801904a2117c1708aa90eee0fd45658ba70dc60fec21783fd1462043c62081190d0e0924350402793aa00440db845f0daa0b845548777004e13b4007819501be2f94057401180322b24017809d0c12102c05f802f06f6028404f8ac9003214cc2b587cf175a02b40608bbb00220e545ce88f0802302fc01789d5159214cc2b58bad013e0304658801107f61f1c408869b015a2eec10e803107fa0fd40a8824101420064102873b083a1c8c40c811917f20364063872305c61ab2063c0c713b2210c0b4890a818f031c41f83db112d031e0e88bb6818300bc56485330ad62eb400c82e10daa28c408840bf885e00be017840b19ca0e1421885330ad600642528bf8805f0284057809f005e275422f87c707f60c02057c87906861c8a050c09f159227540c58acb0fbd027e04f80a108163182050c09f046e006412a409f813e0882018c4cf0061027e564801904320ff404e80dd013e019c2078ce51262047a04fc0191592027403d87de80cf019c5f982b2813b0ff45c78533085e01fc2c084290ad6339459f88f081330fd439d408f8da2319203bc02b074e2c52020c4270076299c22f8acb14aa13b45308367120500d639184a9025a01dc29f803b084e001c39184a904e2010401a89f108be023c60585a5102a1b7c39a408f8dc20ff431a40778a7e109c13889f1111900d64f88723006a02bc447882b08b612ec29e8582808314fc0038723084e27c4138864f006a2232003c427000e008402087ff09da) (ReplayFast.packedGroup 6 0x37407580b68037002402d8015001a0014683801f018a00bc076801a8047008c0208015010a01e40418069008e00fc076802f008a033c1b3890c808b26644848a7714860dbc4b68017023a036c024402380460106001803d13ba033c68b89d6804700240018005002a0004149805b007a0034683801f00360314033808300f2013c067808500d203f402280230081013e4868971148e047415880d0803f001c4d480e68037003400280968003019c001801500f2020c01e806900b601740068005018e006c028802f021231c4612804301b203ac00f8001009e01060318917119e266c020899080c7018c505895311e601045104063827608b40318971013a2072031c36f0199013e4ee89c7126a260c1b78227028a2072000c015000a010c06c8079010a00f4034818d12ee013c4c089c111d2276c4e88091045a005c59380a10001013e00a8079010a2444018c015010a25dc002804301b2005c08e813b002a020c042818d1a2e267c06580910002162404f85a10c8e290200fc0150036019c006805d021231c402d80c70006021468b803e8037016c02e80c700ce000c00a80790106021401e8069031a0034004800500860364012801f01d600c406182ff009e070c0318a6b00e225dc4ca801b13a2024404f800080e30d9c483406381b20384031810114fa275c4cc8a1b00e60332031c3fd081a235c07c404f81b200fc070804594fa25b453b8a4313ae2424020c36f023a010201fca6d14e2033c5354031802a0014021802501d6019c06f80090006007c02d805d018e01e401e805f001a0c5c28284b7179e2d6c1fe8d171352026423383dd1a7e064c07c804509821b02017c02f00a10076521804f11050056033803f096e00240028bcf00c6119c01f806300be003418b80af002a00c400380ed001a001400e81930012016c4268290806300fc031805f001a0c5c018406380ce117c031803f00ba071c43e406380ce007402f800d007e0c5c045807d015e000c46e845f0f6a02f202bc00d000a341c02d805d0012039c07f8a4503f207fa00ec01d00cd013e0388a46803b00740038397007e003402f8317015e011e0018d16803b011c001805f001a00fc18b804f00b60174063805f001a00fc18b808b0216345c00e80f301ea175c00c8a42809f345c0574047896e00fe03f803d004e00fc05e808d0186011c006805f00f6120c1e1843118e2149c00480050842017402b886309a207fc0d1403f801a01ec001803d008e0f0c03f8431004e31c431480ed0186237401d805b00ba0024002804f117e00fc07b8081020e1f9c0318133015202ca040cc8d00c501fe045807f015a009c01e80c3008e01ec1e28483011602040018009000a043c00a80c4810306dc373407b804e030c51280af011601fc05680af00fe022c02380270186017403d80ed003a020407a808904722c3c3bf40818a4e030c0048005084201740db8081198608e407f408180be017423f85ed0a0501ee0578007072d011e01380c3008e001c088800311ba00c2023c0d315a62c7401380c30006237402380af011621f2023c00d000a002421080d30a52341c5698c1b004e030c02e8c71159e01ec05385dd00061dd42ba8b070da2011a03dc00d000a002421080d30a52341c60d802718e22b3c3ba80c300062374569803d07fa020405e85dd0aea2c1c1cb814d00f60232040c05f00b60174338821e80f701fc30880f6807b019c02f800d007a0c5c03d80870102120c06180ad011306dc43e403d80ce00f408180e501120204057800311ba117c06e8b5b00120204043805d038e0524373403d820601740448081015e000c46e845f010e05f40e3803c8207022404080af01862892072c0890102039408180c302222894057411180be0174006800518e204243148d070059040e044808100be003418b80af01ca12dc22f8087020621f205ac0b5140a075c0e68a4914522d2411980c311b903de53e80c914e2038607982e701ed009e06980e08033006401340a780322dca008c019014d001e0088006821f0064478410d80321322085c6a5000d042600c8b8d000d041e00c8b70820b00645ab410391b6001a080c0190cb503fe00c82aa81fb006425640fb8032347207cc0190d2103de00c86c681eb006410540f380321c4a076c0190ab903a658d800681cf006417440e593aa001a071c01917d903862a5800681bf152400340dd8a6e001a069c535000d034600c86a08193006415340c780320a92061c4ab000d030600c8714817f006438b40bd8032094205dc4b1000d02de2a68006816b117c5774023800e2b0402e802311b2071c25588dc81372fa400340978f26026a047c019011d025600c80d9011f09b4012407780322352033cad1000d01465648006806b00d40db404f801a2de2022c00708760b845eb85710a2226d45d4402b892e188a014c1a90da500965bf800680330064003401d94d629b40388892802b0ff41cb4003800e0e9c29b8015003a2b445bf8bdd07fe121416e8553008a000c01584af05e60cc419e80771876280c47c83d301a2034c0748a45004a215c3454025892e22e456c869480072b4400a84b7002a00745ee8c8515a22dfc0128045090a0e9c1ff83fb00320e5c0148c5501a603ac0748a45009e000c4c78c3b04a20f7404680670efe1a32027c01d008a)) (q (ReplayFast.packedGroup 5 0x76001872f0a361d040b185c505690066001806700361cbc058856b002609945a1825900721c3a009c0030e5e02c403083a30025003e00f8748801b008436981a900ce02f400f846b00321d2404d89f908be0034554800f003900863ae80bf005e00a400080bf06fe1b4c2a786cf1152138c0328b070c01007e0d6849d09be0642005c0030e5d002605f86cf0eb90006013800101761d242738757017e00842ad84e5035a0024387800b0da602f40db801913ee077a005c8bf03ea009443d400989be33ea000c021003e00cc01384e708d6156c2728023017e1d5c487843b000221f400480bd01f621ec367800a80472e14013402189ca11ac27380270042125c2a786230e91007e013849709ce11ac272801f00421d242a7800306ea1cba010c0bb01aa1d5a00fc021003e009c273846b004612dc27681a50eae226c0d4892504421b4a011c01f034a009c273855b004602fc3ab890f03521b4c2d680c90e1e0a5401e4023803e139c018801f034a11ac2ad84e5005a030436888bf004607140648689007900b60d6801e8043007c01380bb035a1d2200fc02709ce139400f802d01761d5c01a8021037222fc0dd4035804e007c01680bb0e9210cc2738757017e125c272803505ba114c2fc85a700b21b4c45f8bee806b009c00f802d01761d242358c811296000c173872e805b139423584e7004e000600080bf096e1d5c22d845f11ee078c03b8193005a00740d9802f84921b4a000c55b16d200d4010805d0002116c05f8757114a078c016401f812a009c24b84e709d213ac235855b09ca195400f80bb017e1d5c3a481e10da622fc01181c501921c3c01d8b370be615dc14a802f00ea04fc4c4401f88d612dc3ab890f113600ec2df801f005e13b401f847313d900fe4a189bb131623b4048806d0e4d00f6448847310d500ee42a847310bd00c60d68746804f153c001802700d600c439783750e9100c605f84e709ca1d5c47b843b18fa078c65d8415005b06940da827b0ee5009e04d8749093a153c311402580122f12002c86b000a2852011cc6f10f62f2c0fa810d0a4a203200fc0f10049006e06f8024802f03bc01240158e920b9c1dc8497004e0292007c557062d00365b48aa90eee0084000800e801304140864005817613b2000c015010a00f400489e1002a02140018001003600244bb800d002e001402180d900ba016c01e803f04ee01a40c68031023a29c468d899f00de28dc0c980e3140a26dc04981e8801b0054042800900f22442004c05b002a00fc011805b0002002400680051a0e007c033805f062e31c401684810c5200ec0768b7900ad00fe00480d7005f) (q (ReplayFast.packedGroup 3 0x125c00582e707721a62000c0bf0006003400780110002019c04d872f0eba001c2eb8741072e184453e845f016a181c456400180ce125c04d846b0ab614c40008699006e004c00480c90e1e0dfc107824503ae06940e580050441004e2ad83fd00a61d0421280a30c2202aa008c08f0006045439780b1001a11ac00780130eba000400c804b00aa1d5c00b80110e8100663ae800100120134387401782c6279400b897c8023026426d80108027000c39780b1000e004c2728bb50526006464985c280332c4c3a040138006019c24b800700361cbc058846b00320a4c00e82650b6a018400985fb0742145c286830508e9) (ReplayFast.packedGroup 1 0xc07480008007000c03380c3000300043a84003800602e43a4802b00cd000e00280030e5e005434a400580ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18980 : (runProg 6 (evenMask 217) (s18980,get4 s18980 0) p18980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h44 h56 h64 h84 h90 h91 h102 h107 h108 h110 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u26 := (R (R (R (R (R Z5324 u27 27) u56 56) u90 90) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5461 u27 27) u56 56) u91 91) u102 102) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s18980 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z6675 u44 44) u108 108),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1074 u69 69),(R (R Z7542 u44 44) u108 108),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u110 (R Z2396 u102 102) 110),Z3806⟩,⟨⟨(R u71 Z365 71),Z6834,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1484,Z7810,Z1484,Z1484⟩,Z2647,Z4897⟩,⟨⟨Z609,(R Z6996 u28 28),Z609,Z609⟩,(R Z1763 u102 102),(R Z2874 u120 120),Z5308⟩,⟨⟨Z804,Z7197,Z804,Z804⟩,(R u71 Z2019 71),Z3376,Z5632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z7614 u44 44) u108 108),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3875⟩,⟨⟨(R u65 Z428 65),Z6864,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1594,(R u20 Z2675 20),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7061,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1824,(R u121 Z2957 121),(R (R Z5450 u27 27) u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R Z7288 u44 44) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2083,Z3471,(R (R Z5699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z6775 u44 44) u108 108),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),Z7707,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2544 121),Z4750⟩,⟨⟨(R Z489 u90 90),Z6894,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R Z1655 u94 94) u128 128),Z2735,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),Z7087,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1865 u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z7418,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R (R Z2186 u108 108) u122 122),Z3613,Z5819⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z6802 u44 44) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨Z557,Z6933,Z557,Z557⟩,(R u38 Z1717 38),(R u62 Z2790 62),(R (R Z5255 u56 56) u120 120)⟩,⟨⟨Z771,Z7126,Z771,Z771⟩,(R u38 Z1927 38),(R Z3234 u64 64),(R (R Z5529 u56 56) u120 120)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z7479 u44 44) u108 108),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R Z2319 u46 46),Z3737,Z5848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z7578 u28 28),Z1079,Z1079⟩,(R u107 Z2432 107),Z3830⟩,⟨⟨(R u71 Z369 71),(R Z6840 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7823 u44 44) u108 108),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2657,Z4927⟩,⟨⟨Z635,(R (R Z7012 u44 44) u108 108),Z635,Z635⟩,Z1792,(R u57 Z2938 57),(R (R Z5424 u27 27) u91 91)⟩,⟨⟨Z808,Z7206,Z808,Z808⟩,Z2030,Z3385,(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z7623 u44 44) u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u110 Z2482 110),Z3879⟩,⟨⟨Z440,Z6869,Z440,Z440⟩,(R Z1602 u91 91),(R u20 Z2686 20),Z5016⟩,⟨⟨(R u110 Z685 110),Z7068,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1831,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5467 u27 27) u91 91)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z7299,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u121 Z2115 121),Z3524,Z5762⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6783 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u20 Z1193 20),(R (R Z7723 u44 44) u108 108),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u121 Z2551 121),Z4779⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z6903,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R u65 Z1689 65),Z2744,(R (R Z5209 u27 27) u91 91)⟩,⟨⟨(R u71 Z736 71),Z7094,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1869 u108 108),Z3106,(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7442,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u107 Z2233 107),Z3620,Z5826⟩⟩,⟨⟨⟨Z334,(R Z6808 u28 28),Z334,Z334⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7768 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4865 u56 56) u120 120)⟩,⟨⟨Z578,Z6941,Z578,Z578⟩,(R u38 Z1730 38),Z2842,Z5273⟩,⟨⟨Z780,Z7146,Z780,Z780⟩,(R (R u38 Z1945 38) u46 46),(R (R Z3259 u125 125) u128 128),Z5564⟩,⟨⟨(R Z1044 u5 5),Z7490,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u110 Z2330 110),Z3759,Z5858⟩⟩⟩,⟨⟨⟨⟨Z35,Z6720,Z35,Z35⟩,⟨Z1103,(R Z7595 u28 28),Z1103,Z1103⟩,Z2437,Z3860⟩,⟨⟨(R u1 Z389 1),Z6849,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u125 125),(R (R Z7833 u44 44) u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2663,(R (R Z4953 u27 27) u91 91)⟩,⟨⟨(R Z649 u69 69),(R (R Z7027 u44 44) u108 108),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u107 Z1802 107),(R u57 Z2942 57),(R (R Z5429 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R Z7244 u44 44) u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u38 Z2041 38),Z3427,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,Z6741,Z87,Z87⟩,⟨(R u71 Z1158 71),(R (R Z7639 u44 44) u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2505 u108 108) u128 128),Z3886⟩,⟨⟨(R u26 Z459 26),Z6876,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1614,Z2706,Z5030⟩,⟨⟨(R u110 Z696 110),Z7075,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1847,(R u57 Z3029 57),(R (R Z5472 u27 27) u91 91)⟩,⟨⟨Z897,(R (R Z7316 u44 44) u108 108),Z897,Z897⟩,(R u121 (R u107 Z2123 107) 121),Z3564,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6789 u44 44) u108 108),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7742 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2582 u58 58),(R (R Z4805 u27 27) u91 91)⟩,⟨⟨(R u107 Z523 107),Z6918,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u65 Z1698 65),(R (R Z2766 u118 118) u125 125),(R (R Z5216 u27 27) u91 91)⟩,⟨⟨(R u71 Z745 71),Z7102,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1909,(R u62 (R u57 Z3129 57) 62),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u20 Z976 20),Z7456,(R u20 Z976 20),(R u20 Z976 20)⟩,(R (R u107 Z2238 107) u108 108),Z3707,Z5833⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6813,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z7787 u44 44) u108 108),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,Z2623,Z4883⟩,⟨⟨Z586,Z6960,Z586,Z586⟩,Z1752,Z2863,Z5292⟩,⟨⟨Z791,(R (R Z7154 u44 44) u108 108),Z791,Z791⟩,(R u7 Z1987 7),Z3321,(R (R Z5578 u56 56) u120 120)⟩,⟨⟨Z1054,Z7500,Z1054,Z1054⟩,Z2339,Z3776,(R (R Z5863 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7607,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u107 Z2446 107),Z3866⟩,⟨⟨(R u65 Z421 65),Z6858,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1582,(R (R Z7849 u44 44) u108 108),Z1582,Z1582⟩,Z2668,(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z654,Z7054,Z654,Z654⟩,Z1818,(R u57 Z2946 57),(R (R Z5441 u27 27) u91 91)⟩,⟨⟨(R u65 Z849 65),(R (R Z7268 u44 44) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2079 u102 102) u120 120),Z3454,Z5693⟩⟩,⟨⟨⟨Z182,Z6746,Z182,Z182⟩,⟨(R u71 Z1167 71),(R Z7690 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2535 121),Z4745⟩,⟨⟨Z477,Z6887,Z477,Z477⟩,Z1638,(R Z2716 u84 84),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u7 Z710 7),Z7082,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1856,(R u121 Z3055 121),(R (R Z5484 u27 27) u91 91)⟩,⟨⟨(R Z913 u84 84),(R Z7401 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2161 u46 46) u58 58),Z3570,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6795,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1235,(R (R (R Z7750 u28 28) u44 44) u108 108),Z1235,Z1235⟩,Z2589,Z4832⟩,⟨⟨Z546,Z6925,Z546,Z546⟩,(R u65 Z1704 65),(R u62 Z2777 62),Z5237⟩,⟨⟨(R u71 Z751 71),Z7107,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1921 u69 69) u102 102),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z5504 u27 27) u91 91)⟩,⟨⟨(R u20 Z983 20),Z7465,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2295,Z3713,(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6818,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,Z7800,Z1461,Z1461⟩,Z2642,(R (R Z4891 u56 56) u120 120)⟩,⟨⟨(R Z596 u108 108),(R (R Z6988 u44 44) u108 108),(R Z596 u108 108),(R Z596 u108 108)⟩,(R Z1759 u102 102),Z2868,Z5299⟩,⟨⟨Z800,(R (R Z7167 u44 44) u108 108),Z800,Z800⟩,(R u71 Z2012 71),Z3341,(R (R Z5595 u56 56) u120 120)⟩,⟨⟨Z1067,(R (R Z7518 u44 44) u108 108),Z1067,Z1067⟩,(R u126 (R u110 Z2384 110) 126),Z3783,(R (R Z5869 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6695 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u69 69),(R (R Z7548 u44 44) u108 108),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2401,Z3823⟩,⟨⟨(R u71 Z366 71),(R (R Z6835 u44 44) u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1485,Z7817,Z1485,Z1485⟩,Z2649,Z4899⟩,⟨⟨(R Z620 u5 5),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1764 u102 102),(R Z2875 u120 120),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨Z805,(R (R Z7198 u44 44) u108 108),Z805,Z805⟩,(R u71 Z2021 71),Z3378,(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R (R Z7619 u44 44) u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3876⟩,⟨⟨(R u65 Z430 65),(R (R Z6865 u44 44) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1595,(R u20 Z2676 20),Z4989⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7063,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1825,(R u121 Z2961 121),(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z859,Z7293,Z859,Z859⟩,(R u57 Z2089 57),Z3472,(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z6776,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z7708 u44 44) u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2547 121),Z4774⟩,⟨⟨(R Z490 u90 90),Z6895,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1656 u94 94) u128 128),Z2740,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),Z7088,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1866 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5493 u27 27) u91 91)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z7419 u44 44) u108 108),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u107 Z2226 107),Z3615,Z5821⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6804,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7761 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2608 u118 118) u122 122),Z4862⟩,⟨⟨Z573,(R Z6936 u28 28),Z573,Z573⟩,(R u38 Z1723 38),(R u62 (R u38 Z2792 38) 62),Z5269⟩,⟨⟨Z774,(R (R (R Z7133 u28 28) u44 44) u108 108),Z774,Z774⟩,(R u38 Z1928 38),Z3255,(R (R Z5548 u56 56) u120 120)⟩,⟨⟨Z1023,(R (R Z7484 u44 44) u108 108),Z1023,Z1023⟩,(R Z2320 u46 46),Z3738,(R (R Z5850 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6717,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R (R Z7584 u44 44) u108 108),Z1082,Z1082⟩,(R u107 Z2433 107),Z3854⟩,⟨⟨(R u71 Z370 71),(R Z6843 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7824,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2660,Z4931⟩,⟨⟨Z644,Z7013,Z644,Z644⟩,(R u107 Z1793 107),(R u57 Z2939 57),(R (R Z5425 u27 27) u91 91)⟩,⟨⟨Z810,Z7208,Z810,Z810⟩,(R u38 Z2031 38),Z3388,(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6738 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z7625,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u110 Z2484 110),Z3880⟩,⟨⟨(R u26 Z450 26),(R (R Z6870 u44 44) u108 108),(R u26 Z450 26),(R u26 Z450 26)⟩,(R Z1604 u91 91),Z2694,Z5017⟩,⟨⟨(R u110 Z687 110),Z7069,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1834,Z3018,(R (R Z5468 u27 27) u91 91)⟩,⟨⟨(R u20 Z877 20),Z7300,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u121 Z2117 121),Z3525,Z5764⟩⟩,⟨⟨⟨Z285,Z6785,Z285,Z285⟩,⟨(R u20 Z1194 20),Z7732,(R u20 Z1194 20),(R u20 Z1194 20)⟩,Z2556,(R (R Z4781 u56 56) u120 120)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z6905,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R u65 Z1692 65),Z2757,(R (R Z5210 u27 27) u91 91)⟩,⟨⟨(R u71 Z739 71),Z7096,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1870 u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z5497 u27 27) u91 91)⟩,⟨⟨(R u20 Z971 20),(R Z7447 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u107 Z2235 107),Z3671,Z5827⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6809,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1439,(R (R Z7772 u44 44) u108 108),Z1439,Z1439⟩,Z2613,Z4867⟩,⟨⟨Z580,(R (R Z6942 u44 44) u108 108),Z580,Z580⟩,Z1740,Z2843,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨Z783,Z7147,Z783,Z783⟩,Z1977,(R (R Z3260 u125 125) u128 128),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R Z1046 u5 5),(R Z7491 u28 28),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2332,Z3760,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6723,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z7596 u28 28),Z1105,Z1105⟩,(R u107 Z2439 107),Z3861⟩,⟨⟨(R u1 Z398 1),(R (R Z6852 u44 44) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z7842,Z1553,Z1553⟩,Z2664,(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R Z651 u69 69),(R (R Z7032 u44 44) u108 108),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u107 Z1805 107),(R u57 Z2943 57),(R (R Z5433 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2061,Z3441,Z5681⟩⟩,⟨⟨⟨Z141,Z6743,Z141,Z141⟩,⟨(R u71 Z1161 71),(R Z7650 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2509 57),Z4734⟩,⟨⟨(R u26 Z460 26),(R (R Z6879 u44 44) u108 108),(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2713 u120 120),Z5036⟩,⟨⟨(R Z699 u94 94),Z7077,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1848,(R u121 Z3045 121),(R (R Z5481 u27 27) u91 91)⟩,⟨⟨Z909,Z7374,Z909,Z909⟩,(R u121 (R u107 Z2125 107) 121),Z3566,Z5772⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6791,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7743 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2584 u58 58),(R (R Z4807 u27 27) u91 91)⟩,⟨⟨(R u107 Z526 107),Z6919,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u65 Z1700 65),(R (R Z2767 u118 118) u125 125),(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u71 Z746 71),(R (R Z7103 u44 44) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1914,(R u62 (R u57 Z3130 57) 62),(R (R Z5501 u27 27) u91 91)⟩,⟨⟨(R u20 Z977 20),Z7461,(R u20 Z977 20),(R u20 Z977 20)⟩,(R (R u107 Z2239 107) u108 108),Z3708,Z5834⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6814 u44 44) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z7793 u44 44) u108 108),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,Z2632,(R (R Z4886 u56 56) u120 120)⟩,⟨⟨Z589,(R (R Z6967 u44 44) u108 108),Z589,Z589⟩,Z1753,Z2864,Z5294⟩,⟨⟨Z794,Z7158,Z794,Z794⟩,(R u7 Z1993 7),Z3322,Z5582⟩,⟨⟨Z1056,(R (R Z7508 u44 44) u108 108),Z1056,Z1056⟩,(R Z2347 u125 125),Z3778,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6727 u44 44) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1125 u118 118),(R (R Z7608 u44 44) u108 108),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2451,Z3868⟩,⟨⟨(R u65 Z422 65),(R (R Z6859 u44 44) u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1583,Z2669,(R (R Z4965 u27 27) u91 91)⟩,⟨⟨Z657,Z7055,Z657,Z657⟩,Z1819,(R u57 Z2947 57),(R (R Z5446 u27 27) u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z7274 u44 44) u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2080 u102 102) u120 120),Z3456,Z5694⟩⟩,⟨⟨⟨Z185,(R (R Z6760 u44 44) u108 108),Z185,Z185⟩,⟨(R u71 Z1169 71),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2538 121),Z4746⟩,⟨⟨Z479,Z6888,Z479,Z479⟩,Z1640,(R (R Z2717 u84 84) u120 120),Z5045⟩,⟨⟨(R u7 Z713 7),Z7083,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1857,(R u121 (R u107 Z3056 107) 121),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7404,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3589,(R (R Z5783 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6796 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7752 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2590,Z4836⟩,⟨⟨Z547,Z6927,Z547,Z547⟩,Z1706,(R u62 (R u38 Z2780 38) 62),Z5239⟩,⟨⟨Z758,(R (R Z7114 u44 44) u108 108),Z758,Z758⟩,(R (R Z1922 u69 69) u102 102),Z3211,(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u20 Z986 20),Z7469,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2310,Z3715,Z5841⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6829 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1469 u30 30),Z7801,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2644,Z4892⟩,⟨⟨(R Z597 u108 108),Z6990,(R Z597 u108 108),(R Z597 u108 108)⟩,(R Z1760 u102 102),Z2869,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z801,(R (R Z7168 u44 44) u108 108),Z801,Z801⟩,(R u71 Z2013 71),Z3355,Z5611⟩,⟨⟨(R Z1070 u69 69),Z7520,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u126 (R u110 Z2386 110) 126),Z3789,(R (R Z5870 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z7557 u44 44) u108 108),Z1076,Z1076⟩,Z2404,Z3824⟩,⟨⟨(R u71 Z367 71),Z6837,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,Z7821,Z1487,Z1487⟩,Z2652,(R (R Z4901 u56 56) u120 120)⟩,⟨⟨Z628,(R Z6999 u28 28),Z628,Z628⟩,Z1765,(R Z2876 u120 120),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨Z806,Z7203,Z806,Z806⟩,(R u71 Z2022 71),Z3382,Z5636⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6734,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z7621,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2478 u46 46) u64 64),Z3877⟩,⟨⟨(R u65 Z431 65),Z6866,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1600 u91 91),Z2680,Z4992⟩,⟨⟨Z680,(R (R Z7064 u44 44) u108 108),Z680,Z680⟩,Z1828,(R u121 Z2962 121),(R (R Z5452 u27 27) u91 91)⟩,⟨⟨Z864,Z7294,Z864,Z864⟩,(R u57 Z2102 57),Z3509,(R (R Z5705 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z6780,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1182,Z7713,Z1182,Z1182⟩,(R u121 Z2548 121),Z4776⟩,⟨⟨(R Z491 u90 90),Z6896,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1657 u128 128),Z2741,(R (R Z5055 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z7091 u44 44) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1867,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5494 u27 27) u91 91)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7421,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u107 Z2230 107),Z3616,Z5824⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6805,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7762 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R Z2610 u122 122),Z4863⟩,⟨⟨Z574,Z6938,Z574,Z574⟩,(R u38 Z1724 38),Z2825,Z5271⟩,⟨⟨Z777,(R (R Z7141 u44 44) u108 108),Z777,Z777⟩,(R u38 Z1931 38),Z3257,Z5560⟩,⟨⟨Z1030,(R (R Z7485 u44 44) u108 108),Z1030,Z1030⟩,(R u110 Z2323 110),Z3739,(R (R Z5854 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z7586,Z1088,Z1088⟩,(R u107 Z2434 107),Z3858⟩,⟨⟨Z386,(R (R (R Z6844 u28 28) u44 44) u108 108),Z386,Z386⟩,⟨(R (R Z1497 u94 94) u125 125),Z7825,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2661,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R Z646 u69 69),(R (R Z7018 u44 44) u108 108),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u107 Z1796 107),(R u57 Z2940 57),(R (R Z5426 u27 27) u91 91)⟩,⟨⟨Z811,(R (R Z7223 u44 44) u108 108),Z811,Z811⟩,(R u38 Z2032 38),Z3424,Z5664⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R Z7628 u44 44) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2489,Z3881⟩,⟨⟨(R u26 Z452 26),(R (R Z6874 u44 44) u108 108),(R u26 Z452 26),(R u26 Z452 26)⟩,(R Z1605 u91 91),Z2695,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z689,(R Z7072 u28 28),Z689,Z689⟩,Z1837,(R u57 Z3019 57),(R (R Z5469 u27 27) u91 91)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z7302,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u121 Z2119 121),Z3531,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,Z6786,Z287,Z287⟩,⟨Z1210,(R Z7735 u28 28),Z1210,Z1210⟩,Z2576,(R (R Z4800 u27 27) u91 91)⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z6906,(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,(R u65 Z1694 65),Z2758,(R (R Z5212 u27 27) u91 91)⟩,⟨⟨(R u71 Z740 71),Z7098,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1871,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5498 u27 27) u91 91)⟩,⟨⟨(R u20 Z973 20),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R u107 Z2236 107) u108 108),Z3675,Z5828⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6810,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z7778 u44 44) u108 108),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,Z2619,Z4879⟩,⟨⟨Z583,Z6952,Z583,Z583⟩,Z1741,(R Z2848 u56 56),Z5288⟩,⟨⟨Z787,(R (R Z7148 u44 44) u108 108),Z787,Z787⟩,(R u7 Z1981 7),(R (R Z3261 u125 125) u128 128),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨Z1051,(R (R Z7497 u44 44) u108 108),Z1051,Z1051⟩,Z2334,Z3762,(R (R Z5860 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z7603,Z1108,Z1108⟩,(R u107 Z2440 107),Z3863⟩,⟨⟨(R u65 Z415 65),Z6856,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1557,(R (R Z7844 u44 44) u108 108),Z1557,Z1557⟩,Z2665,(R (R Z4960 u27 27) u91 91)⟩,⟨⟨Z652,Z7036,Z652,Z652⟩,(R u107 Z1808 107),(R u57 Z2944 57),(R (R Z5437 u27 27) u91 91)⟩,⟨⟨(R u65 Z845 65),Z7260,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2074,Z3443,Z5683⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z6744 u44 44) u108 108),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1163 71),(R (R Z7656 u44 44) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2512 57),(R (R Z4736 u27 27) u91 91)⟩,⟨⟨Z467,(R (R Z6880 u44 44) u108 108),Z467,Z467⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2714 u84 84) u120 120),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z705,(R (R Z7078 u44 44) u108 108),Z705,Z705⟩,Z1850,(R u121 Z3046 121),(R (R Z5482 u27 27) u91 91)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7380,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3568,Z5774⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6793,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2585 u58 58),(R (R (R (R Z4810 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u107 Z532 107),(R Z6922 u28 28),(R u107 Z532 107),(R u107 Z532 107)⟩,(R u65 Z1701 65),(R (R Z2769 u118 118) u125 125),(R (R Z5220 u27 27) u91 91)⟩,⟨⟨(R u71 Z748 71),Z7104,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1919 u69 69) u102 102),(R u62 (R u57 Z3131 57) 62),(R (R Z5502 u27 27) u91 91)⟩,⟨⟨(R u20 Z980 20),Z7463,(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R u107 Z2240 107) u108 108),Z3710,(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6816,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z7798,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2634,Z4887⟩,⟨⟨(R Z594 u108 108),Z6969,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1754,Z2865,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨Z796,Z7161,Z796,Z796⟩,(R u71 Z2007 71),Z3323,Z5583⟩,⟨⟨Z1058,(R Z7512 u28 28),Z1058,Z1058⟩,(R u126 (R u110 Z2377 110) 126),Z3780,(R (R Z5866 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6729,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7612,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2454,Z3873⟩,⟨⟨(R u65 Z424 65),Z6860,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1588,(R u20 Z2670 20),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z663,(R Z7058 u28 28),Z663,Z663⟩,Z1821,(R u121 Z2955 121),(R (R Z5447 u27 27) u91 91)⟩,⟨⟨(R u65 Z853 65),Z7276,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2081 u120 120),Z3469,(R (R Z5695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6764,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1171 71),(R Z7695 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2541 121),Z4747⟩,⟨⟨Z481,(R Z6891 u28 28),Z481,Z481⟩,Z1649,(R (R Z2718 u84 84) u120 120),Z5046⟩,⟨⟨(R u7 Z714 7),Z7084,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1860,(R u121 (R u107 Z3058 107) 121),(R (R Z5486 u27 27) u91 91)⟩,⟨⟨(R Z915 u90 90),(R (R Z7407 u44 44) u108 108),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2171,Z3591,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6798,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z7753 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2596,Z4839⟩,⟨⟨Z548,(R (R Z6928 u44 44) u108 108),Z548,Z548⟩,Z1712,(R u62 Z2781 62),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨Z768,Z7116,Z768,Z768⟩,(R Z1923 u69 69),(R Z3232 u64 64),(R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u20 Z989 20),(R (R Z7470 u44 44) u108 108),(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2316 u46 46),Z3733,(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6831,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1470 u30 30),(R (R Z7808 u44 44) u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2645,Z4894⟩,⟨⟨(R Z598 u108 108),(R Z6993 u28 28),(R Z598 u108 108),(R Z598 u108 108)⟩,(R Z1761 u102 102),(R Z2872 u120 120),Z5301⟩,⟨⟨Z802,(R (R Z7169 u44 44) u108 108),Z802,Z802⟩,(R u71 Z2016 71),Z3372,(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R Z1072 u69 69),Z7521,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u126 (R u110 Z2390 110) 126),Z3801,(R (R Z5872 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z7566,Z1077,Z1077⟩,Z2405,Z3825⟩,⟨⟨(R u71 Z368 71),Z6838,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1490,Z7822,Z1490,Z1490⟩,Z2656,(R (R Z4922 u27 27) u91 91)⟩,⟨⟨Z631,(R (R Z7005 u44 44) u108 108),Z631,Z631⟩,Z1766,Z2877,(R (R Z5421 u27 27) u91 91)⟩,⟨⟨Z807,Z7204,Z807,Z807⟩,(R u71 Z2023 71),Z3384,(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z7622,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3878⟩,⟨⟨Z436,Z6867,Z436,Z436⟩,(R Z1601 u91 91),(R u20 Z2681 20),Z5015⟩,⟨⟨(R u110 Z682 110),Z7066,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1830,(R u121 Z2963 121),(R (R Z5465 u27 27) u91 91)⟩,⟨⟨(R u26 Z869 26),(R Z7297 u28 28),(R u26 Z869 26),(R u26 Z869 26)⟩,(R u121 (R u107 Z2112 107) 121),Z3515,(R (R Z5706 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6782,Z247,Z247⟩,⟨Z1184,(R (R Z7714 u44 44) u108 108),Z1184,Z1184⟩,(R u121 Z2550 121),Z4778⟩,⟨⟨(R Z492 u90 90),(R (R Z6897 u44 44) u108 108),(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R Z1658 u94 94) u128 128),Z2743,(R (R Z5208 u27 27) u91 91)⟩,⟨⟨(R u71 Z733 71),Z7092,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1868 u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5495 u27 27) u91 91)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z7440 u44 44) u108 108),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u107 Z2232 107),Z3619,(R (R Z5825 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6807,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z7764 u28 28) u44 44) u108 108),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R (R Z2611 u118 118) u122 122),Z4864⟩,⟨⟨Z575,Z6939,Z575,Z575⟩,(R u38 Z1729 38),Z2836,Z5272⟩,⟨⟨Z779,Z7145,Z779,Z779⟩,(R u38 Z1937 38),(R (R Z3258 u125 125) u128 128),Z5562⟩,⟨⟨Z1032,Z7488,Z1032,Z1032⟩,(R u110 Z2325 110),Z3756,(R (R Z5857 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6719,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1098 u30 30),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2435,Z3859⟩,⟨⟨Z387,(R Z6846 u28 28),Z387,Z387⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7828 u44 44) u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2662,(R (R Z4952 u27 27) u91 91)⟩,⟨⟨(R Z647 u69 69),(R (R Z7023 u44 44) u108 108),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u107 Z1799 107),(R u57 Z2941 57),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7227,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2035,Z3425,Z5668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6740,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z7632,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u110 Z2495 110),Z3882⟩,⟨⟨(R u26 Z456 26),Z6875,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1606,Z2700,Z5020⟩,⟨⟨(R u110 Z693 110),Z7074,(R u110 Z693 110),(R u110 Z693 110)⟩,Z1845,(R u57 Z3020 57),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u26 Z882 26),(R (R Z7303 u44 44) u108 108),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u121 (R u107 Z2121 107) 121),Z3563,Z5768⟩⟩,⟨⟨⟨Z290,Z6788,Z290,Z290⟩,⟨Z1222,(R (R (R Z7737 u28 28) u44 44) u108 108),Z1222,Z1222⟩,(R Z2581 u58 58),(R (R Z4803 u27 27) u91 91)⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R (R Z6913 u44 44) u108 108),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,(R u65 Z1695 65),Z2761,(R (R Z5214 u27 27) u91 91)⟩,⟨⟨(R u71 Z742 71),Z7099,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u38 Z1879 38),(R u62 (R u57 Z3125 57) 62),(R (R Z5499 u27 27) u91 91)⟩,⟨⟨(R u20 Z974 20),(R Z7451 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R u107 Z2237 107) u108 108),Z3677,(R (R Z5832 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6811,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z7783 u44 44) u108 108),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2620,Z4881⟩,⟨⟨Z584,(R (R Z6955 u44 44) u108 108),Z584,Z584⟩,Z1746,Z2862,(R (R Z5289 u56 56) u120 120)⟩,⟨⟨Z790,Z7153,Z790,Z790⟩,(R u7 Z1984 7),(R Z3263 u125 125),Z5575⟩,⟨⟨Z1053,Z7499,Z1053,Z1053⟩,Z2336,Z3763,(R (R Z5861 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6725,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z7605,Z1114,Z1114⟩,(R u107 Z2444 107),Z3864⟩,⟨⟨(R u65 Z418 65),Z6857,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1581,Z7848,Z1581,Z1581⟩,Z2666,(R (R Z4962 u27 27) u91 91)⟩,⟨⟨Z653,(R (R Z7049 u44 44) u108 108),Z653,Z653⟩,(R Z1814 u67 67),(R u57 Z2945 57),(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u65 Z847 65),(R (R Z7261 u44 44) u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2077 u102 102) u120 120),Z3445,(R (R Z5684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6745,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u71 Z1165 71),(R (R Z7678 u44 44) u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2518 57),Z4739⟩,⟨⟨Z470,Z6883,Z470,Z470⟩,Z1637,(R (R Z2715 u84 84) u120 120),Z5040⟩,⟨⟨(R u7 Z707 7),Z7080,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1854,(R u121 (R u107 Z3047 107) 121),(R (R Z5483 u27 27) u91 91)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7388 u44 44) u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3569,(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6794,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7746 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2586 u58 58),(R (R Z4823 u56 56) u120 120)⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z6924,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R u65 Z1703 65),(R (R Z2770 u118 118) u125 125),(R (R Z5221 u27 27) u91 91)⟩,⟨⟨(R u71 Z749 71),Z7105,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1920 u69 69) u102 102),(R u62 Z3181 62),(R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u20 Z982 20),(R (R Z7464 u44 44) u108 108),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u107 Z2241 107),Z3712,Z5837⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6817,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R (R Z7799 u44 44) u108 108),Z1447,Z1447⟩,Z2640,Z4889⟩,⟨⟨(R Z595 u108 108),(R (R Z6978 u44 44) u108 108),(R Z595 u108 108),(R Z595 u108 108)⟩,Z1758,Z2866,Z5296⟩,⟨⟨Z798,(R (R Z7163 u44 44) u108 108),Z798,Z798⟩,(R u71 Z2010 71),Z3333,Z5588⟩,⟨⟨Z1064,Z7515,Z1064,Z1064⟩,(R u126 (R u110 Z2380 110) 126),Z3782,(R (R Z5867 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6731,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7613,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2463,Z3874⟩,⟨⟨(R u65 Z427 65),Z6861,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1589,Z2674,Z4985⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7060,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1822,(R u121 Z2956 121),(R (R Z5448 u27 27) u91 91)⟩,⟨⟨(R u65 Z854 65),(R (R Z7283 u44 44) u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2082 u102 102) u120 120),Z3470,Z5696⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6771,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1172 71),Z7705,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2542 121),Z4749⟩,⟨⟨(R Z487 u90 90),Z6893,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R Z1654 u94 94) u128 128),Z2719,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),Z7086,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1863,Z3071,(R (R Z5490 u27 27) u91 91)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7412,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u110 Z2180 110),Z3596,(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6799,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z7754 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2602,Z4841⟩,⟨⟨Z551,Z6932,Z551,Z551⟩,(R u38 Z1713 38),(R u62 (R u38 Z2789 38) 62),Z5250⟩,⟨⟨Z770,(R (R Z7124 u44 44) u108 108),Z770,Z770⟩,(R u38 Z1925 38),(R Z3233 u64 64),(R (R Z5508 u27 27) u91 91)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7472,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R Z2318 u46 46),Z3735,(R (R Z5847 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6832,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u30 30),Z7809,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2646,(R (R Z4895 u56 56) u120 120)⟩,⟨⟨Z599,(R Z6995 u28 28),Z599,Z599⟩,Z1762,(R Z2873 u120 120),(R (R Z5307 u56 56) u120 120)⟩,⟨⟨Z803,Z7172,Z803,Z803⟩,(R u71 Z2018 71),Z3373,Z5628⟩,⟨⟨(R Z1073 u69 69),(R Z7529 u28 28),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u126 (R u110 Z2393 110) 126),Z3805,(R (R (R Z6555 u28 28) u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18980 ok18980)
