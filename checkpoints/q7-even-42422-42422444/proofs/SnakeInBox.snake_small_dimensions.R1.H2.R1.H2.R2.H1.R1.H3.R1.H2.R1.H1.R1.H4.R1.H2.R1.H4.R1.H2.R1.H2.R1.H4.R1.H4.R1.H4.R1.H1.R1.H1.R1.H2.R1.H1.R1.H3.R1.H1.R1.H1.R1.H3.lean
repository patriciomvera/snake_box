import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548240924) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 8412670166292385923136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441764553) (lf 8560172032700990390284) (lf 119311441764553) (lf 119311441764553)) (lf 3244321)) (node (node (lf 42334217707533) (lf 8855446047466539712540) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515703) (lf 8634031101774372962380) (lf 1515703) (lf 1515703)) (node (lf 123709958062240) (lf 7010555466210603302938) (lf 123709958062240) (lf 123709958062240)) (lf 3375473)) (node (node (lf 10537312389) (lf 14362001448) (lf 10537312389) (lf 10537312389)) (node (lf 117111478853765) (lf 136353804124246) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 12349390886) (lf 132506789388489) (lf 132506789388489)) (lf 136348502523944)) (node (node (lf 4228112411) (lf 9150666019036560490540) (lf 4228112411) (lf 4228112411)) (node (lf 5302214727) (lf 6272640657369000624136) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 108864805060676) (lf 8121147495) (lf 8121147495)) (lf 1117004866834595916))) (node (node (node (lf 1204359) (lf 7896026204447548293148) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (node (lf 16711950553) (lf 104463537258516) (lf 16711950553) (lf 16711950553)) (lf 3359035)) (node (node (lf 1187979) (lf 1008900880973791272) (lf 1187979) (lf 1187979)) (node (lf 4362575901) (lf 125358016593996) (lf 4362575901) (lf 4362575901)) (node (lf 107598678058756990325784612) (lf 91270202834976) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3219847)) (node (node (lf 14563860617) (lf 15435874344) (lf 14563860617) (lf 14563860617)) (node (lf 56630687899719) (lf 8855491120846208843872) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925293) (lf 127554489745446) (lf 1925293) (lf 1925293)) (lf 900819990360948790)) (node (node (lf 53330676293661) (lf 8412634131997808754742) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295916739) (lf 7305766411889671651336) (lf 14295916739) (lf 14295916739)) (lf 1693419988130267224) (lf 1026938372113596502))) (node (node (node (lf 10000343173) (lf 7822320292945868685340) (lf 10000343173) (lf 10000343173)) (node (lf 91882494582086001678942224) (lf 8412670170690432434248) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241869909) (lf 828753600967917590) (lf 6241869909) (lf 6241869909)) (lf 3408201)) (node (node (lf 1140957193) (lf 963875879145439272) (lf 1140957193) (lf 1140957193)) (node (lf 1441187619047702576) (lf 8634085149367948017748) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076870068535266394278) (lf 891803990382395428) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 918820095219302428)) (node (node (lf 1269787) (lf 7822284272944942678060) (lf 1269787) (lf 1269787)) (node (lf 57730333745223) (lf 131956831289446) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080995317913796782) (lf 7453340386469849055280) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 900825483422728199)) (node (node (lf 12013854883) (lf 8412697182392592056374) (lf 12013854883) (lf 12013854883)) (node (lf 117112082825364) (lf 81373255860236) (lf 117112082825364) (lf 117112082825364)) (lf 3285391) (lf 1053965467436007520))) (node (node (node (lf 9740061023700435124228) (lf 8634031075386093895708) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282388627) (lf 8634103157169387765832) (lf 12282388627) (lf 12282388627)) (node (lf 1008928926708973774) (lf 108861718052886) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3318163)) (node (node (lf 10403111059) (lf 1080976068271767592) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 136353669906516) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 891817184522125348) (lf 66528037642341) (lf 66528037642341)) (lf 105562176487464)) (node (node (lf 18143888187405) (lf 8265096202707324796972) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044953874296258696) (lf 6125012661583527231496) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974947) (lf 999907981276201030) (lf 974947) (lf 974947)) (lf 12886040640)) (node (node (lf 1035927981061849222) (lf 7896107289032050409536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061571222) (lf 828753600296828940) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211535) (lf 1080992562758418538)))) (node (node (node (node (lf 155659) (lf 7379472334386467536924) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 15101272279) (lf 82473304375316) (lf 15101272279) (lf 15101272279)) (lf 3162407)) (node (node (lf 81000834017446539126980612) (lf 125354795368476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1581241) (lf 8043744298613848326220) (lf 1581241) (lf 1581241)) (node (lf 6913040483) (lf 999900282681540634) (lf 6913040483) (lf 6913040483)) (lf 3482023)) (node (node (lf 1237015) (lf 1035951066443415592) (lf 1237015) (lf 1237015)) (node (lf 125908377182341) (lf 125358956118106) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080992019110461640) (lf 1071957877524906022) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 819749699509993516)) (node (node (lf 10805829787) (lf 7822284278442500816950) (lf 10805829787) (lf 10805829787)) (node (lf 7449862223) (lf 7305658325498614562824) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 127556637229126) (lf 7986798647) (lf 7986798647)) (lf 1008922873824018516))) (node (node (node (lf 1335435) (lf 8855256896282189807644) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 9150666030031676768320) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 118757188632596) (lf 52232909840411) (lf 52232909840411)) (lf 3522875)) (node (node (lf 1695889) (lf 11543085096) (lf 1695889) (lf 1695889)) (node (lf 4362592303) (lf 9150666036628746534988) (lf 4362592303) (lf 4362592303)) (node (lf 127558718603460) (lf 891813892027105312) (lf 127558718603460) (lf 127558718603460)) (lf 3441021)) (node (node (lf 14563942549) (lf 16107044904) (lf 14563942549) (lf 14563942549)) (node (lf 127007083520195) (lf 131956428636256) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876173) (lf 7969786166841337839658) (lf 1876173) (lf 1876173)) (lf 963870384875814966)) (node (node (lf 12953329823) (lf 8412670160794827784246) (lf 12953329823) (lf 12953329823)) (node (lf 14698569923) (lf 8560172030501967134728) (lf 14698569923) (lf 14698569923)) (lf 136905708339384) (lf 1117010364392734806))) (node (node (node (lf 13221666949) (lf 7822338307344378200092) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912544912) (lf 8265105225299742343240) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321741) (lf 828755799991205910) (lf 6510321741) (lf 6510321741)) (lf 3457357)) (node (node (lf 3288604689) (lf 918844280247222312) (lf 3288604689) (lf 3288604689)) (node (lf 106115691323553) (lf 8634103163766457532500) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 792726996127137828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981870490002604060)) (node (node (lf 85232590831888008332066826) (lf 8486367059599694495788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166948361) (lf 136355146301546) (lf 48933166948361) (lf 48933166948361)) (node (lf 1076488969238724782) (lf 8560172052492199690288) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 918839886428602432)) (node (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (node (lf 52232775720983) (lf 6125012663782550487052) (lf 52232775720983) (lf 52232775720983)) (lf 3514795) (lf 15033524320))) (node (node (node (lf 900799099506311300) (lf 8043744272225569259548) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1507476) (lf 9150620998433449492552) (lf 1507476) (lf 1507476)) (node (lf 1008928926440472734) (lf 7010483408616565243930) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3514795)) (node (node (lf 14161240211) (lf 1008922871206674472) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 8855446079352376918102) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 14496235556) (lf 66527500738601) (lf 66527500738601)) (lf 112159514787880)) (node (node (lf 85837127663780156267462668) (lf 8265105209906579554348) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99739700883462732043010058) (lf 8191047997842755108872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13651122103079349665842) (lf 14497022040) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1026930675532202056)) (node (node (lf 22542605918217) (lf 9150485886046581620800) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777753) (lf 828755799320117260) (lf 1777753) (lf 1777753)) (lf 3293461) (lf 16107233392)))) (node (node (node (node (lf 548883) (lf 8486276978811053899804) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 117660629778496) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709622493385) (lf 828750302298767380) (lf 123709622493385) (lf 123709622493385)) (lf 3309863)) (node (node (lf 6346382602072256233604) (lf 9150638988642703196188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228210715) (lf 8855419052257054507084) (lf 4228210715) (lf 4228210715)) (node (lf 15369789635) (lf 8560172040397571784730) (lf 15369789635) (lf 15369789635)) (lf 3375481)) (node (node (lf 14429708439) (lf 15033172008) (lf 14429708439) (lf 14429708439)) (node (lf 8412670170696942895236) (lf 136354072559706) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 8560145025396877279270) (lf 61030076604459) (lf 61030076604459)) (lf 954857688331354156)) (node (node (lf 10671579287) (lf 8043681236124437119030) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 93467615510536) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 130856380121176) (lf 16712130743) (lf 16712130743)) (lf 1080980467862077524))) (node (node (node (lf 1597603) (lf 7896071240443822080028) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 7896125307828606435400) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066907) (lf 6125012669280108625942) (lf 122610245066907) (lf 122610245066907)) (lf 3440961)) (node (node (lf 1302663) (lf 1026920777309929512) (lf 1302663) (lf 1302663)) (node (lf 864796144030826654) (lf 8634040113371674230868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273252903) (lf 107762877497376) (lf 57731273252903) (lf 57731273252903)) (lf 3383707)) (node (node (lf 14563942537) (lf 7822239236948668891180) (lf 14563942537) (lf 14563942537)) (node (lf 7896134315035445444742) (lf 126459138850916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 1044936280029069354) (lf 1957999) (lf 1957999)) (lf 1026920779927552054)) (node (node (lf 15100813469) (lf 8043744286519220420662) (lf 15100813469) (lf 15100813469)) (node (lf 102762974726248130400632900) (lf 8781541966586139164680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 761917) (lf 1026940571136852058))) (node (node (node (lf 188423) (lf 8633995046589074866204) (lf 188423) (lf 188423)) (node (lf 1080969475564880016) (lf 117661166649416) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6241755165) (lf 7969786155846221561878) (lf 6241755165) (lf 6241755165)) (lf 3424597)) (node (node (lf 10805715081) (lf 1035937872303685672) (lf 10805715081) (lf 10805715081)) (node (lf 106115624272032) (lf 8634112170965712289876) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731273498697) (lf 101166881308708) (lf 57731273498697) (lf 57731273498697)) (lf 1080949681804935196)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 99135754527523827993837576) (lf 855780694075883568) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1657386792662138928) (lf 891817192172601406) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 963875882433953856)) (node (node (lf 30239724216359) (lf 8855473083357955145782) (lf 30239724216359) (lf 30239724216359)) (node (lf 65426780905495) (lf 7969687071156861091852) (lf 65426780905495) (lf 65426780905495)) (lf 3211529) (lf 1117018061242564708))) (node (node (node (lf 352267) (lf 117658213859356) (lf 352267) (lf 352267)) (node (lf 11437512784544503578646) (lf 128656283091016) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457348696) (lf 828753601236353050) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457381)) (node (node (lf 1220755) (lf 1080980466318344232) (lf 1220755) (lf 1220755)) (node (lf 55530505183301) (lf 8855464093750886432854) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129453998121) (lf 8560054953404329705510) (lf 62129453998121) (lf 62129453998121)) (lf 123154362794024)) (node (node (lf 87971467575444) (lf 119858310889516) (lf 87971467575444) (lf 87971467575444)) (node (lf 1679437) (lf 828750301493461000) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 1044953873154637912) (lf 1859795) (lf 1859795)) (lf 1117002668079775816)) (node (node (lf 57727112241161) (lf 8265060184905422045248) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332287348809) (lf 96766418878476) (lf 53332287348809) (lf 53332287348809)) (lf 3277079) (lf 774704900767809564)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672459788) (lf 119859653066816) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14564368585) (lf 91269397528596) (lf 14564368585) (lf 14564368585)) (lf 3309873)) (node (node (lf 7527046286980775231620) (lf 819749693805658152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 532541) (lf 8634085144969901506636) (lf 532541) (lf 532541)) (node (lf 15504007331) (lf 10737713184) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 12416376981) (lf 1117018059967332392) (lf 12416376981) (lf 12416376981)) (node (lf 47833655337027) (lf 125359358771296) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071985919098699946) (lf 108862791794726) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1080958477897957420)) (node (node (lf 14966841503) (lf 7822338321638029361206) (lf 14966841503) (lf 14966841503)) (node (lf 6107603027) (lf 8560081958509419560968) (lf 6107603027) (lf 6107603027)) (lf 2039929) (lf 14228185172))) (node (node (node (lf 2483101701) (lf 8633941003393546321948) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605737) (lf 112163608428616) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060489179290) (lf 87970996813846) (lf 122060489179290) (lf 122060489179290)) (lf 3162439)) (node (node (lf 1695903) (lf 1116992771199516712) (lf 1695903) (lf 1695903)) (node (lf 864796144030826654) (lf 8855419056655101018196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214755541699262988326) (lf 127554087092256) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 774704907143184412)) (node (node (lf 972878685320429716) (lf 9150404810258172526636) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1646665) (lf 9150666049822886068324) (lf 1646665) (lf 1646665)) (node (lf 132507192090855) (lf 855785096081817648) (lf 132507192090855) (lf 132507192090855)) (lf 1116992772206690358)) (node (node (lf 15101075617) (lf 8855401025763917086774) (lf 15101075617) (lf 15101075617)) (node (lf 119311307415701) (lf 127552476479496) (lf 119311307415701) (lf 119311307415701)) (lf 3195139) (lf 14630838362))) (node (node (node (lf 1237127) (lf 7896161312436369653788) (lf 1237127) (lf 1237127)) (node (lf 1499315) (lf 8634085142770878251080) (lf 1499315) (lf 1499315)) (node (lf 53332690001951) (lf 972878684648833046) (lf 53332690001951) (lf 53332690001951)) (lf 3359067)) (node (node (lf 1812111379) (lf 954875276826345512) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 9150639019429028773972) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 1507364) (lf 62129454243881) (lf 62129454243881)) (lf 10470121500)) (node (node (lf 51129505521691) (lf 7822338316140471222316) (lf 51129505521691) (lf 51129505521691)) (node (lf 1044953874296258756) (lf 81372987424776) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507192074417) (lf 999903583229689918) (lf 132507192074417) (lf 132507192074417)) (lf 1080969473014235200)) (node (node (lf 88858040197222780681601030) (lf 131953610063926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 135804250415303) (lf 855760899175383052) (lf 135804250415303) (lf 135804250415303)) (lf 3178765) (lf 1117019160485757030))) (node (node (node (lf 1400971) (lf 8855419025868775440412) (lf 1400971) (lf 1400971)) (node (lf 7010591510958326464662) (lf 7896161338824648720460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401323098144) (lf 8560036932408750424090) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457383)) (node (node (lf 14295474325) (lf 1035945568885194792) (lf 14295474325) (lf 14295474325)) (node (lf 117111747289283) (lf 9150639020528540401750) (lf 117111747289283) (lf 117111747289283)) (node (lf 136905372803303) (lf 7969786164642314584102) (lf 136905372803303) (lf 136905372803303)) (lf 126453166161960)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 1495245658989821964) (lf 792708304429416456) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 991349) (lf 108864402407486) (lf 991349) (lf 991349)) (lf 1026932874555457612)) (node (node (lf 57727649128457) (lf 9150503900445091135552) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526963769429) (lf 12349177868) (lf 66526963769429) (lf 66526963769429)) (lf 3244315) (lf 1008892084880736284))))) (node (node (node (node (node (lf 155653) (lf 10469310492) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 8634031095177303195712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14564384981) (lf 108861046964236) (lf 14564384981) (lf 14564384981)) (lf 3277089)) (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 8855392030659290234956) (lf 16711622839) (lf 16711622839)) (node (lf 15101313184) (lf 855785094605422618) (lf 15101313184) (lf 15101313184)) (lf 3408241)) (node (node (lf 117108525670533) (lf 1117012562409111592) (lf 117108525670533) (lf 117108525670533)) (node (lf 125907571875973) (lf 8634085152666482901082) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 972878685722574886) (lf 136904835899593) (lf 136904835899593)) (lf 136348770959400)) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 6375989323) (lf 6494001586253917896712) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 118760409858116) (lf 8121147479) (lf 8121147479)) (lf 13691347020))) (node (node (node (lf 1335431) (lf 8043600157037493141532) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (node (lf 16711885001) (lf 8560145015501272629268) (lf 16711885001) (lf 16711885001)) (lf 3391803)) (node (node (lf 1187975) (lf 1035922479140667432) (lf 1187975) (lf 1187975)) (node (lf 4094009373) (lf 8634112166567665778764) (lf 4094009373) (lf 4094009373)) (node (lf 13134604255219358924836) (lf 828755800662294560) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3375485)) (node (node (lf 14564139159) (lf 1117021358502264872) (lf 14564139159) (lf 14564139159)) (node (lf 98530627489893313900199942) (lf 9150639026026098540640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974501) (lf 828759099868315690) (lf 1974501) (lf 1974501)) (lf 918834388870463542)) (node (node (lf 10625612834976808796176) (lf 8855355989767643299894) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295916691) (lf 104462731952136) (lf 14295916691) (lf 14295916691)) (lf 136905775456473) (lf 1035945571099918422))) (node (node (node (lf 13221568645) (lf 8043681221830785957916) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607919) (lf 8634031099575349706824) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869901) (lf 7010510428015306260502) (lf 6241869901) (lf 6241869901)) (lf 3457353)) (node (node (lf 2214731789) (lf 1008911876090232872) (lf 2214731789) (lf 2214731789)) (node (lf 1441187619047702560) (lf 8855446078252865290324) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8781695141208057757862) (lf 909818389160312868) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 954848891969896476)) (node (node (lf 2080612379) (lf 7896071249239915102252) (lf 2080612379) (lf 2080612379)) (node (lf 48933166964745) (lf 136354877866086) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 7969849220534656024624) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 900825483422728203)) (node (node (lf 15235080355) (lf 119858981978166) (lf 15235080355) (lf 15235080355)) (node (lf 118761551593620) (lf 5682272791614206427148) (lf 118761551593620) (lf 118761551593620)) (lf 3318163) (lf 1117015861950873696))) (node (node (node (lf 9740205138888510980100) (lf 8855392004271011168284) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1507506) (lf 8855464086054305038408) (lf 1507506) (lf 1507506)) (node (lf 8265145767599913156766) (lf 118757322850326) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408225)) (node (node (lf 12013723795) (lf 1117004865827602472) (lf 12013723795) (lf 12013723795)) (node (lf 15235326147) (lf 119861129461846) (lf 15235326147) (lf 15235326147)) (node (lf 62129454227529) (lf 13153894436) (lf 62129454227529) (lf 62129454227529)) (lf 105562444922920)) (node (node (lf 33537319477269) (lf 8634031084182186917932) (lf 33537319477269) (lf 33537319477269)) (node (lf 1663051) (lf 7231817306008113594376) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 13557497930) (lf 974931) (lf 974931)) (lf 918844284475113544)) (node (node (lf 1035927981531652230) (lf 8265042170506912530496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9076770979996205891734) (lf 7010510422517748121612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303) (lf 1117021359777448042)))) (node (node (node (node (lf 286731) (lf 7822194192156302082076) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 8265105220901695832128) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762043081) (lf 828747003763834900) (lf 136903762043081) (lf 136903762043081)) (lf 3211559)) (node (node (lf 86321394720901) (lf 8634112140179386712092) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711688377) (lf 8265105227498765598796) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 7305766421785276301338) (lf 7181475939) (lf 7181475939)) (lf 3359091)) (node (node (lf 10256632915856606773254) (lf 1053965465221333032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172896167502018) (lf 126458467762266) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117024664621465800) (lf 7305766428382346068006) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 864785690750451719)) (node (node (lf 10805829783) (lf 105565330604086) (lf 10805829783) (lf 10805829783)) (node (lf 13893198023) (lf 91268592222216) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 127556905664586) (lf 7986667575) (lf 7986667575)) (lf 1008922874092453972))) (node (node (node (lf 1597579) (lf 100066027552796) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 131954281152576) (lf 12819243183) (lf 12819243183)) (node (lf 12765570287955625001034) (lf 122055723565076) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3350935)) (node (node (lf 1302667) (lf 954863182198259752) (lf 1302667) (lf 1302667)) (node (lf 35738356211759) (lf 136353133035596) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 12349341728) (lf 1892455) (lf 1892455)) (lf 3473789)) (node (node (lf 12416360585) (lf 16643981352) (lf 12416360585) (lf 12416360585)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876141) (lf 909828291207708714) (lf 1876141) (lf 1876141)) (lf 963870385144250422)) (node (node (lf 15100813471) (lf 8855392018564662329398) (lf 15100813471) (lf 15100813471)) (node (lf 1744981) (lf 108860778528776) (lf 1744981) (lf 1744981)) (lf 136905708208312) (lf 14362402902))) (node (node (node (lf 882786900221427845) (lf 7896125283639350624284) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1080969475564880044) (lf 8412679177889687191624) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510321693) (lf 828759098526138390) (lf 6510321693) (lf 6510321693)) (lf 3490125)) (node (node (lf 9731940489) (lf 954873077803057192) (lf 9731940489) (lf 9731940489)) (node (lf 106115288670369) (lf 8855464092651374805076) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 101166478606372) (lf 1908841) (lf 1908841)) (lf 1008892087766876188)) (node (node (lf 711654513434574986) (lf 8633941012189639344172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 57729259970569) (lf 136355548954736) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 108863462883376) (lf 1974385) (lf 1974385)) (lf 954868679756480519)) (node (node (lf 10773096719422698307588) (lf 8634103147273783115830) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48934106488855) (lf 6272586616372495335436) (lf 48934106488855) (lf 48934106488855)) (lf 3547567) (lf 1035953267681312868))) (node (node (node (lf 1138699) (lf 8265105201110486532124) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 126457259802696) (lf 1499191) (lf 1499191)) (node (lf 1004422578034032798) (lf 7969714100451206758426) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375461)) (node (node (lf 1220629) (lf 1026937269984591912) (lf 1220629) (lf 1220629)) (node (lf 8338874188302428700867) (lf 9150593984532266614870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139051561) (lf 15570108452) (lf 57731139051561) (lf 57731139051561)) (lf 116557292929064)) (node (node (lf 85837127663781805736230924) (lf 8855401020266358947884) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 120410282221763) (lf 720650709586149384) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 14899675230) (lf 2023651) (lf 2023651)) (lf 1035937874786959432)) (node (node (lf 57727112241189) (lf 109964048269376) (lf 57727112241189) (lf 57727112241189)) (node (lf 53332287348821) (lf 7010528436916257636364) (lf 53332287348821) (lf 53332287348821)) (lf 3162391) (lf 16107266160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633850931400998748188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 8265123235300205346880) (lf 33538393350157) (lf 33538393350157)) (node (lf 136904298930389) (lf 7010483405318030360596) (lf 136904298930389) (lf 136904298930389)) (lf 3195179)) (node (node (lf 7526974222789667537028) (lf 128653330300956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1414164371881738282) (lf 119860458373196) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15369789603) (lf 108861986488346) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 14429905047) (lf 1035953265466703912) (lf 14429905047) (lf 14429905047)) (node (lf 8412670172895966150788) (lf 8634103170363527299168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098570) (lf 8781505954281794551846) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008900883859898412)) (node (node (lf 12819095707) (lf 8265042165009354391606) (lf 12819095707) (lf 12819095707)) (node (lf 16040845519) (lf 8191120055436793167880) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 130857453863016) (lf 16577781975) (lf 16577781975)) (lf 1080980468130512980))) (node (node (node (lf 7158066364012550996100) (lf 8043645193033766928412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 8043699260418551283784) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 828747003898052630) (lf 122610245001371) (lf 122610245001371)) (lf 3473729)) (node (node (lf 1433735) (lf 1035927976698888232) (lf 1433735) (lf 1433735)) (node (lf 105565935550638) (lf 8855401042256591503444) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808136231) (lf 8560172043696106668064) (lf 61029808136231) (lf 61029808136231)) (lf 9060024331)) (node (node (lf 14564139169) (lf 8264961094718503436332) (lf 14564139169) (lf 14564139169)) (node (lf 8486430125394151096454) (lf 8855491123045232099428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 7453340383171314171946) (lf 62129856929895) (lf 62129856929895)) (lf 1035927979182309430)) (node (node (lf 123708011454621) (lf 8265105215404137693238) (lf 123708011454621) (lf 123708011454621)) (node (lf 102762974726248130400632852) (lf 111059801817096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 208914994659388) (lf 1053962168901124186))) (node (node (node (lf 319495) (lf 8855355975473992138780) (lf 319495) (lf 319495)) (node (lf 1080969475564863632) (lf 8412697192288196706376) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1826911) (lf 855785094336987158) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 11879456905) (lf 1080973869248479272) (lf 11879456905) (lf 11879456905)) (node (lf 106115624206496) (lf 8855473099850629562452) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731273498665) (lf 11811553316) (lf 57731273498665) (lf 57731273498665)) (lf 1116978478555529244)) (node (node (lf 18143888236565) (lf 8265042159511796252716) (lf 18143888236565) (lf 18143888236565)) (node (lf 119310502125765) (lf 1507445) (lf 119310502125765) (lf 119310502125765)) (node (lf 1657386792662138928) (lf 909831590682116158) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 981890281211904064)) (node (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (node (lf 103367511432038939215151174) (lf 828750301761896460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913) (lf 15301959780))) (node (node (node (lf 614411) (lf 8265123215508996046876) (lf 614411) (lf 614411)) (node (lf 105015777091763) (lf 9150666034429723279432) (lf 105015777091763) (lf 105015777091763)) (node (lf 12986944728738600517664) (lf 7010510430214329516058) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506533)) (node (node (lf 14295408787) (lf 1117009263874179112) (lf 14295408787) (lf 14295408787)) (node (lf 55531042054213) (lf 9150611998930776129622) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500509225) (lf 8781415882289246978086) (lf 66527500509225) (lf 66527500509225)) (lf 125353386082344)) (node (node (lf 87971467575436) (lf 8412724198492798189612) (lf 87971467575436) (lf 87971467575436)) (node (lf 42336231399437) (lf 7305631303900850290696) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 1071978769453793374) (lf 1859763) (lf 1859763)) (lf 13422878792)) (node (node (lf 26940786647049) (lf 8412634137495366893632) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526963769431) (lf 7969786150348663422988) (lf 66526963769431) (lf 66526963769431)) (lf 3293463) (lf 819740897712603164)))) (node (node (node (node (lf 1335429) (lf 7084369465202851627036) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 8412724209487914467392) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711885013) (lf 96766955749396) (lf 16711885013) (lf 16711885013)) (lf 3359031)) (node (node (lf 385055) (lf 864785690750451752) (lf 385055) (lf 385055)) (node (lf 499757) (lf 8855446073854818779212) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 6494001599448057430048) (lf 1876069) (lf 1876069)) (lf 3506553)) (node (node (lf 14563860629) (lf 15301640232) (lf 14563860629) (lf 14563860629)) (node (lf 56629748359235) (lf 8634112177562782056544) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974507) (lf 111061815083046) (lf 1974507) (lf 1974507)) (lf 1116987274916986924)) (node (node (lf 1318945) (lf 7896125297933001785398) (lf 1318945) (lf 1318945)) (node (lf 6107619411) (lf 12349145096) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164312) (lf 14228217940))) (node (node (node (lf 1409392645) (lf 9150449837458353291292) (lf 1409392645) (lf 1409392645)) (node (lf 62125695672361) (lf 7896161336625625464904) (lf 62125695672361) (lf 62125695672361)) (node (lf 120410617757850) (lf 792716001010810902) (lf 120410617757850) (lf 120410617757850)) (lf 3227975)) (node (node (lf 1695919) (lf 12214255656) (lf 1695919) (lf 1695919)) (node (lf 105015575691422) (lf 119860995244116) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407277777095) (lf 765703198936973348) (lf 131407277777095) (lf 131407277777095)) (lf 819740903148535836)) (node (node (lf 972878684649324680) (lf 100067101294636) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 48933166964805) (lf 131956697071716) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058063) (lf 12349472816) (lf 132507192058063) (lf 132507192058063)) (lf 1116992772475125814)) (node (node (lf 8265006124671624773776) (lf 9150548930943806783542) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118761551708356) (lf 130851011411976) (lf 118761551708356) (lf 118761551708356)) (lf 3219847) (lf 14630871130))) (node (node (node (lf 1368199) (lf 8043735265026314502172) (lf 1368199) (lf 1368199)) (node (lf 1466531) (lf 9150593976835685220424) (lf 1466531) (lf 1466531)) (node (lf 123710025195735) (lf 999900282413105174) (lf 123710025195735) (lf 123710025195735)) (lf 3391835)) (node (node (lf 1812127763) (lf 963882476215304232) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 128657088397396) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 118759604551716) (lf 66527500755017) (lf 66527500755017)) (lf 94567060045864)) (node (node (lf 15944730714125) (lf 8265060173910305767468) (lf 15944730714125) (lf 15944730714125)) (node (lf 972888033719779464) (lf 6493929528659879837704) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175145137) (lf 13154844740) (lf 16175145137) (lf 16175145137)) (lf 1116998269764829248)) (node (node (lf 88859811084653856798556166) (lf 136351656640566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 122609976631495) (lf 9395535884) (lf 122609976631495) (lf 122609976631495)) (lf 3195149) (lf 1117019160754192486))) (node (node (node (lf 1663115) (lf 119857237147676) (lf 1663115) (lf 1663115)) (node (lf 9076626847213796245654) (lf 8265096220299510841420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179297) (lf 6494019610548032061466) (lf 123710025179297) (lf 123710025179297)) (lf 3359083)) (node (node (lf 1220741) (lf 1053959967663112232) (lf 1220741) (lf 1220741)) (node (lf 125908377182403) (lf 128657222615126) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789404873) (lf 8560081975002093977638) (lf 132506789404873) (lf 132506789404873)) (lf 128652189450280)) (node (node (lf 2214846487) (lf 8634103141776224976940) (lf 2214846487) (lf 2214846487)) (node (lf 112713566560397) (lf 101164196855816) (lf 112713566560397) (lf 112713566560397)) (node (lf 958565) (lf 118760007204926) (lf 958565) (lf 958565)) (lf 1053954472319729740)) (node (node (lf 7181017131) (lf 112163071557696) (lf 7181017131) (lf 7181017131)) (node (lf 66526426865737) (lf 7305766414088694906892) (lf 66526426865737) (lf 66526426865737)) (lf 3490077) (lf 1035913683047612444))))) (node (node (node (node (node (lf 286725) (lf 6715389547731715719196) (lf 286725) (lf 286725)) (node (lf 1053936882281627786) (lf 8855392024062220468288) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709622509769) (lf 122055186694156) (lf 123709622509769) (lf 123709622509769)) (lf 3195173)) (node (node (lf 80999653353768227677749252) (lf 8634103132980131954716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953526455) (lf 9150539935839179931724) (lf 12953526455) (lf 12953526455)) (node (lf 123709958062240) (lf 12349292570) (lf 123709958062240) (lf 123709958062240)) (lf 3441009)) (node (node (lf 14295474325) (lf 14630469672) (lf 14295474325) (lf 14295474325)) (node (lf 125908377247941) (lf 123159932829786) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 999900283486847014) (lf 136905372803273) (lf 136905372803273)) (lf 1105960)) (node (node (lf 4228112407) (lf 7379562420672666271798) (lf 4228112407) (lf 4228112407)) (node (lf 6375989319) (lf 828753600028393480) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 127556503011396) (lf 8121147447) (lf 8121147447)) (lf 963886877550231636))) (node (node (node (lf 1597575) (lf 8264961085922410414108) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 126456722931776) (lf 4228243495) (lf 4228243495)) (node (lf 9150593986187843240136) (lf 107762072190996) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3440955)) (node (node (lf 1302673) (lf 1080958476085461032) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 126457528238156) (lf 1564735) (lf 1564735)) (node (lf 15638241507) (lf 96767761055776) (lf 15638241507) (lf 15638241507)) (lf 3391869)) (node (node (lf 10805747849) (lf 15704342568) (lf 10805747849) (lf 10805747849)) (node (lf 98531217821735768159698950) (lf 128657893703776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974477) (lf 7010555475006696325162) (lf 1974477) (lf 1974477)) (lf 954863185621057590)) (node (node (lf 10625756950164884652048) (lf 112162400469046) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14698602707) (lf 8560145008904202862600) (lf 14698602707) (lf 14698602707)) (lf 136904835801273) (lf 1053959969877868630))) (node (node (node (lf 10000375941) (lf 8412616103305648078876) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 9150539933640156676168) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869853) (lf 91269531746326) (lf 6241869853) (lf 6241869853)) (lf 3162443)) (node (node (lf 2214731785) (lf 1116998268757737512) (lf 2214731785) (lf 2214731785)) (node (lf 1441187618913386528) (lf 9150593983432754987092) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9076843046387410583718) (lf 11140382756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 954848892238331932)) (node (node (lf 1946378259) (lf 8265006130714777223212) (lf 1946378259) (lf 1946378259)) (node (lf 57729259986953) (lf 9150666053121420951658) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317913600174) (lf 8191210149419573297200) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 918839882200645639)) (node (node (lf 12013887651) (lf 8412724203990356328502) (lf 12013887651) (lf 12013887651)) (node (lf 1761367) (lf 828744804203675660) (lf 1761367) (lf 1761367)) (lf 3449251) (lf 1117015862219309152))) (node (node (node (lf 9740205152082650513412) (lf 9150539909450900865052) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12349489300) (lf 9150611991234194735176) (lf 12349489300) (lf 12349489300)) (node (lf 1008928926708973726) (lf 127553416003606) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3440993)) (node (node (lf 14161207443) (lf 13690830888) (lf 14161207443) (lf 14161207443)) (node (lf 13624729795) (lf 8412724221582542372950) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 1044942872669356068) (lf 62129454227497) (lf 62129454227497)) (lf 109960491499560)) (node (node (lf 85837127663781805736280084) (lf 8855392013067104190508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829174317131) (lf 7453178234893030866952) (lf 58829174317131) (lf 58829174317131)) (node (lf 974899) (lf 999910180299456586) (lf 974899) (lf 974899)) (lf 954873081494143048)) (node (node (lf 8486322024707295297670) (lf 8412616123096857378880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061472918) (lf 91268860657676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260687) (lf 15704612970)))) (node (node (node (node (lf 548875) (lf 7895981168451274506268) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 8412679173491640680512) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384969) (lf 7010456383720266088468) (lf 14564384969) (lf 14564384969)) (lf 3227943)) (node (node (lf 95118293049477) (lf 8855473069064303984668) (lf 95118293049477) (lf 95118293049477)) (node (lf 2039993) (lf 8412679180088710447180) (lf 2039993) (lf 2039993)) (node (lf 7181492323) (lf 7453340374375221149722) (lf 7181492323) (lf 7181492323)) (lf 3391859)) (node (node (lf 10256777031044682629126) (lf 1080987063388209192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7822338331541218279556) (lf 128657491050586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664621449416) (lf 7453340380972290916390) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 864785690750451723)) (node (node (lf 12819112095) (lf 7527172402059630149686) (lf 12819112095) (lf 12819112095)) (node (lf 14966972619) (lf 8560036922513145774088) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 130855440597066) (lf 16712130791) (lf 16712130791)) (lf 1026937272601968724))) (node (node (node (lf 1335443) (lf 7527136358968959959068) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (node (lf 12765570287955625000986) (lf 127553281785876) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3375425)) (node (node (lf 1433739) (lf 963870381587218472) (lf 1433739) (lf 1433739)) (node (lf 4228309039) (lf 8265105231896812109908) (lf 4228309039) (lf 4228309039)) (node (lf 61029942616135) (lf 972878685319921696) (lf 61029942616135) (lf 61029942616135)) (lf 3506557)) (node (node (lf 14563844233) (lf 7084369473998944649260) (lf 14563844233) (lf 14563844233)) (node (lf 127007486173379) (lf 8855473108646722584676) (lf 127007486173379) (lf 127007486173379)) (node (lf 1679533) (lf 972878685991010346) (lf 1679533) (lf 1679533)) (lf 981884783653765174)) (node (node (lf 10805813393) (lf 9150539923744552026166) (lf 10805813393) (lf 10805813393)) (node (lf 51132995625029) (lf 7969885227341442498568) (lf 51132995625029) (lf 51132995625029)) (lf 1121531562716496056) (lf 14362435670))) (node (node (node (lf 1105927) (lf 8265060165114212745244) (lf 1105927) (lf 1105927)) (node (lf 1080961229026328720) (lf 8634040106774604464200) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6241820749) (lf 7305703369191469744150) (lf 6241820749) (lf 6241820749)) (lf 3375445)) (node (node (lf 10805715085) (lf 1008916274136809512) (lf 10805715085) (lf 10805715085)) (node (lf 869299194036617376) (lf 9150611997831264501844) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243941) (lf 891806189405683748) (lf 62129454243941) (lf 62129454243941)) (lf 1035913685262712860)) (node (node (lf 981871590655615114) (lf 8855301941074556616748) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 57730333745161) (lf 747674511809495052) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 118759067680816) (lf 62129856913457) (lf 62129856913457)) (lf 954868679756480523)) (node (node (lf 88255274378863047984037892) (lf 8855464076158700388406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834326425623) (lf 828747003226963980) (lf 47834326425623) (lf 47834326425623)) (lf 3383707) (lf 1080989263955099748))) (node (node (node (lf 106507) (lf 8412679153700431380508) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 8855491107652069310536) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 101165404815386) (lf 1843297) (lf 1843297)) (lf 3391845)) (node (node (lf 1243008891726479364) (lf 1035944469373550632) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1613893) (lf 123159664394326) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 828755801064947750) (lf 66528037642313) (lf 66528037642313)) (lf 117656804573224)) (node (node (lf 88521223348365) (lf 117659287601196) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634004080183119200394) (lf 6125039683181291503624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023635) (lf 15570763880) (lf 2023635) (lf 2023635)) (lf 1053952273296474184)) (node (node (lf 26940786663433) (lf 7822338327135587500096) (lf 26940786663433) (lf 26940786663433)) (node (lf 48934106603593) (lf 93467883945996) (lf 48934106603593) (lf 48934106603593)) (lf 3211543) (lf 16644104312)))) (node (node (node (node (lf 1106053) (lf 8855211860285916020764) (lf 1106053) (lf 1106053)) (node (lf 11068316686594672508964) (lf 8412697187890150195264) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 15101272277) (lf 87970862596116) (lf 15101272277) (lf 15101272277)) (lf 3457325)) (node (node (lf 7527046280383705464964) (lf 131951865233436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1414164371881738266) (lf 8412724216084984234060) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 15772475619) (lf 747685501624156192) (lf 15772475619) (lf 15772475619)) (lf 3424633)) (node (node (lf 7896026205551422750854) (lf 1053967664244621352) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172896167501956) (lf 8855464099248444571744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098538) (lf 107763280150566) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1035922481355735084)) (node (node (lf 14966579355) (lf 8412616117599299239990) (lf 14966579355) (lf 14966579355)) (node (lf 1728595) (lf 828759097586614280) (lf 1728595) (lf 1728595)) (lf 16577781943) (lf 1117009264881107028))) (node (node (node (lf 872488965) (lf 8265006121918684200988) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 8265060189303468556360) (lf 16040583343) (lf 16040583343)) (node (lf 122060489244874) (lf 6125039690877872898070) (lf 122060489244874) (lf 122060489244874)) (lf 3522881)) (node (node (lf 1695879) (lf 1053942375476805672) (lf 1695879) (lf 1695879)) (node (lf 105565935550622) (lf 9150548947436481200212) (lf 105565935550622) (lf 105565935550622)) (node (lf 108203214782563847118798918) (lf 108862389141536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 105562176487435)) (node (node (lf 828750302433935496) (lf 8412535047308448284716) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8486466157489772093574) (lf 9150639028225121796196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856929871) (lf 8191210146121038413866) (lf 62129856929871) (lf 62129856929871)) (lf 1053942377691824182)) (node (node (lf 12953329809) (lf 8412679167994082541622) (lf 12953329809) (lf 12953329809)) (node (lf 102762974726246480931749908) (lf 118756383326216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162371) (lf 1080983766665396314))) (node (node (node (lf 581639) (lf 9150503880653881835548) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 119860189937736) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 909828289865531414) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 11879587985) (lf 1117002666804314152) (lf 11879587985) (lf 11879587985)) (node (lf 106115221553312) (lf 126458065109076) (lf 106115221553312) (lf 106115221553312)) (node (lf 66528037642343) (lf 972874282441244708) (lf 66528037642343) (lf 66528037642343)) (lf 1116978478823964700)) (node (node (lf 18143888236557) (lf 9150485875051465343020) (lf 18143888236557) (lf 18143888236557)) (node (lf 128106595147913) (lf 5682227753418909384712) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317723664432) (lf 12752191550) (lf 202317723664432) (lf 202317723664432)) (lf 1026926277485690944)) (node (node (lf 30239724199971) (lf 8855491097756464660534) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311441748167) (lf 7010483400919983849484) (lf 119311441748167) (lf 119311441748167)) (lf 3260681) (lf 1053968765970890854))) (node (node (node (lf 1155211) (lf 8412697168098940895260) (lf 1155211) (lf 1155211)) (node (lf 105015642841255) (lf 131954818023496) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457348640) (lf 7305658335394219212826) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3539301)) (node (node (lf 14295408787) (lf 14227767336) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 8855473100950141190230) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 828759099599880230) (lf 136904835916005) (lf 136904835916005)) (lf 125353654517800)) (node (node (lf 86321998758028) (lf 8634085127377715462188) (lf 86321998758028) (lf 86321998758028)) (node (lf 1495245658989871172) (lf 87970057289736) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1728691) (lf 1071984267011932264) (lf 1728691) (lf 1728691)) (lf 954875280517398604)) (node (node (lf 57727649128485) (lf 8633995066380284166208) (lf 57727649128485) (lf 57727649128485)) (node (lf 66526426882121) (lf 855785093665898508) (lf 66526426882121) (lf 66526426882121)) (lf 3326231) (lf 918820090991149084)))) (node (node (node (node (lf 1597573) (lf 7379517370382741323804) (lf 1597573) (lf 1597573)) (node (lf 11879686285) (lf 8855446067257749012544) (lf 11879686285) (lf 11879686285)) (node (lf 136904298930377) (lf 12349243412) (lf 136904298930377) (lf 136904298930377)) (lf 3424567)) (node (node (lf 647215) (lf 954857684640038952) (lf 647215) (lf 647215)) (node (lf 499741) (lf 123158993305676) (lf 499741) (lf 499741)) (node (lf 13134604255219359170628) (lf 828753601639006240) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3539321)) (node (node (lf 12416458903) (lf 1080990361923141672) (lf 12416458903) (lf 12416458903)) (node (lf 47834058006599) (lf 8855473106447699329120) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 118758396592166) (lf 1925349) (lf 1925349)) (lf 11543863340)) (node (node (lf 35736342749213) (lf 8043699250522946633782) (lf 35736342749213) (lf 35736342749213)) (node (lf 14430150867) (lf 972878683709308936) (lf 14430150867) (lf 14430150867)) (lf 1693419988264583272) (lf 981902375571374166))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 8043735289215570313288) (lf 62126769446957) (lf 62126769446957)) (node (lf 999919527894007962) (lf 891795194289356822) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743)) (node (node (lf 7600842271574581133446) (lf 918839882200645672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1581121) (lf 8412724220483030745172) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 792724797103849508) (lf 128108608413863) (lf 128108608413863)) (lf 819740903416971292)) (node (node (lf 972878685320429704) (lf 7379562415175108132908) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 57729259987013) (lf 136354743648356) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058031) (lf 972878686393663536) (lf 132507192058031) (lf 132507192058031)) (lf 12214919222)) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (node (lf 118761551708308) (lf 828743704692031500) (lf 118761551708308) (lf 118761551708308)) (lf 3227907) (lf 1026943869671735392))) (node (node (node (lf 1630343) (lf 8265096193911231774748) (lf 1630343) (lf 1630343)) (node (lf 1466515) (lf 123158724870216) (lf 1466515) (lf 1466515)) (node (lf 123710025162959) (lf 7305766419586253045782) (lf 123710025162959) (lf 123710025162959)) (lf 3473755)) (node (node (lf 10134659219) (lf 1008918473160097832) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 9150666041026793046100) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 127555697704996) (lf 66527500754985) (lf 66527500754985)) (lf 94567328481320)) (node (node (lf 33537051025429) (lf 112161729380396) (lf 33537051025429) (lf 33537051025429)) (node (lf 1044945627757707400) (lf 7305586267904576503816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507124957360) (lf 1044942878038360132) (lf 132507124957360) (lf 132507124957360)) (lf 1116998270033264704)) (node (node (lf 819750800901554310) (lf 7527172407557188288576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9076798002144061571270) (lf 972854491231846412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301) (lf 15436144742))) (node (node (node (lf 1155085) (lf 8412724189696705167388) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 8412670172889455689804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101313240) (lf 828755800259641370) (lf 15101313240) (lf 15101313240)) (lf 3457387)) (node (node (lf 14295408773) (lf 1080981565829988392) (lf 14295408773) (lf 14295408773)) (node (lf 117111747322053) (lf 9150666042126304673878) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915977) (lf 891813892429758502) (lf 136904835915977) (lf 136904835915977)) (lf 131950455947304)) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (node (lf 13758931085) (lf 9127100424) (lf 13758931085) (lf 13758931085)) (node (lf 958549) (lf 122058542137406) (lf 958549) (lf 958549)) (lf 1080976069815566412)) (node (node (lf 7181033515) (lf 7896161332227578953792) (lf 7181033515) (lf 7181033515)) (node (lf 66526963769417) (lf 8560145011103226118156) (lf 66526963769417) (lf 66526963769417)) (lf 3522845) (lf 1053928081825529884))))) (node (node (node (node (node (lf 548869) (lf 7084324429206577840156) (lf 548869) (lf 548869)) (node (lf 1053937981793255562) (lf 9150539929242110165056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 136904298930391) (lf 127552744914956) (lf 136904298930391) (lf 136904298930391)) (lf 3309861)) (node (node (lf 81000833945388945089052676) (lf 8855464061865049227292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622839) (lf 116561923440716) (lf 16711622839) (lf 16711622839)) (node (lf 15101264032) (lf 972878684917268506) (lf 15101264032) (lf 15101264032)) (lf 3457393)) (node (node (lf 14295408773) (lf 1026943867054456872) (lf 14295408773) (lf 14295408773)) (node (lf 117111747289221) (lf 8634103167064992415834) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465828) (lf 1044936279760633894) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 1138728)) (node (node (lf 6375596055) (lf 7527136373262611120182) (lf 6375596055) (lf 6375596055)) (node (lf 7449731143) (lf 7010510420318724866056) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 118760544075846) (lf 7986798679) (lf 7986798679)) (lf 981901276328181844))) (node (node (node (lf 1204363) (lf 8412535038512355262492) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 128655746220096) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 108861583835156) (lf 1794139) (lf 1794139)) (lf 3506491)) (node (node (lf 1433745) (lf 1116987273641295912) (lf 1433745) (lf 1433745)) (node (lf 4362592311) (lf 128656551526476) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 855785095008075808) (lf 15638241477) (lf 15638241477)) (lf 3416479)) (node (node (lf 12416458901) (lf 1117024657037197352) (lf 12416458901) (lf 12416458901)) (node (lf 118210990497987) (lf 9150666047623862812768) (lf 118210990497987) (lf 118210990497987)) (node (lf 1974445) (lf 7453277332776530870314) (lf 1974445) (lf 1974445)) (lf 954863185889493046)) (node (node (lf 10805829789) (lf 8265096208204882935862) (lf 10805829789) (lf 10805829789)) (node (lf 14430134467) (lf 107761266884616) (lf 14430134467) (lf 14430134467)) (lf 136905708339416) (lf 1080981567373705302))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607889) (lf 116561655005256) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510321749) (lf 6494019608349008805910) (lf 6510321749) (lf 6510321749)) (lf 3391821)) (node (node (lf 3288473609) (lf 12885426216) (lf 3288473609) (lf 3288473609)) (node (lf 106115691389105) (lf 123159530176596) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266164902) (lf 1044926379994693668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 963856091224653852)) (node (node (lf 6107144219) (lf 8412580083304722071596) (lf 6107144219) (lf 6107144219)) (node (lf 57730333745221) (lf 131957099724906) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080995317645164718) (lf 107763951239216) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 918839882200645643)) (node (node (lf 15235113123) (lf 8855446061760190873654) (lf 15235113123) (lf 15235113123)) (node (lf 52232775721031) (lf 82472767504396) (lf 52232775721031) (lf 52232775721031)) (lf 3482023) (lf 15033491552))) (node (node (node (lf 13490004101) (lf 116558702215196) (lf 13490004101) (lf 13490004101)) (node (lf 1458324) (lf 125357748158536) (lf 1458324) (lf 1458324)) (node (lf 1008928926708908190) (lf 828750302701420570) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490145)) (node (node (lf 12013756563) (lf 963886874261880872) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 8634085150467459645526) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 13288128548) (lf 66527500738633) (lf 66527500738633)) (lf 112159246352424)) (node (node (lf 85837127663781805736280076) (lf 116559775957036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979623499) (lf 84671522357256) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1044946176573243466) (lf 811091) (lf 811091)) (lf 1008916277022687304)) (node (node (lf 26940786663461) (lf 8855337980866691924032) (lf 26940786663461) (lf 26940786663461)) (node (lf 9076798001593970114710) (lf 6494019602851450667020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157) (lf 1117024658312331376)))) (node (node (node (node (lf 286739) (lf 8412490002516081475612) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 8855401031261475225664) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711885015) (lf 7969687075554907602964) (lf 16711885015) (lf 16711885015)) (lf 3260711)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711688377) (lf 8634058123372137234508) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 8560145018799807512602) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 10256777044239291965446) (lf 1117015860944044072) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412634141899923931268) (lf 131956025983066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 7969849215037097885734) (lf 1925227) (lf 1925227)) (lf 864785695783780396)) (node (node (lf 14966595743) (lf 7896107283534492270646) (lf 14966595743) (lf 14966595743)) (node (lf 14966972615) (lf 7453250292487068925960) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 127557845188696) (lf 16712130775) (lf 16712130775)) (lf 1053958870366240852))) (node (node (node (lf 1597587) (lf 7822284264148849655836) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 7822338331533634011208) (lf 12819226795) (lf 12819226795)) (node (lf 12765561280206010400794) (lf 130851816718356) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3408193)) (node (node (lf 1695883) (lf 1008906378532012072) (lf 1695883) (lf 1695883)) (node (lf 4228309023) (lf 8412679184486756958292) (lf 4228309023) (lf 4228309023)) (node (lf 61029942616103) (lf 104464342564896) (lf 61029942616103) (lf 61029942616103)) (lf 3539325)) (node (node (lf 14564139157) (lf 7527091331768779194412) (lf 14564139157) (lf 14564139157)) (node (lf 127008023044291) (lf 9150621013826612281444) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992568731861164) (lf 999900283755282474) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 1008906381418037302)) (node (node (lf 12953329821) (lf 116560447045686) (lf 12953329821) (lf 12953329821)) (node (lf 51133264076869) (lf 8560181037701221892104) (lf 51133264076869) (lf 51133264076869)) (lf 136904768684216) (lf 1008926172627337306))) (node (node (node (lf 73735) (lf 8412634117704157593628) (lf 73735) (lf 73735)) (node (lf 8855301943827497320592) (lf 9150548940839411433544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6241820701) (lf 96767089967126) (lf 6241820701) (lf 6241820701)) (lf 3391829)) (node (node (lf 11879456909) (lf 1026930672914726952) (lf 11879456909) (lf 11879456909)) (node (lf 106115624272048) (lf 125358553464916) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755045) (lf 972870983906312228) (lf 66527500755045) (lf 66527500755045)) (lf 1053928084040663068)) (node (node (lf 981871590588432522) (lf 9150449846254446313516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12101532535098123534404) (lf 765696606900404250) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 202317723713640) (lf 122057602613296) (lf 202317723713640) (lf 202317723713640)) (lf 954868683447631936)) (node (node (lf 10773348921001831055364) (lf 125356540198966) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 52232641372183) (lf 7010456379322219577356) (lf 52232641372183) (lf 52232641372183)) (lf 3178761) (lf 1080989264223535204))) (node (node (node (lf 221195) (lf 8634040082585348653084) (lf 221195) (lf 221195)) (node (lf 11437512784544503578662) (lf 9150639012831959007304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018337) (lf 972862187813240858) (lf 53332690018337) (lf 53332690018337)) (lf 3424613)) (node (node (lf 10182981046450943836164) (lf 1053958868151468072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 46734412161093) (lf 8634103164865969160278) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 7010528451209908797478) (lf 66528037642281) (lf 66528037642281)) (lf 119856096297000)) (node (node (lf 720662262378037388) (lf 8634058105779951190060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478226456714) (lf 6493974564656153624584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023603) (lf 15973417070) (lf 2023603) (lf 2023603)) (lf 1080973871060746312)) (node (node (lf 57727649128487) (lf 7896125303430559924288) (lf 57727649128487) (lf 57727649128487)) (node (lf 66526426882133) (lf 7969759128750899150860) (lf 66526426882133) (lf 66526426882133)) (lf 3227927) (lf 16644137080)))) (node (node (node (node (lf 1138821) (lf 9150359765465805717532) (lf 1138821) (lf 1138821)) (node (lf 11068316684945203691532) (lf 8634058116775067467840) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 136903762026697) (lf 9932406804) (lf 136903762026697) (lf 136903762026697)) (lf 3522861)) (node (node (lf 7527046286980976582794) (lf 136349911810076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1414163271698956314) (lf 8486511192379956658252) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 15504007363) (lf 792721498568949792) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 10805764245) (lf 1080989262411497512) (lf 10805764245) (lf 10805764245)) (node (lf 1630279) (lf 9150612004428334268512) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 8560172046994641551398) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1080958477629521964)) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (node (lf 5839167571) (lf 96766150443016) (lf 5839167571) (lf 5839167571)) (lf 16577650871) (lf 1117009265149542484))) (node (node (node (lf 1409359877) (lf 8412580074508629049372) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 9150503904843137646664) (lf 1450033) (lf 1450033)) (node (lf 122060489244826) (lf 828750302432985110) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 1433759) (lf 1080963973643681832) (lf 1433759) (lf 1433759)) (node (lf 105565935485086) (lf 8265123246295321624660) (lf 105565935485086) (lf 105565935485086)) (node (lf 108203214782563847118798886) (lf 118757993938976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 117656804573195)) (node (node (lf 972865490509791368) (lf 8855256905078282829868) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8486466157489704943750) (lf 128658162139236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929839) (lf 127554758180906) (lf 62129856929839) (lf 62129856929839)) (lf 1080963975456096310)) (node (node (lf 15100813457) (lf 8486466144289054965814) (lf 15100813457) (lf 15100813457)) (node (lf 102762974726248130400518164) (lf 122054918258696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3187075) (lf 1117012563684425818))) (node (node (node (lf 1122439) (lf 112160655638556) (lf 1122439) (lf 1122439)) (node (lf 450611) (lf 8412724213885960978504) (lf 450611) (lf 450611)) (node (lf 53332690001999) (lf 12349259798) (lf 53332690001999) (lf 53332690001999)) (lf 3408215)) (node (node (lf 1543675923) (lf 13422362664) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 8855491114249139077204) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 1044931877552914468) (lf 62129454243913) (lf 62129454243913)) (lf 10470088732)) (node (node (lf 33537319477275) (lf 109962706092076) (lf 33537319477275) (lf 33537319477275)) (node (lf 128107668906181) (lf 76974940848136) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194289) (lf 972881985465417790) (lf 16175194289) (lf 16175194289)) (lf 1053947875249963072)) (node (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (node (lf 122610110881991) (lf 87970325725196) (lf 122610110881991) (lf 122610110881991)) (lf 3293449) (lf 1080990363735162982))) (node (node (node (lf 1269899) (lf 8634058096983858167836) (lf 1269899) (lf 1269899)) (node (lf 105015642841239) (lf 136352864600136) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457315872) (lf 91269800181786) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359079)) (node (node (lf 1286293) (lf 1008923970718318632) (lf 1286293) (lf 1286293)) (node (lf 117111478853827) (lf 8855491115348650704982) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608659657) (lf 96768163708966) (lf 128108608659657) (lf 128108608659657)) (lf 126452897726504)) (node (node (lf 87971467526284) (lf 8855446056262632734764) (lf 87971467526284) (lf 87971467526284)) (node (lf 12249052438445024641036) (lf 747672307484622856) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 135255098540210) (lf 8560172060188781084734) (lf 135255098540210) (lf 135255098540210)) (lf 1008918476045942860)) (node (node (lf 57727112224777) (lf 8855355995265201438784) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287332425) (lf 882806691430170636) (lf 53332287332425) (lf 53332287332425)) (lf 3195163) (lf 954848888546983964)))) (node (node (node (node (lf 1138823) (lf 7527091322972686172188) (lf 1138823) (lf 1138823)) (node (lf 96768634470540) (lf 9150593972437638709312) (lf 96768634470540) (lf 96768634470540)) (node (lf 15101272265) (lf 7305766418486741418004) (lf 15101272265) (lf 15101272265)) (lf 3522871)) (node (node (lf 81605370723245044590002182) (lf 963864884028997672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362575917) (lf 8855464088253328293964) (lf 4362575917) (lf 4362575917)) (node (lf 13134604255219359170596) (lf 7305658338692754096160) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3187075)) (node (node (lf 14563942551) (lf 1117019159478976552) (lf 14563942551) (lf 14563942551)) (node (lf 56630151028807) (lf 126458870415456) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925325) (lf 122056931524646) (lf 1925325) (lf 1925325)) (lf 864791193341919286)) (node (node (lf 35736342732817) (lf 8265060179407863906358) (lf 35736342732817) (lf 35736342732817)) (node (lf 14698586323) (lf 1044936277747367944) (lf 14698586323) (lf 14698586323)) (lf 1693419988264583256) (lf 1008923973335646294))) (node (node (node (lf 9463472261) (lf 7527172387765978988572) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446953) (lf 8265096218100487585864) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321755) (lf 10066624534) (lf 6510321755) (lf 6510321755)) (lf 3342663)) (node (node (lf 1187857) (lf 954868679756480552) (lf 1187857) (lf 1187857)) (node (lf 35738356162593) (lf 8486511196778003169364) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 101166210138148) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 864776899690758172)) (node (node (lf 972878685320413320) (lf 7527136367765052981292) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 40136939708425) (lf 9150666050922397696102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317913796814) (lf 1044936280431722544) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 12214951990)) (node (node (lf 2886000675) (lf 8265123229802647207990) (lf 2886000675) (lf 2886000675)) (node (lf 972894631594852500) (lf 7010429357724455305228) (lf 972894631594852500) (lf 972894631594852500)) (lf 3252619) (lf 1035951068926492768))) (node (node (node (lf 1122313) (lf 8412670146501176623132) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 8486529204579442917448) (lf 12282388643) (lf 12282388643)) (node (lf 123710025162911) (lf 107762206408726) (lf 123710025162911) (lf 123710025162911)) (lf 3490139)) (node (node (lf 10403094675) (lf 1026932871938015272) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 131955623329876) (lf 13624713411) (lf 13624713411)) (node (lf 57731273269289) (lf 882809985133166628) (lf 57731273269289) (lf 57731273269289)) (lf 100064886702120)) (node (node (lf 33537051025421) (lf 7896161321232462676012) (lf 33537051025421) (lf 33537051025421)) (node (lf 8560262138234951729288) (lf 82472499068936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 974965) (lf 13289062470) (lf 974965) (lf 974965)) (lf 12886007872)) (node (node (lf 1035923583015338118) (lf 7822320312737077985344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8191327264458147414166) (lf 6494001588452941152268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162383) (lf 15436177510))) (node (node (node (lf 24740957921293) (lf 8634085118581622439964) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953526455) (lf 8486457149184428113996) (lf 12953526455) (lf 12953526455)) (node (lf 123709958062240) (lf 7969759136447480545306) (lf 123709958062240) (lf 123709958062240)) (lf 3285391)) (node (node (lf 1745045) (lf 1117010363385823272) (lf 1745045) (lf 1745045)) (node (lf 125908377215173) (lf 131955757547606) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 909828290939273254) (lf 136905372803301) (lf 136905372803301)) (lf 131950724382760)) (node (node (lf 2080595991) (lf 8855473077860397006892) (lf 2080595991) (lf 2080595991)) (node (lf 112713499443340) (lf 1044909887320260616) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023543) (lf 127556100358206) (lf 2023543) (lf 2023543)) (lf 1080976070084001868)) (node (node (lf 7181000739) (lf 8265096213702441074752) (lf 7181000739) (lf 7181000739)) (node (lf 123709622509781) (lf 107761535320076) (lf 123709622509781) (lf 123709622509781)) (lf 3178785) (lf 1080949679992406044))))))
set_option maxRecDepth 524288 in
private def p20121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x452355c03502aa068a353cdf301dd1a966f881a48d430e3c198469f8a96142234bc66b0d451a3e018830e8d1b082404a468985ba0c42171c5b30c6a0b0a170c2e305c215da33fc209012116de11a82b884fb1aa4333847084f309e42b7827c8307060c2db45e380da178a2f8c17b0be1179e1c18dee81b303642f34465899636ea06ac0d508c919f60bd8df8800b05ec00241bf844606fa030c04f00c10196027806480c7013c03144a18af612820ecc05303b102260368088829301bc0a4408580da0212191c05506450c9602a832483b7014c0ed410d80a20432087c051021d042e028810a86d301cc1b4408780da021a1dbc57d076d0ed62be83b4876715f41d9459d8af216722d0c5790b410ec62be83b0894715ec251449d8af6127224fc57b093d19be34b866e8cd31a9c35246478d4e191a009c68f0025191634f868c8b6b1a7c2da46378d3e191231ac6370c6918a631b86288c2f18dc30b45fd8c6e17f2333c6690ccd197e334865e8cab19a432a464b8cd2192a2fdc6690bf519ee344867c8cf31a2433c46498d121922321c6890c8519c634486708ad31ac42b446778d6219ea330c6b10ced181e33086068c0719fc30145b98d4216e2302c6a10c0916ce35785b28d531ab42d946a58d4a16ca351c6a30b651a2e35585b28b7b1aa42d945698d1615a2009c5bd002516e62dc80128b6b16d400941a3818a013c0d14e0f80b6383a101c0790405026603a8098812b01d404a41dd80b607721b6c07b06d9079602d81e483c3016c0f041df80b6077a0f1c05b03c5081e03c8206840b01e4102433380ba0cca08ac0590229024e03a8092812301d4048409780ea025a034c05700d1052e03b814a866b017419a433180ba0cc26d8c2e51b61068e0d180608c17031c076860a9c43031c305433780ba0cda70fc18f08d537fe233846918ab0e9421d463b99fe09b462a45e5883e121a2f1cdff0111177e31c85ce86df01ec1b7409f813e17940864007813e177c2f1869f0d1e173c31d8063000e0c8a001c26d000538760548250911f14cc4474df9809e04326fbc23b047a231a346c5df013d184608283c08be71a9c3468568801f013c0f4803900c1001606281ed0442000e02780030cc218440ec800f000a37da001c04f0bae17cc001463f8026027c6fc85b88c5718ac31f4dff9bfe027a2f0c5e1013d179e01b804f018a054c03180ed8bce03b270dce110589068e6f881a29c33174c2ee4e17887e0e6c22a842c9c2b0a7c11c82c48c471a9c3114601809e03140bd81a3021617bc3004e138372121a708c6950c61383e11481dc9c1b1674705c5b30d261a9c35245c98b9219526dfcdbf08e5382614482628cb71a9c32d462d847e0b02310c6210d6218b234ac6970d29381e07582648c9f1a9c3274e0581ee09922e6c2c10b9a1882701c193057537d62678da49bdb0b540668dec8bcf179c35085d08c1b1a3c3064df18c02174e34785d28c17014c0f6860a8cd71ac4310461381720aea305c03700c1176e35085da8403127c2b48df10cd506fe0388053037e37d4100860b0d42184a700c0531be937fe2ef869f0bb137f62f1809e9beb06fc0ed4def85b60f3c192400380c2000c08546198bca027a2e0c5c1013d17be34785ee8bcb17bc34785e28b8317042f245c38b8618626f6c07502da37b22f5c69f0bd516de02885b68be3014401c80c500c2027c6f785ce8b8317042f8810a8c1337d43044dfb8d3e182231cc69f0c7137e635085e08bff03242fbc1a3013e37bc2ff414d80ee05322dfc2bb04560b522ddc0a5049116de06d809f0bbe17842f185b70b7616fc2ff85f70bde06940a484550219183e2f8867f0c1d37de08580610bd637d634f85ce9be71a842f34df18d621a2a0a7c07701c2053a6f7c69f0bbd37b602280909bd70a0c2d446878aa2171e2e386869bd301dc0a742b5871e11aa159c2b5016e0aca6e1c3fd09da370a30fc2fd0775172e2e5861e838707040e185769bcf13f42d345c98b921a6a316c62d058537960a381649b8f371c31043d38b0e0c841e94de384b209926f0c2830b55377e2d882c28b9b17343164ddd88e615f41cb86650ca20eca6edc39d1b99376616182710c5a186e358861a9baf0a341324dd583a634726e9c1ad1ba303e40b84dcf873a100c6e6c0f90779167e2bc859e9b97163c2078dc9851616aa328c6970ca1189e32f86690c4d196635886589b8f1ac4348461d8a0a169a2e2c5c50c3a09c26e2c247048602f2101c22f0405370e2cd8dc188e236fe34a86970cc936f62be83ed072e0ec26ddcbb517720d045d54db98cfe17c26dbc0af016a00ca6dac57b094636ce2d9866f0d2e1aa26d8c05d07160cc26d7c56b0ae20f826d6c58d0b5936ae05180b10375119612880b703750f9606a82cb04a108b6116854687bf0f942b683de88c3119405c84609b5315d41314da78b660b0435286a70c5d145e1b385169b4b15e42ce849f1b471a4c336c6a70cd918562d986150d121aaa217c44306ce10ba6d0c43f0859367e1438ae9884216aa559cab315860fbc5744ab387e60fe45594d9d8af216142cf4d9b940a0a7c4b24d9987420e8c0194d97847a15526cac257054e0a64149442b887e11541cd842a9327264c1f983f513c5264e4f083fd1415263e4c9898f07fa26ca4c9c3f307ea264a2cdc5790b35) (ReplayFast.packedGroup 6 0x121a364c1b905a9146638e807f051204e436c85190f3607ec12b829b00ea01e422786970f922fa40aa81b91945146638e807f051204e436c86c90f82146428f87768a331e2c3e0851d0f7a01d4015801706e2020c28c46c9851202b405582bb0d7b06e4168461f8ace09a407583b48a330c4c17a8bf688eb19541d842af889a31aa03fc07f055d10ae1b3842a855f04e436c41698f1e14743c6413980ea01dc73e407f8e3a0a6c2bc82890212112c6ab807f0e4e16cc35181230bfa196439681471c2e1cac1ce813900ea01e403b840317a231fc1078c6e8273112c1f483fd0e42187c391808302d2059c075819b027101fe6ab879b0246303c09187bb02120a2438e8d5700fe112c14d85790d46196470b87ad024611b408480af015a02ac03d8079073a119c20183e11b5e164c156c5190a36151a03fc57908960a6c03f86a30cb216cc31482570b0a054423682ad02460abc3d986c91c2e0a543d284030d7a0ff43b642af8536095c0fd8c0f0d2d0ab614d86a300f601dc3c781fb09161a5c2b48147072a10ec3c3407f8b0a112c236829b0af201ec03a806b00f201dc35486690cce1a4c2cf83e907fa0fcc03f876d0a3a1e343b487a102460e743d8861f028e1de40418bcc80ff095c22581fb0e5e31f46248be91a560abc156807f02aa39b41c184748edb0fa40a8807500ee3a0c3d2876d02460e74364861f0ef62f326abc71d07f2112c39f829b182315e47058d9c977b30446058155177934b67178472990f01d403b810502e905ce03a807702e52f3e1ff8e348ef7020c3bd4bc397862f241368bce98d737f42de4c55815e02ac03d807718aa11a421c4bd58af22f52634c48b093d2f5670586cf89de1672364c6c90d9d05ce0d98172969f0e641d9412380f601dc091416f835e05ba091c39f087504265a78bd5021239fc01380ab022a02b41588c6902460a3436a4c699cea1fba609c6d9181f051c3dd4123823a04640914bd597aa2d3e0848027015604545a7840f0fdd2d3e0558027022a0424607469780f201dc14b8b4f0d2d1a1e343868a981f37243f74c0d8d1619c424e4bd5981a1cfa5dfc2a70e4514560fd8e2d0a291cbe14d81c68d93051c3d946258ae6099a2e2c4e909c21bfa091c07500ee047e2e2872e821339fc36c81090236048c364811f0c49042608486c98156009c08a8c550f7517165df8c1302b62f52084c0ab004e04543648e351cfe02b42e282b10e7e0424606c2a70ec104260848c0f028e01d403b8c0d179e05846ab8760981f161412b85791d09171670985c48e5f39cc63445c58d92171408e82688d7b0a9464345c58156009c08a86c91c6a39fc2e286bd1a5a051c39745c58156009c08a8e3502120a242e2472f80ea01dc3978c0e8b8b392c2e24625828e01d403b8c67179a058460545c58b0a095c31285c50d95189612b86250b0a1b141fc82710b3e2fd62e5869c8c4b161412b85c5853a051c14a85c50c491cbe635816117a11b2605580ad05761b2238fc6550d363672364c11702320b4407f80ab004e045462a86c9022e046407585791cfe2fd435e87270e3e0a74222814707321aa42fd865f02ca10b40d0845309021cba5fac5790212095c2c28bf51d0b1b1435f844105320a9c2e285bc97eb2fd43b046c9822e046473f872d0d922fd43a94c5580f601dc62a4e7d835e39f2741c78f07f21f02740c1af05a1355e14c8e809a5b1c9c1fc872e990f01e403b8c871a5a0a446ab4e818b0a095c1538dd89cff01d403b8e7f022e05d273fc07500ee39f607b816e9cf717241d94e798b1e16aa718ce310b7939de72283b09ceb163c20785aa9ce730340b08bce977f054c0aa8bbe97eb01d473982a717ea05546534e7380ee0a9c6414e71808e0252737c8eb11b20bc446541c783f61a8c3358292838b07140e385768b6b014c0de85b49cdb036c04f4e6b88de2eda0e5c1e9037a072a0c6c18d01790e461c883349cd3368c2ce4e67853e0b0a730c0591cc139962c2859a9cc70a7c11e8da68647171c34c406380c60c8a730c05d07bd397e33386a89cbb08c40ee40e781ce37a272dc5b90ba1027e028809e9cb302a405385449caf14a429580988ccb02ec05481df003601a2070c19101c2045218ac38b062918660bd8619021d094e22384710cc619943278695076e0ecc19e85630b35092e12980a70495395604781769ca708ac15d422d872608b26eec5b107d63772728c489093d393e1cb83eb0765080624482009c9b0e9421b40df81be052a725c2a505a10c56172833286170c2c00e83149c931a2c2e385549c8f011c1bd82df0619391632a86a89b93163c6e44e43873e0ef2720c64f0cda12742b383b09c7f0e7c1e04e3d851209a271dc2ff1c730e741df4e3785fe0f0a71ac39d077938ce32a869b0b3d38c632883b29c5f198c332864f0d2a0ecc2b1859e8207040c1e04e2d8cee1a8a708ce11058538ae08282669c5304bc0b84e039c16166a6fec6950b3d177e1178e02801737f400581da86a70b741a9833080c7177c0314e27832203840a54e25883e1212711c22b0a4a09326fcc0e7029506160c2826d0215354e0cc84688c1301d40ba42e985d20b9c2bb4065868a12c4032860903b518ee31d8d5283b306f4007860903b137c612c82629bdf01640cb80bc8d63149c12846af88020e7430f46ad81ba)) (q (ReplayFast.packedGroup 6 0x1b4c0d0875a873b1e2c05980b100b6016402b8b8b16be16dc5da83fd07ee0fc43ca87a9073a165c3b487388b6f015c263c12f1735089e05980a30ab61434295824c844b1f5c113812f098e132c2db834317a2068e2d0869b0d3a199c31a800388ee11c42d8844b00b62e64001400589121272001c0c500b601646318d1d19d205ec01c81bd00c2068c2e782bd1bf6001416082250005001602d8d1d00b2318c11080050f43076c13587a097a316dc1a1878b00b61c045cccce903d234722dbc2270f162ba41fe83f701fe1e52263c2270fae131c2db812f069a2ba602e8d868b6f01746c444c786861f5c113812f09870d146c74227844e12cc1a28c2c896701746134253898e15ac261422780ba309c3eb8339067e0d0c612825315d2305c02d8c1900b23024265878b03d212cc60d86b30e0214342d085590d3630bc3338387044e17c423b44b380b630640f4803918520164604878b09660af438085a10d36199c23b847102f6112c0d144b380b6306411080c7037a07a402c8c09016204cc60a817b000a003c001826b0b9e30846fd85b703b612cc6174ae980b63064265878b060a305c0f487010dce16842248dc084a70d0c02d8c190f16305c0f482528faf30743eb81291ad201741a18d5e8faf016402b813d0fae0ce43c5842507721fae02e87dd9abe0cfc6ad47d78672016c012801508061f5419f8d011956356c0628311093633643e4c0390f91094e38082530dd51f5602e8d5e8f9306f40f4800f0ba218140e7461984da089430c47c1878a11a23dfc025002a1494291830e8f7b066c09a47bb848a0b523d3c0b5016211a23cdc7a709f21e6a0ebc00f0b9e075c32247af872e0ec23d6c591050609ea3d2c751047e1e9a3d1c05b00ae2e2c66281f319ed1e86058805d00b2318c6c3826d096635ec2db8d90873b017402c839d07c51e3e25981e70ded1e2e146878b0f1e35aa3cdc7a30e52074c376478f816a02c402e805908d2119c2c783a507c51e3602b8b9a8f171e2c2d280b50162103c2348d6a8f170a3434b80b1016a103c23484230f161dcc3ee83210f551e2e02e8d608f0f079c5cc477b80b6015c3bd8787198a07c45be478780b6015c0f581f717151dee02d8057177234840f48cea8ef307b40f48cd084f7016c02c825904f51dde24784c4830305fc0c08dd88edf21b41f9887c8edb36dc1994431886237a23b5c1c303b905362138151028e05345b3476984d609b415d8ba28cf7032c034465d8cf619723b3c05900ae06e409b47658d2619b424e473587420c3a399c2f30e57122c24e47278502378a391c2f109ce1272390c44707ee138c37cc2f31c8103d612e80f504cd150e20a8e428a0f011c04c44178e0e0a2403f86ab0a0e150c39987130e621be4244849d0a5a098c391856f05e20bd42d58721082e1c9a37cc07f0d561be42a187330e5619b43418289015a02ac15d82cf046e1542389c52b00fd150e3ef807f0a56074c144807f0a0e1484389807f0a4e02bc056854305121aac28386f90052077408480ab005601e42c7833705761cd42d187670fca1d942998cf28ecf310c6898d0b1a1e14cc1e587a48ecb01dc1488d030f5a30c41e58c748e6b01e403b8cf118f20a4468847138a4e16a42d584230a111be629387ea8a0f01fc29386f90a56141a37cc6ab015a00a40ee807f0a4e0a2437c87370dfe1c4c3eb46f98d5601fc29382890e6a148437c80af015a1bec2a185331ae91cd6355807f0a4e0a2405780ad00f601e439a8d311ace14842a187d50a2235d239ac6ab015a01fc2938289015e1cd429085428e6b02b401481dd0e261cac6ba46858cde1a12395c5330a421cd2389c1d31a0d1aae35584cb00fe149c14487130dfe1f5c26e84df0fce1c443b747138d561c4c27784d50df11c4e355870709960a2427884d90fb61dac388c4230b5d1aae03f85270d5616343f587ef09de1c1a355c4cb00fe149c14485a90d561f9c37f84e90a561f3a355c07f0d561384277852b0de91aae14484cb0b5201fc38184e50a561f4234bc58d0b5105ce17683be82df01d403b816e82d3312c67a826d1a7101fe0b4807f0e3a05cc36c82890d2e051c21085ab055a1aac365c1fb0fc91aae03c807718f91a5e1448696855b02bc056807b00f215ac2c682ac8d2f1eec03d8077087615b4574416982d201fe03f87ee8caf08445f443578392128a0b4c169051239d43d6416986ae05a221cc1790d550d5e14480ad01560aec7404169878a0a2405780ab00ee05a42318357182632221e9c2db0c7d0d5e3e484550f7509f601481dc82d30f1439f828900f601dc091872b0b560fa421c843b08a60e542ba81690e261ae43888447053a15f413e41698b5216ac1ab80750056005c03c8769061a0f4c36287750eca020c5f68bff03f60bc40b443d385360f4c223869686af01ec03a865706ae0dfa32bc07b00ea00ac00b85290eed0f4e2be83e90b16095c36584230ece1db43bc87bf07a6195c2f98489091a1ef428e87c08ef301ec03a802b002e13d43bbc31106fd1db63b3844f0afa0a6c3bb82ef1ced1da621185aa8d2f15f472286968e5702bc055807b00ee15b4234843c8d2f381c72745199cbe11ca09cc4071cf101fe39f871d051204e436c8257053601d403b807f088a051c34b8bcd041e31b203fc07f0a32048c3d781b9082a) (q (ReplayFast.packedGroup 6 0x42c0dd8151044e182c6a6410b80b634741658d4d03da1c02001c03b00460d141a1805d00b2000c1ef84530346016c3ad8d1c8007008c01d834300b634741a2810b079e0f442cd869b0d3a199c31a8ce903d2000c378410b801200ec0118345006e0d0c06b80eb00b2015c3cf85a1026e1a6c0cd866708ee11e40c2844708961a9c2f6403b8046002407586b70796042c01d879f07fa021c010410b80461adc19d8057174e016c5c5846500120f2c01080eb067202cc085814d090e07543b382870ea21e6c376854b047e0f945cb41d580b6015c5c580b50166009400a8bcf06222df427f84f507ca151c5cb878f1775053607587a9179e1f72085c0230d6e00241e580eb07f612cc0858bcf0f31042e07580b100b2015c3ce8137036205343634087851a1ea201dc05d00b20f7c71a84530f1611fc1fb83fb0f850086010878c802700ec03680d702f6130c06185dd0bb217bc009864503aa042a010c023068a35b401080c71a76156c01080c1010e2fe20e7c0a3004a005418780950112126c10485e90c0e0732043c0b301460874126402180b60084680800f19b100862e887eb039e002402c8c5701ae0ce46f985db006e02c40128021002a021c186808907562fe407783c902a2080a043c0b100420dc41bd8bf9010e05440ad8203829632120e7c0090046016462b80d700b634042e780371ac601cc16d85b519b106966b98d650a2234ba0c3c059027506160c383cf0219008e02e8d5f034a2ba402e86011a961a9419c83c700122ba401b805d004a005406386b301ae008c2f8878703da088471085cf0ba2175c6fd8df30c0a170c67381bd03b612ac0c283110936073a0c2c089014600541d5830501de054404882090d3e0902044c0a3004a0054049830d02a2180a011c0c7006e0ce402e878703da38842e785d10bd6176c3028ce7180606f40128015004608441b881cd09360c3a011c05d004602241128209041a06141018ccc8d67017402c8c608d4b04cc0d24085842202120c2c05d00b230f467080d703090f1e0d28ae900ba04cc1e3460185960ce4059805d03ae180431ccd8106963622300c0b30146009400a87bf049e14b4295830e8be301743b443c79b0e0d246c041a5834a017465a41a580ba01642f88601034a05ec63041a595d2002406280370672017402d80591a3231846a580d71c4207b411085cf021e17ac236867d078e361c35981a48c070eac07746018be22ba4004805d00b601646af8d1918c2035c30182bd058e1f2430046038166028c35882488bab169411341a582f6035c0628037009a173c2e885d50bd619146f986030cfa03bc0d283c5075611b422b878b084917c600480b100ba00840a881530296324a111c2230be1186670c8e208987058426144c78076130e061808689670fa402e80591c861e141ef845308b61e2c23fc78907fa1e521e4c03b02b603ba1e3c3c907e20fd43c587c28773015c5ba439d80ba015c5d5833d1771075e2ad83e48013002402b81d717350d0602e805b0b26131218fc05900ae2d7a0ebc009068204bc1ce410f8d4a0182004c1d70012043c259422584220222004c0090fd5075e19f8009068201743eb8c2480130d0419c8025002a002418683b903ae089402b840316b2016c02c8c091832305c1e783c6801300241a0812f044a075c004834100b20e741a28c2d1812061c18f837d17810c7e19c85a506e20c7c1138c1a863f030401a805b183201340f6831f182d075e02e8c270012043e0978340802307ec6ca400980ae0d04112805b00b201343ea8385183a2e6c62b8d01030e0f3c0948cd9195600e40f480c500c2173c31c85eb021e19f4004801103ae0c9223dc5830b3d0f1e0f486ec8683089402b834108f6131c30c8bb515d2114c7308057078e11fc3cf812709852ba602e8057175518662298e6100ba01645b9878715d231846a583c90c3111fe093847e96e7114c730805b00b20d0c68e8c631a9a1e961e7861983da1bb22f1c7a50dd90d061a084c780ba0e7461383431851130e2378b7486830d0423dc05d0f1a357c1a18d6886830d04112446580ba015c2618dba8683114c19c805d024e12041a08b8d0f7e156c232876908f5119623284c38686130a232c05d00ae11942f186b686830ce402b82c7098e186435b828f044e0d0235bc057176918661c284531cc2016c02c804d068632dc68e8c631af603141e786b70c31131e19c805d08f61da4147822688f7114c730805d00b2015c5b98bad1cd62d741e4879e86830d041a18bb8844b2ebc5f6847b044a131c1a18b991ad12fb623d8225098e01745cc8d5e97a3088c70046e18dfa08f43704baf898e089423d878d1733049c24345e380ba015c5d7833b17510c7e11081bd0422178c044831f0bba18340ed4b8d8166028c12844c7971a015c263847a969f11045a74b8d88f62e34176805d0fad2e36112847b067204bc20a8d5b0fbb009400a83110a520c323ebc12f0fb9089611287c68eb71d6c67447c984da35e23c3c05d00b634623b4cd87069a362223dc4b3073a089423d8c1700b630643adc1e90de111ee19c839d067e0d0c02d8025002a30ac60c8c25185211ec60a80c5082a0c4460b849b0f910e7602b8b58844b015c236822516b211b41ce433d867a2e9a1cec225073915ae2b8856b07c51ce63c38b8c8b6f) (ReplayFast.packedGroup 6 0x131e6d1859a898710641de449989321124225884e896b12d44f88451106912d6224844b105912ce22887f889332a54228887c88ff11fc54e8451110511fe224844b10ad11de11c8da688eb2aec2218a8688cb119421f844510b9119655b844b10b5118e734872a88630bcc1f2c72b07b711d43394053889e0f6a009c05300250f6e220844710e50f5e220844d15250f4617a8e40879707246d243c9891216046fa43c78afa39da1e2c59702260f821dcc59306560f721dbc4e70e650e762c4857b099e383218fc581063d0e2e0dc848086f70fbc1fc8ae4842f185410b436981061aa4325837686870d0c1b48849089221721b4c44b08a229ea1a1c44d088e113c426433d90ca1144542433b93da1144417432583420b8a18fc4cf0b390c7658b83eb15e50c6e2c984be85cb0b941c5836c86330fbc435430d9b66127a170c4f309b6244a16cc14710890b4e27084e314dd040e183810285970a9c0e642b580061dca0bdc58302f50a16278854e8483386c2cf42278b0a167210ec48d0b0217cc10e42258caa19ca111c3ef18d508863338478843b1a4c2ce421b8cd21a4c2d0420387e60ff451d41e39c821a4a0edce33076d07661fc83b6813f027c09e41d7864212d20eac2f31b79073e1fb83eb149907367088d9c83971a4c2cd41a387e22ac20c2c3f707f20fac527417b87e631aa032c1f100c90086267802080c30a74030414d868a0cf2087c0390395042e02a85e681df111c727406d832a01b2076c0f70e4d03a601f867a81af0e3c1eb8352818f104423e4063881a0f7a006c4d303923942003c22903c500060038001001a018a061c573098902d62aa83230b41027e356813e813b0a6414e882e81370a6414e883081130a74438408589c60212043c08514ca13bc467408589e213b448c407385ea0bcc464407187b60ad2036c0e9086101862228de4809b15dc170803d893200ca01dc28d0b5100de29f80bb0a81008e03780db02fe18fa010c58109121d942ce400980121e241f9878480130fe41f7879e80070164011800300120c7c1a18c628013000c010800900b204cc61c400980b2000c010802300120ce402d804d006e0d1401e8371007631146328bc70b4a089c2618619189d00ee01e837d007500f619c80c5068a00dc02c80a300b6009400a803b188a319418785a50936089c61f8c4f03d206f400785d10bb6181401e81cd0d1a2f1a026c057000601645af403d82c2021201dc059063e0cfc62f400b88820e641d84003800600240108023001600ec02683390266035c02d805717662e2c5ba838105b605ec01e8b9700c204342fa862b064a12c42ea8bb880c3015c030403d8672015c5d9838100e6016c5c580d7044200f4030c3c5079e2edc3d384150fb901360268015067200ec012830f016a14741b6404d800600ec00580210266002406b802300b6015c026837106f601840368b8b16ea05ec0b080c3098e17742ed85ef010e043404e8319002501b6005805716ad018602b806d16ad00f60bd80c9013d00ee011800b0076015c0308b970442000c0108133077203240bd800901ae01345d382d9007a022403880870b7206f45be407180ae01c403786b517222d9c14285df05a5022605980b100ae0af415f82b71745021e2f685e1063a0432030c00b0006008419c85d5073900ee02d80571715002e0118345001200dc001802102660ce402d803b01360314043800b1a421694044810b00c1022619f805b1a2a00dc06b8339016a02c42e785d10bd618dc6f981850cfa022468f83c506320c741b8837b08c6346c21383688017031419c833f009a002c06385a501da03bc1138d4681db003c07640ef867200dc06b85d11be60df404440c7818a0d1419f803701ae0ce40268d850ef633ac03081bd0b9e17440e785eb06f619f46c5831900e616e2005c17b018a035c71081ed0442173c2e985eb1bf619f4190831d0015021e0628345006e035c02d804d01de031c690808719d503be06280b50162016c5f28bdb001e173c2f581850cfa1f0460240c78b4a031419c803701ae0584063810b00c2173c2e885eb1be619f407783c507561092085c2270f45031e2d280c5067200dc06b804d010e031c71080ed844e334a063c161006e035c076408780da021a04dc339067e00dc06b805b009a32c4650809b17ae01b40608c99010f06f4043800f0632396a04dcc9900b6328401b81e9037a0df40e74087837a07a403680c1001e173c2f58dfb0b6a043418d809b03b500ee210841508da0ce419f8345026600ec043810b018e3612085c339068a028c02d8015018e348465c810b02a205846038e470122362c10d877b19d601cc1c082231a6d042e0bd80c5006e1dec08740c78672089a043c0370146016c0128015194a351c67b80c502f60c4424d8cd303d2003c0de810f0ba205440b0860517e219fc0e6403b807608dc0f687a28077105409980c7006e01842e78dfb0bd6035c02d8087067e34546588ce3044200ea043c3390fb900ee33e81bd0642076a001c0090042008c075805b00b2015c01d83430006119468e81370ece021c6a680c71c4207b411085cf1bf633a40ec81bd0f41021e05981d68007008c01080030216114c1e78e61010d042e0118003067200ec1a18009006e035c01080eb0162028c02d805900ae1e2c09b84651a3a)))) (q (q (ReplayFast.packedGroup 6 0x1a3a13ac23104ea077204cc04501312dfe12d82628d0b1a14251426f83a609ba0ebc4d703ad1ce65eb873916fd2f5e5eb81ed03d2335a5ebccc703e633ea189c31308220c3a065c415078500fe01f80ca97a70edc1fd84c6979b16143674b3987262f02596cbcd165a2ce25e6c161167117366ca82a70b992cfe2be844f0cd12ce65e9815317992cb60ad8c66923b247459c8919124e133448f43238646155248ecb2d123a245c26a8912923b133c270891c965b137427484ef16592ce659f8b3909b22cba59fc4d309ca2cfa5e3c4eb167109f613e80bc978308d42a2410d81b604325dbc4e90ffd0a562cc850c81cb039408a401980322eda0cac2570529052e0ca814a9777149428f8e58976f00bc187447199fa09b46a8446f88de35ea1c4c38908e1044e089813c9767112c28c47698b1e1da25d7c261006603c413243bf81fe10641df43e18aea15bc1f04bad820a390a5cec0f7035909fe13f8de297330a743344b9784fe37c2313c62708590e0e1c183891b192e560e181e08c83193c320463d8c7a36e40864b8b889219a22cbc5970f552df6224847096eb051c70b44c381f2130a5b9c4191c8509be12b826e867f0cfc6c24511888e0fe42884323864616725acc44f0a7d170612a856888cb113c203c3971cf6166a103c257054e09ba0e2c1c5040d060e2c7840680a7014c23241818b22367a028c0510b8105e60bc818080df01bc0c14b578af619a2599c32b081a0d8258bc1411ba1169e22185bc880f101c2d34af3847e369a324c44d0c912bae07f8ae884bb045412e826495d310541de4ac59c22167255bc4d50a7d2ad60d0844b08e52abe15382c08197032c04a4aad889205ea54dc39f074637a20c4c1891bd128ee51d8a2c950b27bc17789e0842b07ec10a484990920fbc1fd89e094df116c7264a6d80d204da530c0f90a85281e1908b008417082c160495f8612281a32bc2fb07420f0216fcd230cae332a108c95f158e113454e420f80f60b7a106c20d1a522fcc1078cd4841b0834105821117dd08365ee820d199d296e2238478949f028405682488b7702dc2dd421b8af20a6410d42df85be00ca524c289119117c614f85f0947f2e7469e81ed1a0524f649e898294770a9c4ed45958af2086a12fc59504be15da51bc2dd04c11de645d82a7118d015602a8b7b0ef232fa49ec1fb1691098612d825d0065097e12f8260843b15e410e4055927a0152130c2610065287e2248478940f0bec07c80f581ea099c12d803292bf111c2248a86927b07cc0f38b8490d70a9c14c81cc90cb041413445f5973e34fc0f68d06834f05dc0ba81a71bd10f1643588650be90e9e08983c507be0e9c19948c981ee09a2101c20313d2281c1fb8a1e8407080c1fd83f913c521ae53b8ae107ee2caa432c3fb07f2297202accf50ef22e52000c055000111d623a8cf503e22e5223ac1ef03f22e12157c57907de0aba012c3d708e9005600a802500ae0174189835a86bf0054012805700ba0c4c1af485b83623892424c9df07ea27f2419c2f30ecd1a961cc84410d4920c607081368ff3122c39147eb8b0a27623eec4e709d2138446947d7836212123e1c2f50f85075e29981d68fab06c424347c9839224aa352c6a50d451d963b28218883b163420e43e585e6138c1f2441d883a379a3e1c2f3146d1f0617884eb06ad197632e842e8f7f0bb41af47a794460a7c4be47a387e62aba0bdc57902f51e8603e8176892f110c54c403d892e00f21e5c58507951e7e27489108f3b0be41e043cb89160f2a3cdc3f307f2257a3c7c2ed07851e362008e34879713a41e5478b89d222a21acc32b06b11e2632c86048ef707243bd85a08f0f166c3bdcda318d11dce17a82f3146919ee33d8b288c3b0bcc543440b8b1e102c30e4769881616b23b3cdb30e551d9630b86748c6708f46cb863305811a163428554896f12342c4853303a612da08cc119023a05c23adc2fd0bb51d46082817688630fdc218473384661daa234c0a908d118ce2e38632816b13bc11f80b48de308f411d88be8d6f08fc49e46b581ee099a1c6c2891c090dbe1c6836e8d67193c1d986a781d6099a343c23d0d0d1a9632c842c8d3f27ac14f8956851f108c14785ae8c07180c346c04702e918063008a188d030c0c254467f826638a2330c6610d0119f62268a9a8cf714cc58f4673847a08ec461436d871a0db2324c2ef1b791916247831a8bab05042ea463784660772315c32b06c1186624784a886370cac18d42238b06088a305c3f705de0ec41ba86490ca518266e0859e8c0b0e646d0460382e205d406680948c030e6421745f5958e0ff45234203840627fa2f8c2390581080e1fe89de830b17d40c282030be1076622381d88beb180c30085f48c072ab456283f5147d18061f783fb149117d652d83ed15d517c655a83f1148917be2c2858113a517b607c8dd31ce205d22f5c57918d517a608285e7878217862ba826688df35f42378cae8bbf01dc30441ad835a05dc06581368bbb112421f899c8bb703e420c83c28bb326fc221899e8bab066c0b845d3884636b22e8c6690c5e0b122e7c44b089221422e1c5c309c213b453045c39666139c53645b98b0a275a2dac449087e2a3a2d2c44b087e21da2a3c0cf01211506419843f106914fe2bc8e028a2336fc2cf44ff85da118a26dc4e91005) (ReplayFast.packedGroup 6 0x2e0a03bc1ef16ed01ae14c89ea80c30a7c15088088087010c034401f803e148c040405183420182014c1b10bc9007e00f802900d6007c28e80510a5601dc1b880af03fa1b442bc80f701da05bc0e340af80d6007c2958077088615e408486a30cee02bc05680a1049a007c277814503f61b720a2c06b06ce01ec03c85170a9a349a084c01f09de14ac15780f702de0a6437140778a52051400f40518a5214740358427015a02ac050807b00ee14ac07f825904fe093c1588109015e177c091805112ba1c2435c8367054e051c646412383fe1c3a057c51d003e1f8427782da80a301ec03c81fb00a21dfc39b8367054e34ca035c06b0246060c03581230dde01ac091801f09d2148c3d8406b80d614ac040c01f0e0e13a43e9406b814202b41638081055e0924035408181ee177a035c2c70ec21c7436c806b03f20b1c156801f0af202b4055807b00ee1aa42fd851b01020adc21d85750f06020c365807500f22fac5f382bf0d4e05aa040c06b03f2007c2bc86a30cd601d403c851b04a63654396828105bd01ae156801f0af202b405580a1015e147429582c7049e09fc1588109038e13bc16d86e30dba01460fd807b00ea01ac03c8077047a01445df8d2480a307ec6938c7b188e2f9c692836502fe036c04082a9054e01420e3c7930efe1d6439b87e10e32113414c8257054e071a13fc0a1015a14ac127851d00ea01e414080ed04fe1dfc368835d0e32020c5f4427f8502007c03c84ef0dc60b6c13f823d03f6348a16dc51d0df50b1e5cb86aa855f0a7414d86b8855b149429480ae851f160c1574283872e0fbc1d9427f8a561b720fec71906ba07f43bf427d9b3a371c6ca425984fe1aaa0ffc6bf0eae1d4c3a481fb03fb01d403c80770106051c5e541f983f2113c22885250ee907e6362844d0a4a1b020f2c411090d060e00f87b509de1bba0a2c77f09de1ba20a1c4111c6d042e20883bc815f007c014c0290dea13bc3e740298b8a007a013c40301fe38d200fc7ef003e02bc0158027002e00a4265810b0eda0cdc14687688217007c057802b099616340a18331081e042a0a1c4230b1a132c085c28d0b590306077857d1c89017e2b78573097d008e26583450c71007e0c18023003e013e12c828304c5007e146801f015602bc05080ad04fa01ec013807709961a5c2d4858f055a079408a846b0a921c1c0f88d05188233fc6388cfd1a1212b4085403583e207e40fb8cbc8047060c38181f1028a1f8c02f8b97009e02bc05680ab003e028403d807500f201dc13e8109051233fc5f08c7119fa33b462080c1006a0e0416d81ff03fa008a02fc703028a1f8c0c181f1009e02bc05680ab003e028403d807500d601e403b875d00be09f439d810905620a9c6778c7317c634346218d0b03fe07f4060803502fe036c1c083d280bf03b436a8703028a1f8c0c181f703f207c405680290286077402f8b970a5602b4050807904921c6c0fd8cc880bf02b401481dd0e06060c0fc805f09961f442bd84eb09ca1dc43f383130f8a0a3c5cb875c851f112c14e81a10ba1051628e87d109ca146c3f341438daa33040a2814300f232ea0a2c07b1985050e0c1828f00ea01dc0a18bdf17922d34148814717c61edc16381230eba1e5c227857682870b6c1c081ff03fa013c03580c1006a050c03b8c768287050c0a2863e851f013c03d807500d601e403b8cff17c231c467e8ced018200d40a1814507020b6c0fe81ff0c7d094e0fd87b28307060c265828f0fdd060e0c184cb083a12bc28e80af015a02ac00f80a1096201fc293827d0a8a094a258c52b149d12be20e84af0a56060a257c0ad0142105c124441d883a02b405582ba883b060c20e873f095e14ac38e44af854e14743f2807903f6349411c8706883b1c4c3b04183830610743f740c38ade030a20ec0a1002e132c034842308170a342d741e580f601dc2b6843a830707940c1841d0fb61644205441d83ca132c3e984d30e060a3e2c88dea83cb060c147841d015a00a40f280ab00f201dc5c08b6105760a445c3441d89621f7a0c1c183015a02ac15d8b97056d060e14787ef095e04240c186df16bd060e5d180791722132c0c1812300f601d4015801700ee0a445aa8b650dca10741888b6306fe053431e46e580ee01ec05780ab1bfd060e05780ab08ce060c23546df974601e403b86df16d20a445c946df80f601e403b86df16ca0a445c746df895601dc0858b668c7b0dcc3b1410b82fe036c1e7863d021512be2c6840b899637aa1aec71903f61f82147c28f0fde132c2c6803a851f132c3ef835d095e1bfc39884d309a202b405580270052077c3728b8908160a1c08a86df16ba09b45d0828f05711cc625780ad00521bd40ef8b8903a60a0c39846ff9762134c26686fe97631f3c26c86f486bb1f442698702862700ac00b852506c20c4c1ae44af899616a405780ad00520ab42c8854903ca2ec42578b8897df114433443a989ce160c5e9402f805e0ea40a5c43b029610d2417c9ff089620ba5e9c4c70e552c0e2738bd29427112c223885e8a83150422584451425125e2da849716052fb606780928b4b169443f844516052f9617a872a97bb149c03f4bdb89123032562c58515892f5e07481368d1f0a9c2bbc2991b4d08c6118876a842b0a6c10a42759c82072a0e1c5770992070c13a401b8036)) (q (ReplayFast.packedGroup 6 0x5a414187c70732061c3c280090b06127c34d866709a21b0c0d086b91569134602c80570d7e1f1c3c2849f0d3a18d40cd80ed0dba1c920c3c283056a02c4051840d0d8a061c07b81ba87330ad405880a300b2015c20c8187027a03e40dd428384f21e6415a841f050505a613c82b502d21e5420c828381fe061a13cc1690fda13443e3875f07560ad402d805900ae107c0c3813d01d603dc0cd827907320fbc23d828318b2340c349826d0c9e1aac35d4399856a107c0c380f700b201742bf839900c61eaa1ccc75f0f56114c22d83988aff0a643af427b89960d8213cc05700b20ad426887c7083e04f40cd818701d61d7c02d827904f60a942cb828387de11ec349869d0c9e18d46ef828289a31d7c15a805900ae111c1fc84d10336068436281350d8203ac2e444d189a20fe423682b50da203b413d857f0a221ae602e8dab1952016461b83cf0da913461fc875f056a1ae436586d109a21ca42cf869d0c6a1b7614c82a705851b563af805d00b6016402b8dab0d8e30dc6548c9d16e20a843d282408da30fe4223805d00b21034031818708a603ac69646cb8d721d7c15a819b03421b04362c05900ae103409e46c180b2015c36386bf81ee04d235cc3f9088e016402b847b072e1a4c32783b301d61ef422383f908f61ab6110869a8b9311ec2e482828d57113c14141698f5a0ad405986ab0a0a028c128875f0162016c02c82b90fd21cf4382823f02d11aae38882b488e311c462e468d81fe150a26fc0490d1913462c185850e51131614d829d102d0cfe19f84c5165e13ac53444c589be134c532433f91aa2464268891e85272ee419f8d8880bf15cc2b78575098a1ccc02f418780ae061a117c22f05251a9e05d82ba8ba303fc71e4351891213ac1a845918b2217422a8c4b70cc2154229ac5350a9d1a96299854e84df0a9c1378bf50c491a063cd896907de25822e1c04100d10516204814485a7170c59a82d31689185e2128215830a35c2043c6170429021604287dd010e298c2798916810b02145398bc7124d0216042808709ca235233bc3ef15e9199611c823f1301198e2bd857d159906462c181908cbf36641e0465d836205c2219c43302e1190e1fc88f08b770fbc1fc88f689730a2416644a1924e229c11e88c4831f121c0c7847c86a319c4321867909420d440f484b889671124259435595662c9c57e83eb15b907d66a783cf1a95077e2818768806315e4706401d86aa07d425e8031003a029c0ef433d832637e20cbc33d089e113442a418b832e062c16885ba8c8322bc45c83f911550d9614f823903920d92239c56f0ae613021cdc39b028e11ca1a7c3ed1b7a19041a7463f85d2132231ec41904b10dd61b383748c7315ec5cc46338af61d9a310c2a70c42183a313c3f9169d175e27385d68c4b160426e859c89b7136c44443998e7a1e6436b87b9054e113c0a383990c4e06522c5c58b10790c9622583248c2b2d2c495823f14590a5e31182968c1f0a9c0ca460b90ce112c563458b854e20aa200c82f089e111c41a436b8ade0f8a139c27305650a4e2b78575038904360ca8293021a183c5e840e381c604520c8c585137903f62c589da81e703cc07e8032805f0dac0174107820e17820b6c4011c7501160b68044829f06440a746078b022ada111c57d044517d614f86328863111c21842e1888e182a0bfc4e705c104360bf810c84eb112417a83f904e9175e2bc85bd0a7e19bc2b087228ba7106471b41e383c616822e8c41b1bc11736351866b032916262c4826e8b8b160c1fc84470c1107c62478777097e08cc0f845ad8afa38c2072c0e50d5a0ef21ddc2f7077516ae20a8dcc87a311341e8458f85422bca112c2250939153627e85d28a932d0c5a58533169115162c983e284330a8c04184510c2a086228bc57b0afa290225bc4d9096d144e115824d014a394a145c28b099b098c2b785aa88e70d9c32e851282c7197c32d86a90cc6058c23944b1854a0652257c2570be512b61438e74893f0fcc23d447587d6093a235ca7714ba0fcc52841f783d207dc68b445d85360a64403441d80ba28da039c073083a237a174c2e906611076737807305de233a039c0731cdd0f4e066809687630a9c4f5409388ba1212022c0cd008a024a1c9c25504cd0e0646b84e914cd0da61b484cd09ae233a1b4c8d109c6244a0f9c3f90a7d07b60f681f316de07a464d41f383e6079c5b641ed992e2dac0f68c9486cb1d9424f435d853a17aa19bc58b09d20fbc203433384c2099a189c62509510bf618383c085bf123c27b868085b7158c2278e30858f16144e182b7850237c2157c32b0eed0ab622788428553115457f427f85460da210bc2a30106114410b425985fa0f0a129c3ef049f0e5c17a844d076109263cf8b18846b15f4352418d846a06320aacc3302aa2f120ffc3f307f227f20fec6070bad00760348665003907e614c85cc822b065c08a41f586aa12f4332833283e30e4c2a241eb94360fe450041c7965a2ef20d5ca25054e274a0c1c9cf054e288a0b7c951054e24ea00ec01d066505ae0b58cdd1a0e07a45cf416b82d607c40f58b7a82d732fc0fb8b84828b06ac242408188ea17d203bc077192a07c45b5407783ee07ac5b640358e72020401a80770e72020401a8b78821326bc1538a08815f26f41538a1081031ce40fa81f703d6) (q (ReplayFast.packedGroup 6 0x188c0ca884713d618e40ac8ac4837b0ac434682d8818702140b185d1132e058c1c38105068206f41f483c301860df415541bd8b0a166c3498623032a05040b8819b059627aa0d7c0c3011e0aaa0b1ca77010a06bc0de816303d20fa452383c507de0a041af8a5083d3265c52388470b0a2d620d7c08503d20fa41b881af01ee0a240bb80e9027d0dc60f481bd02c60a064cb8a4713d60f141f7836514a21a4c5378623050107a60de851714ce265c52385850376166c29f8a390d26147c0f48a70837b06f41b9435f88b60e2a0dec1bd010a0d7a0d9c3e903650d7e14d8955053227a45328a4506be06bc07b8e550a1a0c2c3e18d5c86bf0a6414489e8837b0a640de83e913d606cc1e241bd8536299c53a8a4712ae06f41adc52d1471058e53b8085070e0dc41af835b02c6145c4cb8a55078a211c0a386a30cd612c403b435b932e161428b835a870f0dc41b9c29d108d0dc6524835e86b7291c52a859b0882382a0d9c1b3090d0b6616c8a5282c7058c1ad884086d72e6434943658b3a16144cb41618336308c0b0815317fa323c0748e27026d0d7e286808506820acc6bf435b889e111451e434186820ec44c24341854e265a00cc57b1819000600c80008667112c018430f89ba297a162c44508a228ca15cc443107d0ad607f8726856301ac4f2884514ae265415381a104f10ab640e844513210aae72183bd0746069a141cbf91ac60dcc6ad40c39c860ef41e183a307420c3c141804701850a0e26f830e85030504307427b83f607e213cca6513ca2b144ca42758ae215d431f426f8b5603e420a8261836212040368170819f033c04b425f81060d92000c0010cbd03ce00080f284830004199403d800200f20c6c00103190896000825e844300045d7420f8002083a105c00104c107d6000895e81eb000407a404d800201320f6c0011b8902f600080bc8067000401941e989162f4c1d684ae837b13842d882f5037a06ea0ecc3c70ac617aa0ebc0f71ca9072e22682f504ea06f62b0856307b612720ddc3d10395067e21087d482c71104156415d88aa05745a78ddd0c9a055c3c4415d82ba058c3024087810e31a2086c29904ae0a9c2c2820704460434138419d8b0a00c2006c00d039208e4043c0870ce9062627484cf11a1061e07f83c082f7100c72140d981fe390a061c18902ed02ce211828a816312340eb40a3872e16b203bc2890d790006000870480af15d41b5400180020a2402b405b8ade382202bc0571736016c66c81e91a01016602c826680cb0e5c1f2406385e6122411281d4800b134c00240598aea0ef2004c14102d1000e14f82a704163652000c00905020ad400180010f32016402b8419030d000e0018009024e02c405181bb00ba018c00180010e7a1d7c36182a10f2200240cd86eb047e0b143188695179a0a343ca40638ebe000c00080630d860a8439e82790f2a161402d80570dd605ec3e38dab034207b411b82c50c621a5403b859c80c7106400180b10146016402b80ff026e06ec02ec5e115d100d620c80159b9a15d47154003800203dc133857509861e62000c73d000200540ec8035016602c402e805901ee099c15885750ade000c1f483ef07c6178a001c585046e167c34980630936000c03284cb07a101963af8065047e08e43be852d0e2d019637086e70a5a1b6a031c0630dc21bcc29586da80c71d7c11f82390f9a14ac38b40358e7a07642c28015046e00043af80b3016200a43e383f901ee099c15885230006132c27d80350de609bc3e540358b0a1d7c13a8035047200e429387148073161413740358a4a1b9a001c5850ebe167c34986230006017402d8057006a030c37986f705320a9c267860f039a2e9406c8c22802b09e439e80010fda002402e805900ae161400a819b026606c43e3844707f214442cf84530d26018c327835b05da1ebc3d540158b0a1d7c07b805900ae04dc1f4859f0d3a18d42bf8aae80031cf400a81d9044207d436b805700ba09041f4875f0b0a0a8400082c50c621a5413d859c80030fa42c280b30146017402d805900ae0944000859d099600d437e86ed09aa15ac1a086f6800302cc05182510ebe06740cf82a10006016c34c869d0b8e18d416082ab19ee017402c805704da2d6c6268c3b000207a40de8039070e1bf4032855284831d7c15085850166028c02d80591b3a090434e81a10c6a1f1c160841f04a233e41368c5083eb08840ec80150e7a0a0c1f787c7088e16145c6860900ba016422981f5189d0a0e0ec873d07de088400a841f171a02cc058805b00b233e4628826d0572350a110c0150e0a1d7c11f87e883b309e43f6417b8a4a0a0a00ac73d0dae05ec00a875f089e0fa420f8d9d0f8e1a6c0d08220802b0eac292801482f709e40bd85250f0105ee3af829907560dc41418dab0f8e15f439e800900b2015c0bd83cf026e03ac14681d906be1f641fc839886bf13ec291835e83b3017402b86d30d9a076427d87be879f0fa421187ed0dae0e666ce8bef0d250a0e20f801482f711342be873d00120a3414183e9083e103409987c707321d7c22683cf034205ec36343cf8d5a36721ccc7c700ba016c02c87a90b6e1c040e98c35193e0f3c28c428386e20eac00a41d987f21c7c0ec401580ba015c1b08501002909e61468008830f03fc09b41698532183a004c2790ebe) (ReplayFast.packedGroup 6 0x16062c084d509de1fea1dcc3a508b60ee22ddc1b90bc916d64e383f9135514ee5db8886839b03341a1853b0a5213840e644d189a22184226885089a3113c2288a8086f713441bd4597938a112c41345818ffe137444643bb856e0eec45b457f856e273427488b68a2f120427485168adb13a459d453d8a7a13a448683f311f914f658a83f315e114ee29d886308962b0a29dc447089e2202241c48309ba19dc569451795960fbc57844c38b0616144da43df8b0616144dc43bb89ba274209fc4e91219037609f80dd02790dee541845110c50dce07f826686b715d42b7876b08e50c3e20c83bd08320eec07940cd8a4e033216cc05f04ce0b6413142e585320dca165ca1b088e2802152c4c305490b161bd82c48563160428b42ab820a1e32152c30f10bd033629180cc84930a6c14e8810819b03340c440e5874a393421a8e2705ca0f7a06fc33d0326037c13240cd84f201c401482b700e20b2c6e7824907d2149408282ab054a00fc06680a501ca04da152c3c31ce20aaa124c071059609e429182b70ada04143c681910a76167c349862304f214f412482b106b60a942db85eb002216d22b8c30105ee082a2b6c07105961d6c13c42cb8a460b2a2b5c989089a261a165c27900e200a416545658aca267c22689a68acb11242238998896728842238a08859712cc1248447059512ce03884b3005209e22aec29b12a114664e483f9135d12ce25985230a3112ce29d85230965154e14d829912a112ce2b884b30b0a17ac29ec29b056114ee52480708a3315ac12444db85320a6c49644b38af214642bf872f053615942b6441187f23042085c10b089611444cf433b8676219c22688568677113c2288a86831f0cec227844d105901c60c7827909b6148c29284b30822132c03844db8a46063c26d844f059512ce24c84e90966237422587f48987113c226884e831f148c0c741b785420a7c40c418f89b609e400f84cb0b2e130c20f855d0a7614f42f2818f036e02f2261c553098615e42b882a5064a09222dbc0ff16e5130e15182a1098613a44a34597846e154c2bc83650ae2369c1524571856e060c27482a5054e22ea038c0ff00e115b615b8599139e17ac27486408aa709e414482b7003e132c131826900be0ca4235c0fb04150d6e15b85528217207c2248824818f173c43f40719c860794063818f02162f3c70f80710ada15c41ad446988d6113c23442af8b260aba0e6ca13039a2af22bfc2b7126a13a444c456b87f20b2a2a9c8bb09d2273a28cc2b7139613a445a45178b0616144db45158a621452288c84708a228e20a6c14d10a6110c43c414d88a211145484023804605345d5434597360d146af44ed88a211144ce427984f213b453a84ef11ad140614c829b129913b613c84ed09e624a226fcb21143a271c13e897689a3113c226885289870a8c150889a8983113c223888284f3148c13c44bf853a0a6c3f8427d83f609f2258c03d0981124e71e8e0901f612420f6c1ed059d124600f84cb00be0cbc10541ed85a206a40f6412f825204bc168448989121374569437d86fa2a5c2268abe891b1234561844915051236223867c891323b426a88f08907120426a88ed07de23e2240c8f107de23f206bc6190a3a121c06b848288d7236422887f688d311343fa445d917a22fc14788c0879f13744bf4371879e0f6c26a837112110f6e321890c879f13bc26e8b1d07f22b4a1c0c01f099612a4189849107010f1626e8b4087830f0427784dd15a6111c58e43c187621354484844711d90ec6486844711e10e7614d889a85732acc27781f18b760ae206bc0d703e10e66202862a87170fe41f78a8a870f0bfc2ed41ff83fe282c1f789fe86330c6442e4381892603ca1bec447089229fa1b9c29b12910dc61fc88ec86cb0a7422e430f88a229f20c4c189123613745984189899e13a4490417f82fe06240bf830f119d0d86223844d11b90d7e052846886b714ec25f42d982560d82165c8f509d22b3a162c7a315790ae647383f311d10ac63c5897c854b231c2748a228087010c09b4279870213cc273891a83d307a4127c4e909c224a20f4cb3b09de246a0e6ca13089e21f20cacacb09de23aa0b1c2a1167d058616282b91085051e17685e881b30bd423140c394ee01ae4cb80c300d606cc1b985d1108e1614523844f01b20f141ae40d994ce03641f48e1281b30364152807681b3291c423858501b21a4c13c859a81b3188c327819503d22944127816080d706cc1a08163132e01ac2bc884713d603641928a5c81b327ac42381cd07d203640cd848681b318840a380d914a907364f588470b0a36740e686930c4606540ac835c850318345e841e98282051c5378a54836707a42e881b284f313a446b41b38366265c2c28a67148e0f1452e84470b3e1a4c13c895711ae13a40e5835a84f30a6c5ab41b384de07a406189970b0a299c52381b311ae13a40dd816083d30d044cb816313d609bc0f48dcf08d507a614c8d9d05961a4c0cd8623162e06520b1c9970186299c523816313d506f622385ea82c70a642bc8163033a0e742d984e90b9618a40864163889a05862928a38818729dc04281630ba2265c0618387068206f41f4816103d21a4c1b2416186820acc0b1884504f203fc2868160837b0d044cb858501860e1c0b1859b0d26188c0ca81bd03d3))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc07b85c10a5611e4295804d0b62166c349864f0f5e0e5c176804d04ce0c4c12a84f7043a0df22e0c52b079d0f460a383d10b8117264f687f913bd1706026858503fe166c349857913fe282c50d8397091612ba1e8c04d0b0a051c0ff83d10b921704026852d03e625043bd857e8b9301340ff859b0d221a4c2bc85b10a5a1e9c1e783c108f30a6c4a143d1828e07fc2c2804d08f20f442e0c1f314010f462cd869307a207cc2decaad13d911e6026814703fe16c451185850b361a4c2bc869107a211661e08a0887a327bc1e889fc828f07d40a3442b93e6286c506842b1429051e0a38a22871314d46e1854f0aaa11e422c85bc82fb1d043a189e713ba287c2a78b7d0aaa05f41c485bd8a6e17fa0a3c585009a051c23145b58c66273a2c0c8690b4e14a4425456992c60a9c2f842af915e15a43f941c1888e296c304817d0bed049e27b82af024e070435a457f918622fc44d829b03e5137e502850109bd1456165851485f70bec105437d85ca0df42f5456d853206722afc55f039225040dd893e8ad3112c2ca455f917e06ec45e453d95021124560453b802225e226fc04d03e6137a28bc1fb1281145602687a7006113b614d893e89bb095c1cc44d583762c0c4ee44ab88920672249c2a1053e202a248c4ed103e169c411433f85420a7c40242338aea08ca035c59900d5072e1fc81ca82ff05fc19f40fd8b0603f20fac1f50bd1117e27b8644855f13dc157414588be051213bc5790cc5038e13b80e289130e843ce44838af616f213fc45104fd0b6e2af82da83e7111c0f943a987ea0ea2058c587016111764cd844913650c6618c83f907e62162208c29d0536202a1edc29b07b50f7e14e880487b70a7440943cf85320a6c4a043c590360a8c49643c189160f020facc8703e90f061cb85c10d650eee14c829b12950ee61dc894b054620e21dcc29f0542204a1d6c3ad037602721d6c299053a20b21d2c59b0d2619b42d886f90ff20a644f6439d8a7e06744c743998af2122c23183ad0ad10e06560844b10c10dc6567844f11110d8641b844b14350c0e413844513810bfe41b844514290bf64d4844713890b66402844b126509e64d08449138908ce12d80f305fa082a0f7c1ef10ee110c42841ef888a114454741dd8b9e031c2288a98839b0644018404d839a14ac02640cd83de34f2026c1dd009a033413c8233054629242c04279856e09e40e682df00a238240eec1cd0a560772119c2d909aa13bc45141dd809a033428084ef05320e720edc5b103b507360e68398837b0a6c14e880e832b0a7414d8814827f27cc150884e822b21f41508a1a81af0a6414e8836809b065413c811509aa13bc09f80d7056e0134459419583ba04fa0a6caa108a2222206bc0d7027f073408a410d880a0ee206bc0d704f2043426582ff0c3104ae1b088e90892236206bc2b704f20434026c2df00a2035c35a804c824f0abc31b8644821b09e409580cd01ae1614119410195b62824008896681af09e4095811509de13540668279056e043449081b101ee05c40bb84cb0202107c29480d70a5602540708b9c821b045427784d5021a248208ac0cd022a15fc15b80cd0702045413c83bb024e0e1c2da89c70a52268c2248302824f0e040ee804c822b0dc40a68381019a09e409f8585032a03e46e7863d022a2ab40934195827e0f6c0de819486e305342c28279056e00d41b882df00a21ad21b8c381019a08ce1e083710bd505362c28381019a09e42bc82330b9203fc2db863d029a19a4349859f004e14f2119c38103ba01342bc80cd0b020e04119844b0cd21a4c2c283710b3d0e061c080270702033413c82b7099616641e283a5123a0cac02f86b4874b03341c082b704f2035c1d243c5821a03341d2c3c512510e061c08399819a15b44944381856e03343f58279083e132c1c080f7036205c40bb810101c206b4294852b01290e06066857903ba043424185810912167c2278e0a86f7066472943038a5617ac0668279056e132c2bc85610b0a0f7c4ea89370a2a1912080c30302020c4a16cc3cf114908ce48684dd1639077613c812b85fe0e02093c8e109d22a7a08ac8fd09d22bc2086c4ab019a09e415b8579009a04ac2958529022a035c09384ef08d216cc314845d021a22ac4778011113904362bc85b30c52172c111810d1159049e15b8279019a013409580d7022a14ac29487eb06f615e42d985eb0c52077206bc2df00a2132c2c9826304ce049c06b41dd83ba0fbc56b89ab140a00444b241dd93722bdc507801112d504ae09581cd89de138448d412b819a04ac29d844f032b2b2c27488f0822b107c2658289037201dc08a839901b9045603380511c11037609e80dd022904ae0268279056e132c095832b083e0b62095c2b7019a1fac28b85ea809b09e415b84cb032a0b7c028804d04c6099c0958b3280a3007c2658376809b033415c804d09de07342bc85bd056e1a5423d8d9d1159013613c819509960b7c06681cd056e15e400f84110b26191415784910466077401684930c320bb40268267072a0e9407585b30b7a17f432883b51586218c50280511571104615b80cd07be2acc0e685ea832b073406682b70b9213bc2708907032a104445845c9839a03342bf85850bd60f6e09f83db07f213a4565413f827e2c521bbc05f0652082a0afc15f06ed) (ReplayFast.packedGroup 6 0x2b4358821e80970234033804a80b30c9c1f183dd05d60474219836e805301842948028808706c407b817702e203840218bd6805300a404d80610b0a01342ce869300b214b4083814302a20fbc0b0816310d9058623183af0061054604d806100b214b40804107809a00a404d8061020e161410d414792ce0fbc4b641238362075a02cc0ff07d20162083c04d0a52041c162852d028d041e1f4858501fe09641e184ff02450186014809b03820fa40a882ff020e01840d6814385420a7c24983ef101901861f4804d01fe390c0a1816105420a7c03083f5101905862c2859d0d2a1a4c2bc819d02c20fd42c08bef088a2a220a8c1c101361614014804d0b3a1a4c311815100221a020a8c10701360fa402680ff002a07fc0a841078382026c1f48585005201342ce86930af2041c02e82ff06c2124c1ca82a5071211a45f783cb12b10d86336816307390bfe0d880f702ee0bfc0b84107820e0b140a3c681079607c2083c3e90b0a01342ce86930af203fc1b08147020d0d861f48014838314ac04d83e90b0a00a4026859d0d2619b40e083b7035a0a841b0839d87de0e7442543b781fe01620e0c1c10b0a00a4189c04d0437167434986230725070604d83e90b0a00a4026859d0d26086c0e08313020d070604d821b0b62149c1f48585005201342ce869d0c6a03dc0e0846305da0f0c0f8830515650e765f2886c86270d0c23180ff0f1d09f62bc80ff028d041e2bc876f05422fbc083421b8b0a00a402682990061070609180350589026e10d809b062607040148101089e09f440c41018b0a01342ce86930c4604021cac04d092600c204dc52b013614b418981c10675026e18981c1009a026c06b819c872706c407b800902e10e263fb83cb1015026e2c2859d0d221a4c2bc819d013a0f0404d43618542219a10dc029009a086a095c211033902d605a812a86271614014804d0b3a1a4c31180f7060f05a42ea886a816b02d424641c18382017607f805c85ff00fc41841c1838214a417f4305854e18b217fc585009a07040fa81ff006207040fa847e850b195c2f3830901e90706026802901fe0a1417f81c102fa14b42bc827d054e25cc192880e85ff0a1407f8029009a0bfc2c2804d02fa1264018417d8b0a05f45e942ff81fe070214bc579028d0706150858503822222147cc8701fe12241198e050c7a395409981ae850b00a402685850b3a1a4c311816910d605040cd8dd0835b013419d819c82e729ec1f98a7882a30fa4721815f0ba605420afc5850b3a1a54349857917de169c0ce844910e505460a883fd07ea2a2a0a8ca3107e628d2091c12315ca0ff4525412387ea299a083ca9507e62a32014c585005205440af8107009a1674349883d14120a7459f4107882a1a3407f852b077a195c1e18107060a048c07a415f944628442c2815f009a1674349848b0af212bc1cb8a0882bf0544014841501fe0ef41e1868d0b0a0bb41d0839501fe01342bc859d08c61a4c3aa883705fe28540af83070481057e32d864713e619a41b3815f085d05460a880290b0a01340b98285080206b42958172850b03fc142804d03fe0e72142c541096a0c1471f41ff8a560d920b9c04d0b0a05444c981ff0b361a4c336817313c228341db89fc82e700a40ff804d02a216144c98a23080205ca0ffc58502a200a402680ff051e07fc142428f8a8238fc176846306c10a16026839c83ff03fc06b81c188c605f617685e682a30544014817d08021614026852b035b0d94018417d82a203fc2e941738b3a1a44349857908b105460148585009a15e42ce869302a21004334809b0b0a0544511840103fe16142ce86930d2215e41e0809c82a31674349865b0af203fc20c85b70c7a10ac0a3c393091619b42f9872b072a05ca014c0290a5201342c28147005205440be89fb089a00c2021c0f7036205dc20f81c0805316140268043075600a4424859b0d2619b403583b7144500a60148146808705440a381b10b0a013407b8171028203841478285008621242cd85170d26095c14b4043836210541e181ad00850a3e20f805914110a160d88e55043a212426381da843b06c40bb808d1caa16ac20a87350785076e2e48a0082a30544295855c838304dc2958529007d05f650481b101f210542e981710786038418481ad14d905460a8817d07de28420bec585009a167434986910b6215e451183c11421054602681470b6216142ce86930cda196c0a88a010052172429683ce82a306c42d580f9082a150c1ca817107860504176872b142a10b422987d6828f28841e8804d0b0a051c0a881f303fe01342c2859b0d32171c1898523140a1554378852d128105461e8852902f90326026859b0d36199c34c85c702a2137c29a854f0aaa15fc52d8537019208ec385870d038105f60268585028e07fc2cd86990b8e1a6c33383d1043a0a3c2d886930c9e191c0ed80eb02fa27844f78a1f05de066c3d0837882fb166c34d86670d32171c349864f02a2171422b852302fa19243a38745117a27dc14285550a6e296c06481c083b703bc54281da851f16c40a889fd0e9a1d2c4ef85230712281210ec3d1028e08744ff8a0b051e14a44f8428f851e14ac1bec29b128908760268585028e08740f98a08843b0874296855c843b01342c28147043a07cc189c5bd13f908761e88585028e)) (q (ReplayFast.packedGroup 6 0x36e02680290b29026e04d80590006013406d80ff0a5616541f48e43039a05b471c82ed01c226341fe899e81c315e40708825126626fc1b3827e81c315e4354864b07fa0dd44c840db870e373c04ec98f0b29026e02c80030a56136a02cc003009a01642b2810b1b9e03e422e85830136390c71f83e905da2f4c13c409b8bba176202cc003009a00a42ca8519009a000c014859507d203fc0e68e3905da16d2025c33f078900a600180098532262a001c0030a52012c00480290b0a013402c859d0d26188c1c984d10d1a07ba02cc9f5088611442268a17107229845014009800600a400480590a520772030c381088e113c43f405980b200a400480e48097016401483bb00c1000e0148585009a15e42ce869301b6027400188851732113c2228ac90d1a2c1a001c0590052027406d8585009601342ce869d0c6a1a4c311866d0202038400180e7089e026a001c0ff082a0f0c1768003094504060148059013a03961dc806081c3204c227844512c61a344b7409d813a036e2c2804b009a167434e863500b200a400480db110a25ec58981a11c2a245206dc3b90b0a01342ce869d0c6a1a4430d86930c4603842d2842704ae0a9c0b48d95040e0b0c138817902b2036c4098149000617c42fc83c9050103861dc858501c1002602c802900960a6407b8585009a167434e86350d26188c00480e5054e05a42ea8e6681cf1614026859d0d3a18d42b488ee81cb01344ba81f312c5038602680c6801303dc00480d98bbe032624482331c55002614c8585009a0024018853d089a111c54c4009853203dc2c2804d0b3a1a4c3118061092e38fc00485ec818f167434a8482813700a444940598a5a14ac064804d0052026c2c2859d0d2a031c02c82a109a2067202cc4d100b22212063c0c700ba1614026859d0d2615e406c8a9908962e6206cc2a1009a11440ce40c7809a0174063856c8193026c014883913ea114441c8585009a15e41b5859c816b19b4327849d0ace0ed204dc585009a012c2ce86930c4603dc04d808f0191026e04d809d80961614189409b8a56012c0148aa701361124592409b8b0a01342ce8695166e016614c84828097289c014c04b0a52026c2c280b5009a1674348869300b200a40db80d8805300a405a8059004e013404e4059805203dc02c8029016a1614026859d0d26026c6e7862302020a640f9853a81b300c426e80e0813b16142ce869d0c6a1a4c311809d01b202740ce40d990ce05a40ac80d881c3058c44440d982120b0a064c00902e902d605a8529009502d604d8029004e02d41b28585009a167401886911446137450440b5805203dc05a8059836205c402c814501ce1ad205ac09b0052009c2c2804d0a2a15fc1e58950813714b4025408d881206c407b803f82ee05c401f8137029e0166204845b0fad012e0258029004e0164204806701360d94012806080cf10243ea40598a56161402c804d0b3a1a4c3368029004e0234056819d0542019c04e40ad804e0cea046c04b0b0a0c4c02c4067811a215a02cc52b00b10186026819c80b3019c02c804d033a01840c7406780ce028614e883c8137116c072408d97ca035a033c52b00c300a402580590b0a0134113869300c219b403581db1606288a030c0f70cba0504349865b00c227ec3008a0880c3116c42d4059804e00a2025c029009a012c02c8365013501660258059005216140268dcf011a01842ce86930c46028405680670022256a056c01112c102862c2859d0d26188c1fc84ab00222562030c04b009a01640148dcf011a1614030408d879e0fe414c837c809700a4026804b011a026e013834303390236025805900521614026808d05421674349866d0136028442e884d17ca14ac08a40a187f2027204dc04d07d203fc2958e3905da118c06b408d8b0a02342ce86930cda026c1fc89f117ca14ac0f5409b8b0a0274046c3e901fe38e4176852b08c6288a025c029009a373c095829900b200a46e78599040614ac0f58585009a012c1fc80d913e1012e0148dcf0b0a01343a7846305da012a030c59d00c20234349405980521614026809b00b20d9401380b480b30164014804d1b9e0a64095409b8a56026c0148585009a028405680b5868614fa056c0ff02fa05ec0af8aa08143026c01480591b3a1a4c2c2804d054202841d680d6814316c4323804d080603fc0bd8e39052e0bb409f837510e9026e0148dcf00b2013404d8527016a067204dc29900b1019e226819c80b31614026809b00ce00a42c2804d1b9e166c34980590a7e02344f6844913fd01660268585013600a46e780590afe166c34c86790d26191c2d883cf09da148c28084b705ca049c34f80c905de25141bc82130645026e2958058811b15e433481f3089a27c2030c9ff13da1124018405980521614026805900c2286c4f984490f4e14fa030c585009a0184033c4b506ca14fa030c585009a373c2af878680b316140268059096a14fc02c8029009a288c2c2859b0d260eb4201827c80b300a42c2804d1b9e016403082cb0a7d01860148dcf01ee1614026859b17a61a4c176866d0bbe012c26a81da80b3161401480611445012e20680f711921ad402585750ade15cc02c824080c301342cd86930cda373c07b85990916127417688c90d6a15d42b78573074a06cc20680590096090403c80750142) (q (ReplayFast.packedGroup 6 0x18e144804109960a240148063172e098c13485750ade03ac07d80690d920b541678185084a06d4118822f147e149c048820d114e227c3f888a1113a160c225840680d3156c01440679bc60272031c289005209a414581290ab60b52030cd5918b609b4682405d8b8609a2014c28900820174014828900d2018c7098061011a2e5c7048e3d013e15cc12d80eb01f601fc05580e300ce0b4c20e84a8815700a41ed8b971c7a03ac26580ab11222be456c839701dd02ae2dc853e813b097409d406985120174014828b172e039c295850d05a6185a033c56f0b52017c0f0816b12461ff447788b511f601342c2846480bb0a2402e8e3d02522e5c02c405d9c7a00a4295806700ba29c2033ce3d0252382412d856f05122e5c1f480290b5214b406e84d11c1e05ac49188ef013a01cc0ec405d89961434144812905aa08dc014842101d60fa45a3806101c22b04033805c80c7018c014c029006f0a24020402980d20a2413480eb04c6096c6f88037009a166407180dd1c1e05ac30b80e707d202ac2958529005102ae01b8599009a0a246f8826900d2038c055806a81c706e4094821481570a2413480fb04c6096c6f8804d0b320af406e8e0f015605ac30b830b17da01cc03b8cb318022ea419e84391921037614486c90972109406e40ab8512098c6f8804d0b32185c03b852d0456388c0548bbb06b60392034c28900d200dc2cc81b9030a09a40948d6880d30a246f8803702560a52014c04d097e11a403488ab00521fca04fc0dd013e0b32034c585009a12fc29f40419be209a4020812500d2029c05280d3057612e204fc13d0316027a043c26501c604d2032c2c900b1008e011829280930124134405b8a5e151c1bf403d8392021a01bc037007a29dc01e805b020e2b8202dc289007a016c0328529032e2b8444b8b0104d203ac055406595c20194083c3ed160102ae1cb829d0b5901965708897089e01941f28b3c80cb0e5c580405b969600f61448421099900de1448037084a06146b4403785162e5c144803d006e1a5c27a84cb1106211c433887111120e5c2184037806e00f41448895111e35ba01ec289022a016c08382890d2e13d42c683e901be04740938bc11c7a03c407d812905aa394c055803d026e36c425e8275087a014c5948a5d15da2c640328ac6820f0a2408a81271782047414480df0d2e132c2c68e3d01e203ec09482d5046e08ac72980ab007a04dc6d8833105ce10f40e281a5020e0aa458741379b52070a08ac12f04d1016e144811500b616a208ac2890a120454144812b8a560162093c0bb0c2504760cc86a71aa504560948268820f041c655410b9672070a083cb53190a055c0ac8e48820304a465540ef8ba22b6422785ac811b02345268a4307d62962073c2890372037403b408d811a073c1f68ae6811b068c56040638ba2372c144808d0d2e16bc2d4856f04ca04a4096812f05aa08ac5a38a7100c614ac12680a901cb0cd406dc3451ad9018e144808d0d2e018c278836880c70a2404685af0b5215bc132812905aa08dc07584210d2e372c031408d85160234538406380c203845738ac11636018c589408d81b6132c144826908420a24075812905aa08dc5a380611b960234070890a811b372c14480e115ce2b0458982f303aa0234329852d0ce20d5c4ba40e18aaa1a0c32780e101de2b6a070cab10e422bba06dcb9714e213d421080610996372c06d886f10c2222c190834f05de14a442840db851209a427a84211b960a2407d8129023604bc16a822b094e1294294852b04c6395c126807f0aea0cf410580a9066a0bac6558d5f06c6055457d8321079a2c6c56882e11545027614e87fc80bb0174589408d8616356a033c29d112501762be868b0ce20bcc24e8567078d016616a851305a100a622780288097219c2228aba808703e410e402985b614fa004c9f105ea27fa001c0090006275a004c00300ba002402c80d8801300a4001805d009a002403340298006027402c8043005201342bc808d009600c43f585ef131624ec22f85310d0d0236295802880b3016402180290a5614a404640678b2a26bc1fd89968087010c02e800301b2019a021c0290a52019c06d844d009a00a402c804307d2168434c85c70a56027402e80030ad624bc6cb89a281b70134014805900860fa42d086990b8e14ac04e805d000626244d58d971261019e033802900060134295804b03990276291802881370fd41ae406780520164001804d00860fa429580da8053000c02c80290136027403380d8813b000c02c80290136027406cc9af089e20aa04ec003139e00a402c80030136013407b81910b3a1a441338255073226ba04dc5b1009a15e420a868d004e03fc1e182ed04de0c0c395866f092218f415683a913621114410402980ba000c04d8029139e01642048003009a15e4319803105da26bc4c585ef1066265c45d835909f602743f5409b805201340e6405d80ba016604d852900b1026e02c800301c201340018059013614b406c82fd01ca111c499877b115d0396498877b11550366026800300b2026c29685b101b2165c16c877b055d036607f80d881c3146401380ff0c7a263a06dc4db0b29026e04d80da813b08fc724409b80520164001804d004e03fc31e809c80b3000c02c809b0aca07d4085409b8136036e06d80030a31) (ReplayFast.packedGroup 6 0x12614d829d1031005e0ce88ba8023005c26280110aea225c555898300f2020c0348b3d00ea15ec0398ae105ea01dc0288e45009101de1598a3b17b2141c66f4073967a15ec44b84c50ba203fc51d8a2d15d20c945954069802e01e458084c500d22b842be80731c7a014407580c1165501ce44b892b00f228ec516858f0a462d2a034c0110aea01a40c340518512003c0dc86c900ee0dec7124017802e38f407d800f00e6004404380510311021e00b8e3d01d6021c039833b0112073200bc073002e021e03980110aea174407f836515d2021c061819108fe02342798030811b200c04d8900810f15d40464073802201cc04c800f0512027c291851d010e06e402c40998a3a000a039c51d0ba2000a008c26706e601cc704801101320acc51d88971556260c03a808317b1004651d82b3032e1314291851d049602ac5a885b30c520042039c3731c12000c28e80178006146c19d8365032215e400b866901be18bc0394089882202e40de84bf066e022200bc5790b3e1a4c33485b10536005a03acb3d0f92260a039c075028e01cc2f8848081bf02bc1118108815702ac25040dd87a6121a06dc4031c71033e1508324815719945148665015500ce07880fb0065031673885e8817b0a6431040b985360f7a055c23b129d027e16f84f706ed02760e48028812b2dfc0f04093863a2b32048c2f517b502362b883be810f0d0c1588579010e02341aa831906d61b3a046c04d0b361a642e3808d032a092435283da810f12fc043408d80620ae42f540878bd607c448788ff07d623ca023c1a7008e180a040c299053a20ea03dca0714ed01e65558451112d01d650883ef141101c62b0802880cf1304305404b8096113c0384047808e019a039c5791cc5016e29c8495063500ae015894f0056016a038c44110f5019614d80648023000c4c18003169228b400889da80d30c2417d4067834e02540528de880cb0a644a7406394420a9c4e4405b8542205a029c19d139d01265958b01155611d4570404189c2072a01bc41b077900ae151829f107500a62bd830c80472b7c1fc8b28802f206431c897c801f00dc52480170372008c00b8289001e10240894023802e0a2436480170372008c122807f048e090c00b8289001e0b44204813d012637ba011c28904d2098c020852d004614840144023802e01042968289001e04e401582c9004614ac04640418512005c364828900ca00ae03b801680470ffc2434017801e372c5cb80230a4a0a2413480230ba200ac00b80410091005e00b807500f601fc1bf852b0d11012618a828904c6027429480fb00b50106015800f065e0a2423582628057008c29285d10056018c0118289001e09a413185750ade2e54043852901f60124105802f00820b340cc812708cd0106017805308a6030c042850b02d608b428f8d930a9224a449285ef1b8619ea015c017005601fc5ee852b0a1a0c4402040638512018c131800f0b2615d4033808704d1019e02f857305aa0b442ac813680c7008c144826300be14a4286405b86fe14b428f805b1bd9008e5cb800f1b96008a024c06707cd008e031806900461744285828904c6020420b857300e614ac25480790092107406d4069851209a4007828904c6024407d8069065e1c4c105406980c6003c14480230b260244131857500e2123c264808704c615d4247806905a102462e8806300460236144850d00e60206131816b04b6383a031c28900c609a203cc3431196235446683f90119018e2e8802300c603ec2858289001e098c20b85750ade15cc1058b95010201cc25482dd010e0b52039c085061601cc6c2406380460a2407d826304b6018c110807900ea087c03f406384c615cc2ba800f0b260cbc031850d010e0b3403481c2810f04a408b83e280d3164c28e8b39010e019e08d83dc80c70cbc02f4023801e372c5cb8289001e018c03382d100460e3c134811702520f84131406780c602e4048824300d1018e144826901220a24122807f03da008c0488243048e091403f80bd0ba2033c144800f057a0b240c985230aae030c185855b00ce0f641ea80fb01e201c4258817f02d6018a011c0910ba2148c061830b0ab6008a04ec049083902465cb85d10a460c2c14482d504d2148c09480c31ad22e6c1a48d5a80e308a43b5406780e2019c1a68347174d023646a88d111a612fc30340878b26042c1f3407180ce36141a48bb8801f29240074069972e0aea033cd83176a0d2c6c7400f8ba2003a022c575074203cc1334029859e0b54022822f043d003e01b800f0a3600a2031c07300d1003e5cb8029057a0a247048e3d04b603ec00780630a3a021407180dd1c1e05ac30b851f00ee0c2c5f6807301be01a2031c029001e1474286400f9c7a0a2c0948b97051201641048e0904b62e5c71e812f1cba0a240808b9b018a340466c800f03fa043a020c023018500a6144804100c60a24014806701e203ec5cb82630ade096c01d8071036a0a24131825b00ce03ec5cb8bdd0442148c2b7803b0aea038c0bf805f065a07b4118818d08e501c629180c30aea0af43dd82d505a2091c707833d012205ac292830b00e6008c6d8814b00d205fc239853100e2246447f88011246238c481848b073501a66598c91180210e45d44067851209942b7803b00d206a40dc842500cd01a6144808705a1)))) (q (q (ReplayFast.packedGroup 6 0x1d4203bc0710066257401cc52101c100260198009158e007c3b98067093601ac018c4e70189002600f80090062072c27484e711ad00c600f80331472002417984e707f2019c0f140098012007c0198071006228bc4cc80770072236203bc3fd006626646ce869d0c6a1a4430d86930c461614070850f0a36028454140318062007c24d806a80630024033829900ed002600f80e1011a01c400480310a422502018c033011a27ec24d81cb09ce01aa004c01f011a166410180670066002456389e309ce078a00fc031027e007c019808d13f602340208a08803f023400f803101c201c42908942806300c409fc03301c21484023802e81430a646ca8207060a06fa018c01f006600c4274813f0142236c23d869300ce15e40a1413f89c213a40338579027e0104563849f0d26050e14c8668827f239c03380e10b320bd414c81d90a360d52020c58304a60fbc7194031803e0a6403381cc803f038409f814302aa055c00f8059006227244d7804113b100c614c849b03d21614033803082af0384038802105ea14844b3401f82aa00cc24d8189003d0556155802e828700bc6e7813f01c202345108a090396133c2708a2500b228aa09fc08d006627ec01782ab0066019c09f8aa5063e1a4c14c8b56827f0a64070805900ce00cc127819d134901c603880c7856e00ca038c0710292038c09f80710412126c0f4814305da0554349866d06ae239406380230aa505562d0859d07d2376c0768190828717a4038413f80e22a740718b291222072411d813f006a2972023c1050832011a038c2b701c2146c0468155006601c414f8a21011a27ec27081cb141101c6270806700e207246fb8911028623920aac08d00ce082449484e9039200cc038829f1b3628740e589f682a30adc01740fd81fa2c02092c1250ca5053628d850c829703b4524800282930ad4017414791ae29d411d86b6828b19cc45041438af2014204cc4d9013104fe27182f10d0904f62098bac818b0fec0f14097818a025a09dc26b006504e6220815c826f03b417f41358842121a097c28d099904ae28d8084825303b4019411585660452083c095020d049e14688c8824b0bcc1a8411d806a004208dcb970119044e0148a76821f28b459581a1112d00662bd86a90032195430f410b809a118a083c1d31a01030e04a8d00813314cc11f855080cf044c04c80c303f6019c08381f904720ec429282108187019c08782110a4a042a033c1070a960264104810f04d6019c00182b3022608f415381f903f6030c1258115851a34e2089c0670965043e28f8210820f043c083410b95ae111c59040679492019a04cc10b0131043e0768066821714b41084107935e111c4e4410196a215da07dc42708c103be00782b2806f03fc077803681e70a3409c40d98b1a0362078c58d007713e401d40ef8aea375a073c29f08ed0396194805e81c7146c07680e0808f390c1de83c30746011a070c08d000502b61cb80ac81bf072445c40db89760e4205bc0b7014a094205dc0bb1c39036627a85a88163135c05840c78af62e2a061cad9088e2c8a060c423001d02462bd844d012102c63528661016102e655582f515c101d603a861c816b2cac2248aaa815b15ec10040a1871605ca04cc979088e259a019c033011b292401740738b7e0b4200fc01f154900be008802f0067147c001402f893600bc03981e8805f0044007802f0ac616140c886af01b226bc2dd85190b421a4c3278099076500be2e8801100f21674349802f011a16c4019402f98aa00bc04dce0908d638f2019c57b00662e64327886710f6189c04cc0eb1c79023601884c110ce0ccc56340738a4a004200fcb1f03962b52005c2f30015005e28d81e88023008c04682b70a42166400b801f0021005e014801700e5023615b8002802f0adc00b4089892a089200bc0170532005c01180a0802f005c3c18023000616640444017802e114401180030b321b64044c5210021005e00b84e9010e0bb417a819d135e00c40c880ff01b5005e472801709c2008c001851b1251005e00b84511005021e2bc80c70ac2303203bc3fd0bad016e295828e80b313ec02d402380b200a4011852703d1008e52485d1004500ce5cc88828047021c046807908fe2e5c71e80eb0066008c4d28a9d0112215a011c07703960bd40118519122202d43498bcc811b01e423f8b970052273c4448b19159e02262c283f906b9021e2938058806700cc2c289ae80f316ec007407180e200c202ccb9700b101de0e581bb0b0a272203ac2f505e2291a034c32b080a151202cc07f0b3238f407b801080a3112472440298a5600a2024c1a1131500ce19d886711ea2b7c14e8bd4805300a407688c905120262014c2b700521664294801080170fec00540298a3a01fc0014011802200cc0288059005201a402640298092016403980290ba20cea014c0310ac2161401481c9127501ce0de814d00a5016600784bf1236200c47288bb08a2161401884cb03120134270805b12510146001805100d202b41b2805880d3132c0c484f309d213bc035805b1675016601885610b0a26944c5882b139e097c49d405180060d942bc88a9118e246c40188e5117611442c282a70062398c265818909ce24a402d806a8067004404c800f1c1238f4144840d0aea15bc12d852300660c9c1f1811700b1) (q (ReplayFast.packedGroup 6 0x148c06b807501260102003c0f106da001a08cc2890005026607f80a30509024e07680b6805f024c04c823f005d04560188010822700241de410f986610a462d410d80a6115402c400d89d60032085c3f10019041e1fb800c81fb138c00640f3884e37a2003c437000d03c621d800681cf10f400340e385320c1201dc43f027200ea070c2b7016d00b607180e10066111401640e38066113c01f40e180a6112c01940df9a8232042148d44819f014c03a80cf006500b634680068007000c01640d780062cf2012c003004900c60018030818f000c07e40c58006043a060c003168502f600180de8173000c05c40b5800602d203dc00300f5020600180808057000c015406580060192055c003015502ee0018614816f000c51d40b1800624f2051c0030fdd028600189ba8133000c4fc409380062aa2048c0031359023e001892a80eb000c516407180062d2a034c003155501660018b0080a7000c595404d8006276a01fc00315c100e600189388067000c44b402f8006238a014c00311e5008e0018adc802f000c5a440118006260a004c39f000d000e01480330012000c59886250d22186c01c80ed139e074c2c480c30512060a001c017002200a400482b70006008c01f8575005e0434034814f0232232201fc6b5007100be014802f002e002415b80030046107c09b4039802e0042011c029005e005c00482b7000600e41958023002200d435a806700be1e9c26580528073005c0148009056e000c08e802900120adc2cc805900ce130c00b8023005e00a400487a70bd5005e28f8016805f148400bc029002e00e40a5802e807300e40a58009037a0024026803f056e014a01fc14b00120dc201cc14b0a5a0042019c0090052246a004c2b700720022005c435000d002601f800900e200cc005400980ea11b415b800880eb05444bc812900170544005803f81da0542005c49b0016107c0d880f7007e04da017c06b002100b61358107168500060168000804b02440478a2d01ee03b40ba89db028202f200bc2b70052002e2cc800d001e000c01784e70012002c012850d0066005c18580751aba06c407b8177196603a45d48ce50d6a096c1398d770ef20afc0fb8e0f1a9101d603a800c8017000c004802f001629840068003001e28241fd809309ce00cc0dd89fa812716144c5400b801a000c273800f000e005c50483fb0016195434d8e651315005e001802f020a000c004802f082a09842d540038126003c00185990256028404c8017020a373c0d7819107d216743498623060e273a04cc0a1001e1664001812b0132273a050c00f1445024e0078a23001e000c2cc812b139e024c04cc1830b0a167434e863512fa17c448d40938532003c2cc80030256005c07b89cf03062b14159819b1caa0c2c5678599001a2a84177814d1aed005e00b89ce8123066c0eb408785e60032035c0ff0c79005e135802f144609ac00180170b0a09ac017859d0d3a18d403580d703060b02035c26b005e000c48d823f0a362cea02cc2c50125013e096813101d2071a020c57b01cd003646b800d0a4e29d40078041047e27aa020c00d0a56003c15b83410082149c53a8a6709ca15ec296805914720a642bb804f088611342888007027a291a02cc00f13d5003602c800f13d6255c28d8a7111ae01ac5338041001a03c45354059801e0162035c00f0a4601661258147056e003c02083410229013e51c805114b901060898a77056e01aa01dc455046a028c0a98bb2806324ac0e48b3c804b0adc28d80e0804315ec2be89a8800f0084588804f120a270c0108b11000e2954146854d014100860148b090042046c50c402180522c242cc800714aa008455d80350291001e0128b09000e0ce40078a1900422aec01882b5138500c60128b09120a001c58884f300621684349866d067209ac2c2813b001200bc54981bb0f822aec0218970804b001c0148b10800f001c2c6803b0672003c0208b0f120a13c420d8abb000e28640128b0909ea01644e182871ad90166020841b1576241411f84210afa019c347404180620a346b44007800e2c245858905006201044e18181095a16440338ae31576161c190812503a901064828b0b03a609ac0254007800e148c5874007920a2c2c0038b050842060414589c314320264020400796160164236854b1616241401883391b96103c50c823f1a9a02dc05d8467074e270c0038dd480b32b8c05880418a3a2c32018c03116220fec1fa8abb004e2b8a018c03715760fdc1f68b0501e62b8a012c9050042049c0484021804a021c58880c715260bd4020803100422b8c52a8b0b00b22c34163810a8123021c43d82a102a22c440788b0b09a602442928a9280970a3406140258756009402580c71621012e1d5804b033e019a043c3ab01822c44043804b02520092043c0c11622021c0638a92810f2c3c0608b1109c20bd414c808681832c3c48284e5018a2c3411f80c1007a14b44b840c58a3e03065878905047e0f5c2bd804f0d1e270a050c1071615006614e8018811b1084097407d840a01de12d8266803f0304145400981c21484038808d005e007c00489451266254c2c284e70b3a1a642e380e312ee155411f8144801301dc038802f0012007c03e8dcf032101f601789570892139c17883fd0b3a1a4c34d86470cce0de450f807d0336) (ReplayFast.packedGroup 5 0xe2005c0030002005415b8105005202d401780d70af6010402640018002000c20a847c8003005400b800300320adc15985270002009c014800b00360e8403686a11916105407f80dd183e2fec0ad803280372bac0014017802e000c00d8030802f00a400a8019005e035c2bd800100ca02ac0168da6802b035c2bd80150032005c01480ce802f14b400a8019005600b4001806b01ae03fc06582ed0a3e005c2928022802b005400180250a3e00f400481030c220be4643810501e900f60148003004e043407d8019020a0adc03e82b3016234d2012c05b0005006e07c81b10b561974021806d1c49002e0058011000600940828c8700ee0114187801900520adc1598527010a14346bf401584de000a005c003004a04141048c87007a0324000c00310ca009c1378105190e0054099867f02ee025c052835f01162a6c000861101e6006c107800a807b000c03580468073006400180d70af600e40674025804a149c018c02f003202040168003006200e615a80b68063006406b857b0176369a017c01900e900960128033002201a408a801900ea035c2bd82190472023a012c025005200bc0088019000601ac06b807500e203f42fa402f804a0044012851b002e035c24580190056000c035802d011e003404e4025804a000c03585270a1900a600c80e0804b0c5c01280c100060adc02f8372804b000c035802700f5008e04286328017002400540198ba2000e0478003004a1364060802309ca035c00c8029005d0096014808f007e15f40018019002208ec0518023001e00940188529013e01a41c680790066014c1518050806300a4026808f0232008a012c01901ae023c001801104760a6c01e80170032045406b80250a3e02e46da402f801e01fc04f8e08804b00940164019811e000c29580d709ca14b401f80690172113401f80230512292400c8032804b2924011400380e200940478023001e149c5cb807f04c6148c06b8255005e031c00180310135000e060800309a602440508039017a02b2018c4fb01c900be011800f081a149c5cb807f1c7a382404d832700ae044408b807280532e5c01140258512008e0188071007e008c01980750542058c31782b7016e18b4047402381da01d402680250126019c14c80b7006203dc32e814102d2188c31782c1005e113401180e30051024e15980b70062024c07b80410a5609da020c2990b9a17541714025856602dc0188041004a024e055824b020101060338123006202ac008827b0a3e005a018c527006100160608005011d00c62928041011e00440198069007e15f403a82390a4600c410c4041811e01a4008803f089a))) (q (ReplayFast.packedGroup 4 0x4093805d000239d400080d1000e04d41af40078002001c0688037056e003c15984850012018c6aa4009856e003c159846f0212041c6b440078002034405f80a5014e001c01b85a3025a10841af800904ca04b415b812101d2003c15985751bf21dac005811f002201842388385100634046418ca718a607440374011856e20aa005c00f056e013c2c5400980020d7c15b81210b460fa406980d101d2003c05480a5056600746d882e9066a0d4c19880db0aea37e427a84f905ae039c00580210012018c08480af0076162a005c2b7001e0acc030863b070610a45e18d010506043c605801318cd001e00382688013047c06f87f3103608fc4144007800204b420540058306134c3bc4003851a000600180990022014c00580330032020401680d70006009c02c80010af61a8c32c8b7500120efc0018019001600cc0088053004e016401680d70af60204351865916ea1aa42fd80c5000200140b280eb0832044a002c02f002a035c00580330022014c0168019010215ec001802700b21a8c32c8b7500120bb400082f70602031417180b70d1619c40518141000e02240024011801600cc00c8081005a035c00a8069000200bc2bd800303ca066c35482e30bf6005c00881150106085c1488166802f149c018800b800600d4000c00b0002) (q (ReplayFast.packedGroup 3 0x148c3bc800700c6000c29581df0a060024211824b015e02541f58d01019a35c2004c0d90001001600080370306001408480871ab61de40c18005001a04240438009015e001c031810b00ce1ebc329867106ae05bc296830a80130004002800700c6009c0848107081e35a2002c00103061de40038005099613f428281ab001202bc01380670186074c2bd898b13b2002c14c8e488017262c11f89d8801300040038063006e04241f58423000a13f40d585050ef2232466d804b0b16079c0e980491a7a0354656400580021da4057800700c6001401b842302120fac6b84005800200142a681aa800f023400040038006) (ReplayFast.packedGroup 1 0x828d1be2000400180ef01660aca001cd550002007c15b8001000a03640028523000614ac12540038ef2000c04a80548007000401b8109000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20121 : (runProg 6 (evenMask 217) (s20121,get4 s20121 0) p20121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h40 h63 h64 h76 h82 h84 h90 h93 h94 h104 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s20121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4919 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z5611,Z1046,Z1046⟩,⟨Z2270,Z7014,Z2270,Z2270⟩,Z3471⟩,⟨⟨Z263,Z5039,Z263,Z263⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5713,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7344,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3826⟩,⟨⟨(R u90 Z483 90),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1753,(R (R Z5816 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2704,(R (R (R Z7592 u28 28) u40 40) u104 104),Z2704,Z2704⟩,(R Z4182 u84 84)⟩,⟨⟨(R u7 Z719 7),Z5310,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1990 7),Z6806,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R (R Z7798 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4546⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4957,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2287 76),(R (R Z7140 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3589⟩,⟨⟨(R u71 Z318 71),(R Z5066 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 Z1516 62),(R (R Z5742 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2584,(R (R Z7418 u40 40) u104 104),Z2584,Z2584⟩,Z3868⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1773,Z5847,Z1773,Z1773⟩,⟨(R u126 (R u118 Z2807 118) 126),(R (R Z7625 u40 40) u104 104),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,Z4324⟩,⟨⟨Z774,Z5458,Z774,Z774⟩,⟨(R u121 Z2117 121),Z6849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3097 u28 28) u64 64),Z4600⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4992,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,Z5666,Z1205,Z1205⟩,⟨(R u62 Z2354 62),(R Z7217 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3653⟩,⟨⟨(R u7 Z335 7),(R Z5118 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5770,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2661,(R Z7494 u82 82),Z2661,Z2661⟩,Z4080⟩,⟨⟨Z599,Z5237,Z599,Z599⟩,⟨Z1826,(R (R Z5867 u63 63) u127 127),Z1826,Z1826⟩,⟨(R Z2873 u127 127),Z7699,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4421⟩,⟨⟨(R u65 Z851 65),Z5482,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6896 u40 40) u104 104),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3324,Z4660⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5017,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1277 121),Z5694,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2448 u127 127),(R (R Z7273 u40 40) u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3756⟩,⟨⟨(R u65 Z424 65),(R Z5145 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,(R Z7532 u82 82),Z2677,Z2677⟩,(R Z4138 u84 84)⟩,⟨⟨Z663,Z5270,Z663,Z663⟩,⟨(R Z1869 u104 104),Z6766,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2939 57),(R Z7751 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R Z967 u84 84),Z5589,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2238,(R Z6961 u28 28),Z2238,Z2238⟩,Z3384,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4925,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R Z5616 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u76 Z2275 76),(R (R Z7048 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3498⟩,⟨⟨Z270,(R (R Z5046 u63 63) u127 127),Z270,Z270⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5717,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u57 Z2509 57),(R Z7359 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩,⟨⟨Z493,(R Z5173 u84 84),Z493,Z493⟩,⟨Z1758,(R (R Z5827 u63 63) u127 127),Z1758,Z1758⟩,⟨(R Z2715 u84 84),(R Z7596 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z4196⟩,⟨⟨(R u71 Z733 71),Z5433,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1997 7),Z6811,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R (R Z7825 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4963,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),Z5650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,(R (R Z7163 u40 40) u104 104),Z2310,Z2310⟩,Z3596⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1555 29),Z5750,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7446 u28 28),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3876⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1794,(R (R Z5851 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7639,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,Z4334⟩,⟨⟨(R u76 Z790 76),Z5467,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u121 Z2126 121),Z6861,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3119 u122 122) u128 128),Z4614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1229 u84 84),Z5673,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2362 62),(R Z7228 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3675⟩,⟨⟨(R u7 Z342 7),(R Z5127 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1640,Z5775,Z1640,Z1640⟩,⟨Z2665,(R Z7501 u82 82),Z2665,Z2665⟩,Z4092⟩,⟨⟨Z621,Z5242,Z621,Z621⟩,⟨Z1833,(R (R Z5871 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2877 u127 127),Z7710,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4428⟩,⟨⟨Z877,(R (R Z5493 u63 63) u127 127),Z877,Z877⟩,⟨Z2196,Z6919,Z2196,Z2196⟩,Z3337,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5021,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5700,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2452 u127 127),Z7298,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3763⟩,⟨⟨(R u65 Z431 65),(R Z5150 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),Z5799,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,(R (R (R Z7557 u40 40) u82 82) u104 104),Z2681,Z2681⟩,(R Z4148 u84 84)⟩,⟨⟨Z677,Z5278,Z677,Z677⟩,⟨Z1893,Z6776,Z1893,Z1893⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R (R Z7759 u28 28) u40 40) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4492⟩,⟨⟨Z973,Z5596,Z973,Z973⟩,⟨Z2242,(R Z6972 u28 28),Z2242,Z2242⟩,Z3418,(R (R Z4726 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4932,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R (R Z5624 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2279,(R Z7072 u28 28),Z2279,Z2279⟩,Z3505⟩,⟨⟨Z294,Z5052,Z294,Z294⟩,⟨(R u29 Z1461 29),Z5729,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u121 Z2541 121),Z7375,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1762,(R (R Z5837 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2735,Z7603,Z2735,Z2735⟩,Z4216⟩,⟨⟨(R u71 Z742 71),Z5446,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2022 71),(R (R Z6824 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R (R Z7845 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4982,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z5654,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2334,Z7175,Z2334,Z2334⟩,Z3616⟩,⟨⟨(R u71 Z327 71),(R Z5096 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1600 u93 93),Z5757,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2623,(R (R Z7463 u40 40) u104 104),Z2623,Z2623⟩,Z3881⟩,⟨⟨(R u76 Z590 76),Z5212,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1813,(R (R Z5856 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2825,(R Z7650 u28 28),Z2825,Z2825⟩,Z4348⟩,⟨⟨(R u76 Z797 76),Z5473,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2157,Z6868,Z2157,Z2157⟩,(R u62 Z3193 62),Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1233 u84 84),(R (R Z5679 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u62 Z2368 62),Z7244,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3710⟩,⟨⟨(R u71 Z365 71),(R Z5133 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5779,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2669,(R (R Z7512 u28 28) u82 82),Z2669,Z2669⟩,Z4112⟩,⟨⟨Z652,(R (R Z5246 u63 63) u127 127),Z652,Z652⟩,⟨Z1842,Z6497,Z1842,Z1842⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7734 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4434⟩,⟨⟨Z922,Z5500,Z922,Z922⟩,⟨Z2209,Z6928,Z2209,Z2209⟩,Z3352,Z4688⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5028 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5704 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7322 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3780⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5154 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1724,Z5804,Z1724,Z1724⟩,⟨Z2685,Z7576,Z2685,Z2685⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5291 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1924,(R Z6783 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z7764 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4508⟩,⟨⟨Z980,Z5601,Z980,Z980⟩,⟨Z2247,(R (R Z6987 u40 40) u104 104),Z2247,Z2247⟩,Z3427,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4936 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1102 u54 54),(R (R Z5631 u63 63) u127 127),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u76 Z2283 76),(R (R Z7102 u40 40) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3550⟩,⟨⟨Z298,(R Z5058 u84 84),Z298,Z298⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5734,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u121 Z2548 121),(R (R (R Z7406 u40 40) u82 82) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨(R u76 Z575 76),(R Z5181 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1767,(R (R Z5842 u63 63) u127 127),Z1767,Z1767⟩,⟨(R Z2771 u125 125),(R (R Z7613 u40 40) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4244⟩,⟨⟨(R u71 Z751 71),Z5454,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2089 57),Z6837,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3071,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4987,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R (R Z5662 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7197 u40 40) u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R u71 Z331 71),(R Z5100 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1604 u127 127),Z5765,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2637,(R (R Z7481 u40 40) u104 104),Z2637,Z2637⟩,Z4056⟩,⟨⟨(R u76 Z595 76),Z5220,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1818,Z5860,Z1818,Z1818⟩,⟨Z2852,(R Z7688 u28 28),Z2852,Z2852⟩,Z4362⟩,⟨⟨(R u76 Z803 76),Z5478,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2177,(R (R Z6876 u40 40) u104 104),Z2177,Z2177⟩,Z3319,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5689,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2408,(R Z7253 u28 28),Z2408,Z2408⟩,Z3733⟩,⟨⟨(R u1 Z392 1),(R Z5138 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),Z5784,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,(R (R (R (R Z7526 u28 28) u40 40) u82 82) u104 104),Z2673,Z2673⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z656,Z5258,Z656,Z656⟩,⟨(R Z1865 u104 104),(R (R Z6743 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2911,(R Z7738 u28 28),Z2911,Z2911⟩,Z4460⟩,⟨⟨Z938,(R (R Z5507 u63 63) u127 127),Z938,Z938⟩,⟨Z2223,(R Z6950 u82 82),Z2223,Z2223⟩,Z3372,Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5033,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1388,Z5708,Z1388,Z1388⟩,⟨(R (R Z2480 u40 40) u64 64),Z7330,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3789⟩,⟨⟨(R u76 Z479 76),(R Z5160 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1743,Z5812,Z1743,Z1743⟩,⟨Z2697,Z7584,Z2697,Z2697⟩,(R Z4172 u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z5297 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6795 u82 82),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7777 u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4532⟩,⟨⟨Z989,Z5606,Z989,Z989⟩,⟨Z2254,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2254,Z2254⟩,Z3445,(R Z4914 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1070 u93 93),Z5613,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u76 Z2272 76),(R (R Z7017 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3472⟩,⟨⟨Z267,(R (R Z5041 u63 63) u127 127),Z267,Z267⟩,⟨(R u90 Z1424 90),Z5714,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7353 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3827⟩,⟨⟨Z484,(R Z5170 u84 84),Z484,Z484⟩,⟨Z1754,Z5819,Z1754,Z1754⟩,⟨Z2706,(R Z7593 u28 28),Z2706,Z2706⟩,(R Z4184 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5312 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1992 7),Z6807,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R (R Z7808 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4958,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2288 76),Z7143,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3591⟩,⟨⟨(R u71 Z319 71),(R Z5068 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 Z1520 62),Z5743,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2586 u54 54),(R Z7424 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3873⟩,⟨⟨(R u76 Z582 76),(R Z5188 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1787,Z5848,Z1787,Z1787⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z7633 u28 28),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,Z4328⟩,⟨⟨(R Z779 u12 12),Z5461,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 Z2119 121),(R (R Z6851 u40 40) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3105,Z4602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4994,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1217,Z5668,Z1217,Z1217⟩,⟨(R u62 Z2356 62),Z7218,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3656⟩,⟨⟨(R u7 Z336 7),(R Z5120 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5771,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2662,(R Z7495 u82 82),Z2662,Z2662⟩,Z4082⟩,⟨⟨(R u29 Z602 29),Z5238,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1827,(R (R Z5868 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2874,Z7701,Z2874,Z2874⟩,Z4423⟩,⟨⟨(R u65 Z853 65),(R (R Z5487 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6901,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3326,Z4666⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5018,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5695,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2449,(R (R Z7283 u40 40) u104 104),Z2449,Z2449⟩,Z3759⟩,⟨⟨(R u65 Z427 65),(R Z5146 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1695 65),(R (R Z5795 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2678,(R (R (R Z7541 u40 40) u82 82) u104 104),Z2678,Z2678⟩,(R Z4140 u84 84)⟩,⟨⟨Z664,Z5273,Z664,Z664⟩,⟨Z1871,Z6771,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4472⟩,⟨⟨(R Z968 u84 84),Z5591,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2239,Z6962,Z2239,Z2239⟩,Z3385,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4927,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,Z5618,Z1077,Z1077⟩,⟨Z2276,(R Z7058 u28 28),Z2276,Z2276⟩,Z3500⟩,⟨⟨Z284,Z5047,Z284,Z284⟩,⟨(R u90 Z1433 90),Z5718,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2512 57),Z7363,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3833⟩,⟨⟨(R Z514 u12 12),(R Z5174 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1759,(R (R Z5831 u63 63) u127 127),Z1759,Z1759⟩,⟨(R Z2717 u84 84),Z7598,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z4201⟩,⟨⟨(R u71 Z736 71),(R (R Z5442 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2016 71),(R (R Z6813 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R (R Z7835 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4965 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2316 u61 61),(R (R Z7164 u40 40) u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3613⟩,⟨⟨(R u71 Z324 71),(R Z5092 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1558,(R (R Z5752 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2613,(R (R (R Z7448 u28 28) u40 40) u104 104),Z2613,Z2613⟩,Z3877⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1799,(R (R Z5852 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z7646 u28 28),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,Z4336⟩,⟨⟨(R u76 Z791 76),Z5470,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z2136,(R (R Z6864 u40 40) u104 104),Z2136,Z2136⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5003,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1230 u84 84),Z5674,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u62 Z2364 62),(R Z7238 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3677⟩,⟨⟨(R u71 Z361 71),(R Z5128 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1649,Z5776,Z1649,Z1649⟩,⟨Z2666,(R (R Z7502 u28 28) u82 82),Z2666,Z2666⟩,Z4096⟩,⟨⟨(R Z646 u93 93),Z5243,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1834,(R (R Z5872 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2878,(R (R Z7713 u40 40) u104 104),Z2878,Z2878⟩,Z4429⟩,⟨⟨(R Z885 u26 26),Z5495,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2198,Z6920,Z2198,Z2198⟩,Z3339,Z4674⟩⟩,⟨⟨⟨Z194,Z5022,Z194,Z194⟩,⟨Z1341,(R (R Z5701 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2453 u127 127),Z7303,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3775⟩,⟨⟨Z440,(R Z5151 u84 84),Z440,Z440⟩,⟨Z1706,Z5800,Z1706,Z1706⟩,⟨Z2682,(R (R (R Z7559 u40 40) u82 82) u104 104),Z2682,Z2682⟩,(R Z4150 u84 84)⟩,⟨⟨Z678,Z5282,Z678,Z678⟩,⟨Z1902,(R Z6779 u82 82),Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4496⟩,⟨⟨Z974,(R (R Z5597 u63 63) u127 127),Z974,Z974⟩,⟨Z2243,Z6973,Z2243,Z2243⟩,Z3422,(R (R Z4728 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4933,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,Z5625,Z1090,Z1090⟩,⟨Z2280,Z7073,Z2280,Z2280⟩,Z3519⟩,⟨⟨Z295,(R (R Z5053 u63 63) u127 127),Z295,Z295⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R Z5731 u63 63) u127 127),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z7378 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨(R u76 Z529 76),(R Z5178 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1763,Z5839,Z1763,Z1763⟩,⟨(R (R Z2740 u54 54) u61 61),Z7604,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4228⟩,⟨⟨(R u71 Z745 71),Z5447,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2023 71),Z6826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),(R (R Z7848 u40 40) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4580⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4983,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),Z5655,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,(R Z7178 u28 28),Z2336,Z2336⟩,Z3617⟩,⟨⟨(R u71 Z328 71),(R Z5097 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5758,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2632,Z7466,Z2632,Z2632⟩,(R Z3903 u84 84)⟩,⟨⟨(R u76 Z591 76),Z5215,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1814,Z5857,Z1814,Z1814⟩,⟨Z2826,Z7654,Z2826,Z2826⟩,Z4352⟩,⟨⟨Z800,Z5474,Z800,Z800⟩,⟨Z2159,(R (R Z6869 u40 40) u104 104),Z2159,Z2159⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1234 u84 84),Z5681,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2401,(R Z7248 u28 28),Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u71 Z366 71),(R Z5135 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5780,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2670,(R (R (R Z7517 u40 40) u82 82) u104 104),Z2670,Z2670⟩,Z4114⟩,⟨⟨Z653,Z5251,Z653,Z653⟩,⟨Z1846,(R (R (R Z6549 u28 28) u40 40) u104 104),Z1846,Z1846⟩,⟨(R (R Z2903 u40 40) u64 64),(R Z7735 u28 28),(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩,Z4440⟩,⟨⟨Z926,(R (R Z5502 u63 63) u127 127),Z926,Z926⟩,⟨Z2210,(R Z6936 u28 28),Z2210,Z2210⟩,Z3353,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5029,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1368,Z5705,Z1368,Z1368⟩,⟨(R Z2477 u64 64),Z7323,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3782⟩,⟨⟨(R u76 Z470 76),(R Z5155 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1726,Z5805,Z1726,Z1726⟩,⟨Z2686,Z7577,Z2686,Z2686⟩,(R Z4166 u84 84)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5292,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1931,Z6786,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z7767 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z982,Z5602,Z982,Z982⟩,⟨Z2248,Z6988,Z2248,Z2248⟩,Z3428,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4953,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5632,Z1105,Z1105⟩,⟨(R u76 Z2284 76),(R (R Z7123 u40 40) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3572⟩,⟨⟨(R u7 Z314 7),(R Z5060 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5735,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2560,Z7412,Z2560,Z2560⟩,Z3863⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1768,Z5843,Z1768,Z1768⟩,⟨(R u126 (R u118 Z2800 118) 126),(R (R Z7618 u40 40) u104 104),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩,Z4248⟩,⟨⟨Z758,Z5455,Z758,Z758⟩,⟨(R u57 Z2095 57),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3092 u64 64),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4989,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,Z5663,Z1195,Z1195⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7204 u82 82),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5767 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2645,(R Z7489 u82 82),Z2645,Z2645⟩,Z4062⟩,⟨⟨(R u76 Z596 76),(R (R Z5221 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1820,(R (R Z5861 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2857,(R (R (R Z7692 u28 28) u40 40) u104 104),Z2857,Z2857⟩,Z4364⟩,⟨⟨Z808,Z5479,Z808,Z808⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6877 u40 40) u104 104),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3320,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5013,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5691,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2428,(R Z7254 u28 28),Z2428,Z2428⟩,Z3735⟩,⟨⟨(R u1 Z398 1),(R Z5139 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R (R Z5785 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,(R (R Z7527 u28 28) u82 82),Z2674,Z2674⟩,(R Z4122 u84 84)⟩,⟨⟨Z657,Z5261,Z657,Z657⟩,⟨(R Z1866 u104 104),Z6753,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u118 Z2917 118),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u118 Z2917 118),(R u118 Z2917 118)⟩,Z4462⟩,⟨⟨Z940,(R (R Z5508 u63 63) u127 127),Z940,Z940⟩,⟨Z2226,(R (R (R Z6954 u40 40) u82 82) u104 104),Z2226,Z2226⟩,Z3373,Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5035 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1391,Z5710,Z1391,Z1391⟩,⟨Z2487,Z7332,Z2487,Z2487⟩,Z3801⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5161 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1746,(R (R Z5813 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2698,Z7586,Z2698,Z2698⟩,(R Z4176 u84 84)⟩,⟨⟨(R u7 Z710 7),Z5299,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1957,(R (R Z6796 u28 28) u82 82),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7787 u40 40) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4540⟩,⟨⟨(R u29 Z1032 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2256,Z7002,Z2256,Z2256⟩,Z3456,(R Z4916 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4922,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u93 93),Z5614,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2273,(R (R Z7028 u40 40) u104 104),Z2273,Z2273⟩,Z3489⟩,⟨⟨Z268,Z5043,Z268,Z268⟩,⟨(R u76 Z1426 76),Z5715,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R (R Z7357 u28 28) u40 40) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3828⟩,⟨⟨(R u90 Z485 90),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1755,(R (R Z5822 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2709,(R Z7594 u28 28),Z2709,Z2709⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z722 7),Z5431,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1995 7),(R Z6808 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R (R Z7810 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4959,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2289,(R (R Z7147 u40 40) u104 104),Z2289,Z2289⟩,Z3593⟩,⟨⟨(R u71 Z320 71),(R Z5070 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,(R (R Z5746 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u118 Z2587 118),(R (R Z7439 u40 40) u104 104),(R u118 Z2587 118),(R u118 Z2587 118)⟩,Z3874⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1791,(R (R Z5849 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7634,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,Z4330⟩,⟨⟨(R Z780 u12 12),(R (R Z5463 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z2121 121),Z6854,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3117,Z4608⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4996,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1223,Z5670,Z1223,Z1223⟩,⟨(R u62 Z2358 62),(R (R Z7222 u40 40) u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3661⟩,⟨⟨(R u7 Z339 7),(R Z5125 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5772,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2663,(R (R (R Z7496 u40 40) u82 82) u104 104),Z2663,Z2663⟩,Z4084⟩,⟨⟨(R u29 Z605 29),Z5240,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1828,Z5869,Z1828,Z1828⟩,⟨(R Z2875 u127 127),Z7702,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4425⟩,⟨⟨(R u65 Z854 65),Z5488,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2189,(R Z6907 u28 28),Z2189,Z2189⟩,Z3333,Z4668⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5019,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5696,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2450 u127 127),(R (R Z7285 u40 40) u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3760⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1698 65),Z5796,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,(R Z7544 u82 82),Z2679,Z2679⟩,(R Z4144 u84 84)⟩,⟨⟨Z675,Z5274,Z675,Z675⟩,⟨Z1874,Z6773,Z1874,Z1874⟩,⟨(R u57 Z2941 57),(R Z7756 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4476⟩,⟨⟨Z969,Z5592,Z969,Z969⟩,⟨Z2240,(R (R Z6966 u40 40) u104 104),Z2240,Z2240⟩,Z3386,(R (R Z4720 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4928,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,Z5619,Z1079,Z1079⟩,⟨(R u76 Z2277 76),Z7059,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3501⟩,⟨⟨Z290,Z5048,Z290,Z290⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5719,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u57 Z2518 57),Z7364,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩,⟨⟨(R Z515 u12 12),(R Z5175 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1760,(R (R Z5834 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2718 u84 84),Z7599,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z4203⟩,⟨⟨(R u71 Z739 71),Z5443,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2018 71),Z6816,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R (R Z7836 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4980,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2318 u61 61),(R (R Z7165 u40 40) u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3614⟩,⟨⟨(R u71 Z325 71),(R Z5093 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u29 Z1564 29),Z5754,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2619,(R Z7449 u28 28),Z2619,Z2619⟩,Z3878⟩,⟨⟨(R u76 Z587 76),Z5209,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1803,Z5854,Z1803,Z1803⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z7648 u28 28),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,Z4340⟩,⟨⟨(R u76 Z795 76),Z5471,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z2141,Z6865,Z2141,Z2141⟩,(R Z3121 u122 122),(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z5005,Z88,Z88⟩,⟨(R Z1231 u84 84),Z5676,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u62 Z2365 62),Z7241,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3707⟩,⟨⟨(R u71 Z362 71),(R Z5131 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1653 u94 94),Z5777,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2667,(R Z7505 u82 82),Z2667,Z2667⟩,Z4102⟩,⟨⟨(R Z649 u93 93),Z5244,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1838,Z6049,Z1838,Z1838⟩,⟨Z2885,(R (R Z7723 u40 40) u104 104),Z2885,Z2885⟩,Z4431⟩,⟨⟨Z887,Z5496,Z887,Z887⟩,⟨Z2204,(R Z6922 u28 28),Z2204,Z2204⟩,Z3341,Z4682⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5023,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,Z5702,Z1358,Z1358⟩,⟨Z2454,(R (R Z7310 u28 28) u82 82),Z2454,Z2454⟩,Z3776⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5152 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1712,(R (R Z5801 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2683,(R Z7568 u28 28),Z2683,Z2683⟩,(R Z4154 u84 84)⟩,⟨⟨Z689,(R (R Z5284 u63 63) u127 127),Z689,Z689⟩,⟨Z1920,Z6780,Z1920,Z1920⟩,⟨(R u121 Z2956 121),(R (R (R Z7761 u28 28) u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4500⟩,⟨⟨Z976,Z5598,Z976,Z976⟩,⟨Z2244,(R (R Z6977 u40 40) u104 104),Z2244,Z2244⟩,Z3424,(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4934,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1098 u54 54),Z5626,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u76 Z2281 76),(R (R Z7077 u40 40) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3531⟩,⟨⟨Z296,(R (R Z5055 u63 63) u127 127),Z296,Z296⟩,⟨(R (R u29 Z1470 29) u61 61),Z5732,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u121 Z2544 121),(R Z7398 u82 82),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3860⟩,⟨⟨Z545,(R Z5179 u84 84),Z545,Z545⟩,⟨Z1764,Z5840,Z1764,Z1764⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7607 u40 40) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4234⟩,⟨⟨(R u71 Z746 71),Z5448,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2083,(R Z6829 u28 28),Z2083,Z2083⟩,(R u121 Z3059 121),Z4582⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4984,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),Z5656,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7189,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R u71 Z329 71),(R Z5098 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5759,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2634,(R (R Z7469 u40 40) u104 104),Z2634,Z2634⟩,Z3923⟩,⟨⟨(R u76 Z593 76),Z5216,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1816,Z5858,Z1816,Z1816⟩,⟨Z2828,Z7657,Z2828,Z2828⟩,Z4356⟩,⟨⟨(R u76 Z801 76),Z5475,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z2161,(R (R Z6874 u40 40) u104 104),Z2161,Z2161⟩,Z3317,Z4640⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R (R Z5686 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2402,(R Z7251 u28 28),Z2402,Z2402⟩,Z3713⟩,⟨⟨(R u71 Z368 71),(R Z5136 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5782 u63 63) u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2671,(R Z7518 u82 82),Z2671,Z2671⟩,Z4116⟩,⟨⟨Z654,Z5256,Z654,Z654⟩,⟨Z1854,Z6715,Z1854,Z1854⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z7736 u28 28) u40 40) u104 104),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,Z4448⟩,⟨⟨Z928,Z5503,Z928,Z928⟩,⟨Z2217,Z6937,Z2217,Z2217⟩,Z3355,Z4696⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5030,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1378,(R (R Z5706 u63 63) u127 127),Z1378,Z1378⟩,⟨(R (R Z2478 u40 40) u64 64),Z7325,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3783⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1729,Z5808,Z1729,Z1729⟩,⟨Z2694,(R Z7578 u28 28),Z2694,Z2694⟩,(R Z4168 u84 84)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5294,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R Z6788 u40 40) u104 104),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7768 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4516⟩,⟨⟨Z983,Z5604,Z983,Z983⟩,⟨Z2250,(R Z6992 u28 28),Z2250,Z2250⟩,Z3430,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4954,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1118 118),Z5635,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2285,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2285,Z2285⟩,Z3575⟩,⟨⟨(R u7 Z316 7),(R Z5063 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5737 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2581 u54 54),(R Z7413 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3864⟩,⟨⟨(R u76 Z578 76),(R Z5184 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1770,Z5844,Z1770,Z1770⟩,⟨(R u126 (R u118 Z2803 118) 126),(R (R Z7623 u40 40) u104 104),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z761,Z5456,Z761,Z761⟩,⟨(R u121 Z2112 121),(R Z6844 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3093 u28 28) u64 64),Z4590⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4990 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,Z5664,Z1197,Z1197⟩,⟨(R Z2347 u125 125),(R Z7208 u82 82),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩,⟨⟨(R u71 Z333 71),(R Z5116 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1606,Z5768,Z1606,Z1606⟩,⟨Z2649,(R Z7490 u82 82),Z2649,Z2649⟩,Z4064⟩,⟨⟨(R u76 Z597 76),Z5235,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1821,(R (R Z5862 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2858,(R Z7693 u28 28),Z2858,Z2858⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5480 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6891 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3321,Z4652⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5014,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5692 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2432,Z7258,Z2432,Z2432⟩,Z3738⟩,⟨⟨(R u65 Z415 65),(R Z5141 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),Z5786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,(R (R Z7529 u28 28) u82 82),Z2675,Z2675⟩,(R Z4124 u84 84)⟩,⟨⟨Z658,(R (R Z5267 u63 63) u127 127),Z658,Z658⟩,⟨(R Z1867 u104 104),Z6757,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7746 u28 28),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,Z4464⟩,⟨⟨(R Z964 u84 84),Z5587,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2236,(R Z6955 u82 82),Z2236,Z2236⟩,Z3375,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5036,Z247,Z247⟩,⟨Z1392,Z5711,Z1392,Z1392⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7333 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3806⟩,⟨⟨(R u76 Z481 76),(R Z5162 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1749,Z5814,Z1749,Z1749⟩,⟨Z2700,(R Z7590 u28 28),Z2700,Z2700⟩,(R Z4178 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5302 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u118 Z1969 118),(R (R (R Z6801 u40 40) u82 82) u104 104),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7788 u40 40) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4542⟩,⟨⟨(R u29 Z1038 29),Z5608,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2259,Z7007,Z2259,Z2259⟩,Z3458,(R Z4917 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4924,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1075 u93 93),Z5615,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2274,(R (R Z7029 u40 40) u104 104),Z2274,Z2274⟩,Z3495⟩,⟨⟨Z269,Z5044,Z269,Z269⟩,⟨(R u76 Z1430 76),(R (R Z5716 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7358 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3829⟩,⟨⟨(R u90 Z486 90),(R Z5172 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1756,Z5824,Z1756,Z1756⟩,⟨(R Z2714 u84 84),(R Z7595 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z723 7),Z5432,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1996 7),Z6809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R (R Z7823 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R (R Z7153 u40 40) u104 104),Z2295,Z2295⟩,Z3595⟩,⟨⟨(R u71 Z321 71),(R Z5071 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1554 29),(R (R Z5749 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u118 Z2598 118),(R Z7444 u28 28),(R u118 Z2598 118),(R u118 Z2598 118)⟩,Z3875⟩,⟨⟨(R u76 Z584 76),(R Z5190 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1793,Z5850,Z1793,Z1793⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7637,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,Z4332⟩,⟨⟨(R u76 Z785 76),Z5466,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u121 Z2123 121),(R (R Z6858 u40 40) u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3118 u122 122) u128 128),Z4610⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5001 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1228,(R (R Z5671 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u62 Z2360 62),Z7227,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3672⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1637,(R (R Z5773 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2664,(R Z7499 u82 82),Z2664,Z2664⟩,Z4086⟩,⟨⟨(R u29 Z609 29),Z5241,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1832,(R (R Z5870 u63 63) u127 127),Z1832,Z1832⟩,⟨(R Z2876 u127 127),(R (R Z7707 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4427⟩,⟨⟨(R u65 Z856 65),Z5491,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2194,(R (R Z6912 u40 40) u104 104),Z2194,Z2194⟩,Z3335,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5020 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5697 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2451 u127 127),(R Z7297 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3762⟩,⟨⟨(R u65 Z430 65),(R Z5148 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),Z5798,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R (R (R Z7547 u40 40) u82 82) u104 104),Z2680,Z2680⟩,(R Z4146 u84 84)⟩,⟨⟨Z676,(R (R Z5276 u63 63) u127 127),Z676,Z676⟩,⟨Z1879,(R (R Z6774 u40 40) u104 104),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z7757 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4488⟩,⟨⟨Z971,Z5595,Z971,Z971⟩,⟨Z2241,Z6971,Z2241,Z2241⟩,Z3413,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4931,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z5622,Z1082,Z1082⟩,⟨(R u76 Z2278 76),Z7064,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3503⟩,⟨⟨Z293,(R (R Z5050 u63 63) u127 127),Z293,Z293⟩,⟨(R u76 Z1439 76),Z5728,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2535 121),Z7368,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨(R Z518 u12 12),(R Z5176 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1761,(R (R Z5836 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2719,Z7601,Z2719,Z2719⟩,Z4204⟩,⟨⟨(R u71 Z740 71),Z5445,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2021 71),Z6823,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),(R (R Z7844 u40 40) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4576⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4981,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),Z5653,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2320 u61 61),(R (R Z7166 u40 40) u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3615⟩,⟨⟨(R u71 Z326 71),(R Z5095 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u29 Z1565 29),Z5755,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2620,(R (R Z7456 u40 40) u104 104),Z2620,Z2620⟩,Z3879⟩,⟨⟨(R u76 Z588 76),Z5211,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1805,Z5855,Z1805,Z1805⟩,⟨(R u118 Z2821 118),(R Z7649 u28 28),(R u118 Z2821 118),(R u118 Z2821 118)⟩,Z4344⟩,⟨⟨(R u76 Z796 76),(R (R Z5472 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z2147,Z6867,Z2147,Z2147⟩,(R (R Z3123 u122 122) u128 128),Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1232,Z5678,Z1232,Z1232⟩,⟨(R u62 Z2367 62),(R (R Z7243 u40 40) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3708⟩,⟨⟨(R u71 Z363 71),(R Z5132 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5778 u63 63) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2668,(R Z7508 u82 82),Z2668,Z2668⟩,Z4108⟩,⟨⟨(R Z651 u93 93),Z5245,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1839 u40 40),Z6245,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z7724 u40 40) u104 104),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,Z4432⟩,⟨⟨(R Z888 u26 26),(R (R Z5498 u63 63) u127 127),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2207,Z6923,Z2207,Z2207⟩,Z3351,Z4684⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5025,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u28 28),Z5703,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2461,(R Z7316 u82 82),Z2461,Z2461⟩,Z3778⟩,⟨⟨(R Z462 u12 12),(R Z5153 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1723,Z5803,Z1723,Z1723⟩,⟨Z2684,Z7569,Z2684,Z2684⟩,(R Z4160 u84 84)⟩,⟨⟨(R Z699 u94 94),Z5288,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1921,Z6782,Z1921,Z1921⟩,⟨(R u121 Z2957 121),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4504⟩,⟨⟨Z977,Z5599,Z977,Z977⟩,⟨Z2245,Z6978,Z2245,Z2245⟩,Z3425,(R (R Z4732 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4935,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1101 u54 54),Z5628,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2282,(R (R (R Z7090 u40 40) u82 82) u104 104),Z2282,Z2282⟩,Z3534⟩,⟨⟨Z297,(R (R Z5056 u63 63) u127 127),Z297,Z297⟩,⟨(R (R u29 Z1472 29) u61 61),Z5733,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7400 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨(R u76 Z573 76),(R Z5180 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),Z7610,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4242⟩,⟨⟨(R u71 Z748 71),(R (R Z5453 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z2086 57),(R (R Z6834 u40 40) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3060 121),Z4584⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4985,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z5661,Z1182,Z1182⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7192 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u71 Z330 71),(R Z5099 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5761,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2635,(R (R Z7479 u40 40) u104 104),Z2635,Z2635⟩,Z3939⟩,⟨⟨(R u76 Z594 76),Z5219,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1817,(R (R Z5859 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2829,(R (R Z7680 u40 40) u104 104),Z2829,Z2829⟩,Z4360⟩,⟨⟨(R u76 Z802 76),Z5476,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z2162,(R (R Z6875 u40 40) u104 104),Z2162,Z2162⟩,Z3318,Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5011 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5687,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2406,(R (R (R Z7252 u28 28) u40 40) u104 104),Z2406,Z2406⟩,Z3718⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,Z5783,Z1659,Z1659⟩,⟨Z2672,(R Z7520 u82 82),Z2672,Z2672⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z655,(R (R Z5257 u63 63) u127 127),Z655,Z655⟩,⟨Z1858,(R (R Z6726 u40 40) u104 104),Z1858,Z1858⟩,⟨(R u118 Z2908 118),(R Z7737 u28 28),(R u118 Z2908 118),(R u118 Z2908 118)⟩,Z4456⟩,⟨⟨Z935,(R (R Z5505 u63 63) u127 127),Z935,Z935⟩,⟨Z2220,(R (R Z6941 u40 40) u104 104),Z2220,Z2220⟩,Z3357,Z4700⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5032,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1379,(R (R Z5707 u63 63) u127 127),Z1379,Z1379⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z7327 u40 40) u104 104),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3784⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5158 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1740,Z5811,Z1740,Z1740⟩,⟨Z2695,(R (R Z7583 u40 40) u104 104),Z2695,Z2695⟩,(R Z4170 u84 84)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5295,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1949 u54 54),(R Z6793 u82 82),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7774,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4528⟩,⟨⟨Z986,Z5605,Z986,Z986⟩,⟨Z2253,(R Z6993 u28 28),Z2253,Z2253⟩,Z3443,(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4955,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5636,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u76 Z2286 76),Z7138,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3579⟩,⟨⟨(R u7 Z317 7),(R Z5064 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 Z1515 62),Z5740,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2582 u54 54),Z7416,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3866⟩,⟨⟨(R u76 Z579 76),(R Z5185 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1771,(R (R Z5846 u63 63) u127 127),Z1771,Z1771⟩,⟨(R u126 (R u118 Z2806 118) 126),(R (R Z7624 u40 40) u104 104),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,Z4320⟩,⟨⟨Z772,Z5457,Z772,Z772⟩,⟨(R u121 Z2115 121),(R Z6846 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3094 u28 28) u64 64),Z4594⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4991,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z5665,Z1200,Z1200⟩,⟨(R u62 Z2351 62),(R (R (R Z7210 u40 40) u82 82) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3651⟩,⟨⟨Z334,(R Z5117 u84 84),Z334,Z334⟩,⟨Z1614,Z5769,Z1614,Z1614⟩,⟨Z2660,(R (R Z7491 u28 28) u82 82),Z2660,Z2660⟩,Z4072⟩,⟨⟨(R u76 Z598 76),Z5236,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1822,Z5866,Z1822,Z1822⟩,⟨(R Z2872 u127 127),(R Z7695 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z5481,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2186 u122 122),Z6892,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3322,Z4656⟩⟩,⟨⟨⟨Z141,Z5015,Z141,Z141⟩,⟨(R u121 Z1276 121),Z5693,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2434,(R (R Z7267 u40 40) u104 104),Z2434,Z2434⟩,Z3739⟩,⟨⟨(R u65 Z418 65),(R Z5142 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2676,(R Z7531 u82 82),Z2676,Z2676⟩,(R Z4132 u84 84)⟩,⟨⟨Z660,Z5268,Z660,Z660⟩,⟨Z1868,(R (R Z6759 u40 40) u104 104),Z1868,Z1868⟩,⟨(R u57 Z2933 57),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R Z966 u84 84),Z5588,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2237,Z6960,Z2237,Z2237⟩,Z3382,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨Z261,Z5038,Z261,Z261⟩,⟨(R u90 Z1421 90),Z5712,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7339,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3823⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5163 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1752,(R (R Z5815 u63 63) u127 127),Z1752,Z1752⟩,⟨Z2703,(R Z7591 u28 28),Z2703,Z2703⟩,(R Z4180 u84 84)⟩,⟨⟨(R u7 Z716 7),Z5304,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6804 u82 82),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3018,(R (R Z7789 u40 40) u104 104),Z3018,Z3018⟩,Z4544⟩,⟨⟨(R u29 Z1041 29),Z5610,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z2269,(R (R Z7011 u40 40) u104 104),Z2269,Z2269⟩,Z3469,(R Z4918 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20121 ok20121)
