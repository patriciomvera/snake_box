import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201530392) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 12214730806) (lf 2617548835) (lf 2617548835)) (node (lf 51132458688525) (lf 130856380227694) (lf 51132458688525) (lf 51132458688525)) (lf 1007723)) (node (node (lf 112711552868493) (lf 8043735265026314502172) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 1053944575440011322) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12618104422856248672326) (lf 1044957170078826528) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359035)) (node (node (lf 86321931657363) (lf 1035920281325846568) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 1026937269984591944) (lf 1482805) (lf 1482805)) (lf 53332689952801) (lf 3473779)) (node (node (lf 85231410240267290920763402) (lf 12080185396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 1035944470581657684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7315742821) (lf 14228217940))) (node (node (node (lf 1335443) (lf 1053925883742339096) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 963870382258569270) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 972881982243979272) (lf 14027448523) (lf 14027448523)) (lf 16577847487)) (node (node (lf 1433739) (lf 85769423945756) (lf 1433739) (lf 1433739)) (node (lf 96768634470540) (lf 125358016593996) (lf 96768634470540) (lf 96768634470540)) (node (lf 9076770979996205891734) (lf 127557845696550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457357)) (node (node (lf 6641530511650192507012) (lf 819749697698054188) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691307031) (lf 125352379449416) (lf 3691307031) (lf 3691307031)) (lf 15772442819) (lf 3506557)) (node (node (lf 18143888236557) (lf 98964100153396) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 119854284406874) (lf 15235375299) (lf 15235375299)) (lf 131407411994831) (lf 9329115208))) (node (node (node (lf 1220741) (lf 810733702887145500) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 119859250413626) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 5903633724897170210836) (lf 62128917192781) (lf 62128917192781)) (lf 3162383)) (node (node (lf 5435957257) (lf 102265856147496) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 3318163)) (node (node (lf 6715326495144419672198) (lf 11543707692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691323417) (lf 963882477960216652) (lf 3691323417) (lf 3691323417)) (lf 13208400238163494748198) (lf 11275427880)) (node (node (lf 86321998758028) (lf 8634058110177997701172) (lf 86321998758028) (lf 86321998758028)) (node (lf 118211393151171) (lf 126451891175526) (lf 118211393151171) (lf 118211393151171)) (lf 974899) (lf 126453166309478))) (node (node (node (lf 756688309476966532) (lf 116558702215196) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 127554691580040) (lf 8634031091878768312378) (lf 127554691580040) (lf 127554691580040)) (node (lf 14698602707) (lf 1044957169407737878) (lf 14698602707) (lf 14698602707)) (lf 3178785)) (node (node (lf 10403094675) (lf 128654135607336) (lf 10403094675) (lf 10403094675)) (node (lf 97318457376912) (lf 128658162139236) (lf 97318457376912) (lf 97318457376912)) (lf 6241755165) (lf 3457383)) (node (node (lf 88520954929289) (lf 1053936877919010860) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 1053954471044661324) (lf 105015911211163) (lf 105015911211163)) (lf 15638249640) (lf 98965375615028)) (node (node (lf 12819095703) (lf 7822257256844736544822) (lf 12819095703) (lf 12819095703)) (node (lf 58829979639883) (lf 792724801734443046) (lf 58829979639883) (lf 58829979639883)) (lf 958549) (lf 8633886957998994522136)))) (node (node (node (node (lf 548899) (lf 83570937364504) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 7822338321638029361206) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285802504204) (lf 5903624711100845686792) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1007709)) (node (node (lf 112711552966797) (lf 8634031075386093895708) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 14362001480) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748167) (lf 127555160375332) (lf 119311441748167) (lf 119311441748167)) (lf 3522875)) (node (node (lf 117108525670547) (lf 98967589650476) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074901) (lf 117654187327560) (lf 4094074901) (lf 4094074901)) (lf 1585320401323032608) (lf 3408249)) (node (node (lf 102814874558611) (lf 119858847760436) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 1026938369496318038) (lf 12819292335) (lf 12819292335)) (lf 7584194637) (lf 14630871130))) (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 8634058111277509328950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 972858892767887372) (lf 13893198023) (lf 13893198023)) (lf 3195139)) (node (node (lf 1695879) (lf 85769960947740) (lf 1695879) (lf 1695879)) (node (lf 11812577420) (lf 13691191372) (lf 11812577420) (lf 11812577420)) (node (lf 14564376788) (lf 1044949476047454278) (lf 14564376788) (lf 14564376788)) (lf 3424597)) (node (node (lf 7822230220957683957892) (lf 8043618180232095678508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 128650377510984) (lf 105015642841239) (lf 105015642841239)) (lf 59930162520101) (lf 810731504870522904)) (node (node (lf 18143888187405) (lf 8633995059783214399540) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674957) (lf 1053962167626055770) (lf 15369674957) (lf 15369674957)) (lf 16040911055) (lf 1053954472319729740))) (node (node (node (lf 581639) (lf 7822239228152575868956) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 128655343566906) (lf 3288670247) (lf 3288670247)) (node (lf 14027440332) (lf 972874286467776532) (lf 14027440332) (lf 14027440332)) (lf 3227925)) (node (node (lf 11879456909) (lf 837761896110571560) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 14630518874) (lf 12819226791) (lf 12819226791)) (lf 122060489179290) (lf 3473761)) (node (node (lf 7896026205551422750854) (lf 94566053642284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120606761) (lf 8634058123372137234508) (lf 8120606761) (lf 8120606761)) (lf 131407143526599) (lf 11543863340)) (node (node (lf 4228128799) (lf 1053941275965521972) (lf 4228128799) (lf 4228128799)) (node (lf 963883583311200390) (lf 936825696159399948) (lf 963883583311200390) (lf 963883583311200390)) (lf 811059) (lf 6346382606463792283672))) (node (node (node (lf 352267) (lf 125354795368476) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 963872582355566650) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 7674701303260138422298) (lf 14698569875) (lf 14698569875)) (lf 3309861)) (node (node (lf 12013723795) (lf 918826690477129768) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 15435956326) (lf 3959857203) (lf 3959857203)) (lf 53332690034719) (lf 3457387)) (node (node (lf 119307817394325) (lf 1026915281094344748) (lf 119307817394325) (lf 119307817394325)) (node (lf 104466155389082) (lf 981901273442500692) (lf 104466155389082) (lf 104466155389082)) (lf 109412288176133265261609002) (lf 12214951990)) (node (node (lf 53328528793625) (lf 8412553067204515938358) (lf 53328528793625) (lf 53328528793625)) (node (lf 129206509478091) (lf 936845487368699952) (lf 129206509478091) (lf 129206509478091)) (lf 8121147479) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 8486457120597125791768) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 8412634131997808754742) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362968260748) (lf 7674539163777948139528) (lf 114362968260748) (lf 114362968260748)) (lf 14020074998952721350716)) (node (node (lf 7527046286980775231620) (lf 963856090218020892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 15435874376) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976631495) (lf 122060286967844) (lf 122609976631495) (lf 122609976631495)) (lf 3375433)) (node (node (lf 117108525703317) (lf 810742498443296812) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482930) (lf 117655797940296) (lf 1482930) (lf 1482930)) (lf 7181492323) (lf 3506553)) (node (node (lf 120409073868947) (lf 128654940913716) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630403) (lf 1026938370301657174) (lf 1630403) (lf 1630403)) (lf 7315497005) (lf 15436144742))) (node (node (node (lf 1409392645) (lf 6641602571436743295004) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 8486529194683838267446) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040714439) (lf 1044928581433901068) (lf 16040714439) (lf 16040714439)) (lf 3482023)) (node (node (lf 7600842271574581133446) (lf 774711502401011752) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 125358553464916) (lf 7449485359) (lf 7449485359)) (node (lf 14564360344) (lf 127557846040656) (lf 14564360344) (lf 14564360344)) (lf 3424599)) (node (node (lf 84022336846697872777953286) (lf 116559775957036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161190) (lf 954875277631717452) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15638241507) (lf 10201686040)) (node (node (lf 85837127663780156267462668) (lf 8486457135990288580660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125358554316994) (lf 126451891093600) (lf 125358554316994) (lf 125358554316994)) (lf 1657386792662171696) (lf 117657073287254))) (node (node (node (lf 1630343) (lf 8412535038512355262492) (lf 1630343) (lf 1630343)) (node (lf 3288670217) (lf 7822338323837052616762) (lf 3288670217) (lf 3288670217)) (node (lf 1728595) (lf 127557845549076) (lf 1728595) (lf 1728595)) (lf 3195163)) (node (node (lf 11879587985) (lf 11274879016) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 14630649946) (lf 62125695672361) (lf 62125695672361)) (lf 6241869909) (lf 3391845)) (node (node (lf 1677910025) (lf 8412634126500250615852) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1035940071327137868) (lf 1531963) (lf 1531963)) (lf 135805189808295) (lf 12080021511)) (node (node (lf 6375858207) (lf 1026919678603984948) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489704943750) (lf 118757188919316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023635) (lf 8633778871607937433624))) (node (node (node (lf 1400971) (lf 10469965852) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 981886981401952314) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308438262509879316) (lf 972891879056736282) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3457325)) (node (node (lf 7748434236364146507923) (lf 954855488033030184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 983152) (lf 12148170915) (lf 12148170915)) (lf 122610245099727) (lf 3408241)) (node (node (lf 7969714099905612644488) (lf 94566053969964) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124061) (lf 1026937269984690260) (lf 4094124061) (lf 4094124061)) (lf 131407411765419) (lf 981886982677020730)) (node (node (lf 10625473221738958618640) (lf 112162400469046) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129206509461699) (lf 118760007491646) (lf 129206509461699) (lf 129206509461699)) (lf 7986667575) (lf 116558433779736)))) (node (node (node (node (lf 1597575) (lf 981868289704280088) (lf 1597575) (lf 1597575)) (node (lf 55528357404677) (lf 954863183003811894) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449731147) (lf 127552475922440) (lf 7449731147) (lf 7449731147)) (lf 1958111)) (node (node (lf 1302673) (lf 981870488727535644) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651596) (lf 116561923440716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804116066455) (lf 1044931881713664038) (lf 135804116066455) (lf 135804116066455)) (lf 3490121)) (node (node (lf 99516339626117) (lf 7527091331768779194412) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 125351037239368) (lf 1499191) (lf 1499191)) (lf 15369789603) (lf 3391869)) (node (node (lf 8043618171440365453450) (lf 963869282075738164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 1053959968602800214) (lf 13624729795) (lf 13624729795)) (lf 62129856929839) (lf 983047))) (node (node (node (lf 10000343173) (lf 7822230220953321111580) (lf 10000343173) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 12482838586) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434569) (lf 1044943974596919308) (lf 62127843434569) (lf 62127843434569)) (lf 3293449)) (node (node (lf 3288473613) (lf 6863008542915004121128) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 14228062292) (lf 7449600047) (lf 7449600047)) (lf 104576584825608357357961290) (lf 3440987)) (node (node (lf 118208171548823) (lf 125355869110316) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 954875279242330188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808136231) (lf 10470121500)) (node (node (lf 88521223348365) (lf 963869282746941492) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358554316932) (lf 1035953266674679908) (lf 125358554316932) (lf 125358554316932)) (lf 974965) (lf 9329115232))) (node (node (node (lf 92919001325701) (lf 8633913981795782049820) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 918836586081779770) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430150867) (lf 1044926383081701398) (lf 14430150867) (lf 14430150867)) (lf 3440925)) (node (node (lf 1543675923) (lf 119858042454056) (lf 1543675923) (lf 1543675923)) (node (lf 97318390276241) (lf 15704342624) (lf 97318390276241) (lf 97318390276241)) (lf 6510321741) (lf 3539301)) (node (node (lf 2214797321) (lf 954857686519414828) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550600218) (lf 1026932872743518284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9076870067985174806694) (lf 981883683873701940)) (node (node (lf 14966595743) (lf 1053941276368257076) (lf 14966595743) (lf 14966595743)) (node (lf 180325276262408) (lf 118757994225696) (lf 180325276262408) (lf 180325276262408)) (lf 1728691) (lf 94568200896536))) (node (node (node (lf 80999653353768227677749252) (lf 8043699236229295472668) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 1026922977675739194) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916693) (lf 972881983854592032) (lf 14295916693) (lf 14295916693)) (lf 3260721)) (node (node (lf 46732801155093) (lf 92367030583336) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1026932871938015304) (lf 12282388627) (lf 12282388627)) (lf 14967070879) (lf 3506545)) (node (node (lf 972865490711117960) (lf 819754096281436212) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564735) (lf 116556286394452) (lf 1564735) (lf 1564735)) (lf 130857655943338) (lf 1138760)) (node (node (lf 88521290514584) (lf 12214599734) (lf 88521290514584) (lf 88521290514584)) (node (lf 8634004080183119200394) (lf 118761215451216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577781975) (lf 125354526933016))))) (node (node (node (node (node (lf 155653) (lf 918817891968155672) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 12214796342) (lf 11476983971) (lf 11476983971)) (node (lf 12249124504285802504266) (lf 127558247997534) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1007707)) (node (node (lf 95118293049477) (lf 954848889352650780) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 102262635364410) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12618104422856248672278) (lf 118758396182564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391803)) (node (node (lf 99516071190675) (lf 1053934679298490408) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187621) (lf 1035944469373550664) (lf 3557187621) (lf 3557187621)) (lf 1585320401457348688) (lf 3506547)) (node (node (lf 85232590831888008332066826) (lf 112162266251316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325111) (lf 1053958869091172436) (lf 12819325111) (lf 12819325111)) (lf 7315742797) (lf 14362402902))) (node (node (node (lf 1597587) (lf 83570937692184) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 8486466144289054965814) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448519) (lf 1044943974328483848) (lf 14027448519) (lf 14027448519)) (lf 16577716415)) (node (node (lf 1695883) (lf 85769960816668) (lf 1695883) (lf 1695883)) (node (lf 11812577450) (lf 126457528238156) (lf 11812577450) (lf 11812577450)) (node (lf 9076798002144061472918) (lf 1044931881982099498) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490125)) (node (node (lf 7822122132367603810436) (lf 819749698234925100) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307680279) (lf 1053968763756265544) (lf 34638307680279) (lf 34638307680279)) (lf 15772442787) (lf 3539325)) (node (node (lf 33537319477275) (lf 7822338320538517733428) (lf 33537319477275) (lf 33537319477275)) (node (lf 14295867587) (lf 119854821277786) (lf 14295867587) (lf 14295867587)) (lf 131407411994799) (lf 981896878281670732))) (node (node (node (lf 73735) (lf 6863008536317934354460) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 12483035194) (lf 1384489) (lf 1384489)) (node (lf 62128917192777) (lf 972862191839690772) (lf 62128917192777) (lf 62128917192777)) (lf 3211535)) (node (node (lf 3288604689) (lf 7822257249148155150376) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 128657222615126) (lf 11745452199) (lf 11745452199)) (lf 120410684874907) (lf 3375457)) (node (node (lf 7895918115861830975622) (lf 1026915279751938092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120623145) (lf 963882478497087564) (lf 8120623145) (lf 8120623145)) (lf 131407277777095) (lf 810742500255236140)) (node (node (lf 87971467526284) (lf 981883682330198068) (lf 87971467526284) (lf 87971467526284)) (node (lf 127007486173379) (lf 128650914431082) (lf 127007486173379) (lf 127007486173379)) (lf 1007715) (lf 128652189499498))) (node (node (node (lf 1138699) (lf 117658213859356) (lf 1138699) (lf 1138699)) (node (lf 1044931881915957384) (lf 954865383100809274) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14430134467) (lf 972865490777276442) (lf 14430134467) (lf 14430134467)) (lf 3244321)) (node (node (lf 12013707411) (lf 11275206696) (lf 12013707411) (lf 12013707411)) (node (lf 97318323159184) (lf 15301738596) (lf 97318323159184) (lf 97318323159184)) (lf 1826911) (lf 3359083)) (node (node (lf 119307817394327) (lf 94566053838892) (lf 119307817394327) (lf 119307817394327)) (node (lf 102816351084699) (lf 112158240014412) (lf 102816351084699) (lf 102816351084699)) (lf 15638233256) (lf 12214255623)) (node (node (lf 14966579351) (lf 7896044233139708969014) (lf 14966579351) (lf 14966579351)) (node (lf 58829979607107) (lf 936839990213214246) (lf 58829979607107) (lf 58829979607107)) (lf 958517) (lf 810731503863889944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817893310365720) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 7896125297933001785398) (lf 15235113123) (lf 15235113123)) (node (lf 14027432139) (lf 1044916486537379848) (lf 14027432139) (lf 14027432139)) (lf 893021)) (node (node (lf 6346382602072256233604) (lf 954848890426392604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538393350187) (lf 14630469704) (lf 33538393350187) (lf 33538393350187)) (node (lf 122610110881991) (lf 118760543928356) (lf 122610110881991) (lf 122610110881991)) (lf 3277119)) (node (node (lf 117110136283283) (lf 7527082324569524437036) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 1026938369496236104) (lf 3557072917) (lf 3557072917)) (lf 1859683) (lf 3424633)) (node (node (lf 120407060603027) (lf 12080382004) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 117655261151318) (lf 12819292319) (lf 12819292319)) (lf 7584194605) (lf 1106016))) (node (node (node (lf 872488965) (lf 7822176177757792567324) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 981884782378696758) (lf 100616656707747) (lf 100616656707747)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (lf 3219847)) (node (node (lf 1433759) (lf 6862963506918730334248) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 117661971955796) (lf 3288719403) (lf 3288719403)) (node (lf 119311374647448) (lf 999917877820375110) (lf 119311374647448) (lf 119311374647448)) (lf 3473749)) (node (node (lf 7822230220957885309060) (lf 837764096207568940) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 128650914381896) (lf 100617327796375) (lf 100617327796375)) (lf 1603345246266892386) (lf 10200743943)) (node (node (lf 33537319477269) (lf 918833287546896436) (lf 33537319477269) (lf 33537319477269)) (node (lf 14295867525) (lf 119854821408858) (lf 14295867525) (lf 14295867525)) (lf 16040911023) (lf 112159515082828))) (node (node (node (lf 1122439) (lf 7896026204447548293148) (lf 1122439) (lf 1122439)) (node (lf 2751782921) (lf 12483166266) (lf 2751782921) (lf 2751782921)) (node (lf 114912791199888) (lf 1044943975133790228) (lf 114912791199888) (lf 114912791199888)) (lf 3162391)) (node (node (lf 10805715081) (lf 8412553059507934543912) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (lf 120410617757850) (lf 3490145)) (node (node (lf 1253401) (lf 7822338316140471222316) (lf 1253401) (lf 1253401)) (node (lf 8120606745) (lf 981896876469731404) (lf 8120606745) (lf 8120606745)) (lf 127008828350631) (lf 94567329103916)) (node (node (lf 6375612447) (lf 98963563479092) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 936825696562053132) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 679987) (lf 6641530511643681980440))) (node (node (node (lf 614411) (lf 126454307012636) (lf 614411) (lf 614411)) (node (lf 96218878664867) (lf 963872582892437562) (lf 96218878664867) (lf 96218878664867)) (node (lf 8043744303020015894674) (lf 972881983451938842) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162407)) (node (node (lf 14161207443) (lf 918826691014000680) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 15436021862) (lf 3959873587) (lf 3959873587)) (lf 53332690001999) (lf 3506539)) (node (node (lf 119307280490633) (lf 1035922480349102124) (lf 119307280490633) (lf 119307280490633)) (node (lf 102816283967642) (lf 8486484175180238897236) (lf 102816283967642) (lf 102816283967642)) (lf 109412288167125515646877738) (lf 100064887046198)) (node (node (lf 53328528777241) (lf 837769593765707830) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410282221763) (lf 936845487771353136) (lf 120410282221763) (lf 120410282221763)) (lf 8121147447) (lf 8633913979596758794264)))) (node (node (node (node (lf 1597573) (lf 8634031073187070640152) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 8486421108292781178934) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 972862191034384392) (lf 7449747535) (lf 7449747535)) (lf 2023663)) (node (node (lf 81605370723245044590002182) (lf 981870487116922908) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538393350181) (lf 15704342600) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609976631447) (lf 15571025956) (lf 122609976631447) (lf 122609976631447)) (lf 3408201)) (node (node (lf 99516071190661) (lf 810742498980167724) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148162708) (lf 119853210615880) (lf 12148162708) (lf 12148162708)) (lf 15504023779) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 12080513076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1663171) (lf 1026938370838528086) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 15704580202))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360931) (lf 1026920778652483638) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040845519) (lf 1044931879968833548) (lf 16040845519) (lf 16040845519)) (lf 3514795)) (node (node (lf 1187857) (lf 774711502937882664) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 1071975472529522768) (lf 1794139) (lf 1794139)) (lf 3490135)) (node (node (lf 100615582834835) (lf 117659287601196) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 8486457149184428113996) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15571132642) (lf 83571943997464)) (node (node (lf 88521223397525) (lf 8634031088580233429044) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924341892) (lf 128650377511008) (lf 116561924341892) (lf 116561924341892)) (lf 13577312605488510795824) (lf 119856096346202))) (node (node (node (lf 1122313) (lf 819740901605031964) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 7896125300132025040954) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 1044957169273520148) (lf 5839167571) (lf 5839167571)) (lf 3244315)) (node (node (lf 14027071633) (lf 112161460944936) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 14630715482) (lf 62125695672337) (lf 62125695672337)) (lf 6241869901) (lf 3424613)) (node (node (lf 18143619751945) (lf 8633995055385167888428) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 1053954470105055308) (lf 32439015923739) (lf 32439015923739)) (lf 9076870068535266394310) (lf 12080701492)) (node (node (lf 10805829787) (lf 1026919679140855860) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 118757323137046) (lf 44535120453641) (lf 44535120453641)) (lf 2023603) (lf 702645112806801432))) (node (node (node (lf 1663115) (lf 85768350007324) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 1035930175722487866) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531287650685304852) (lf 1044949473094664218) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3522861)) (node (node (lf 1220629) (lf 963862687287787560) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 954875276826345544) (lf 12148170899) (lf 12148170899)) (lf 14967070935) (lf 3441009)) (node (node (lf 972865490711134356) (lf 100067638165556) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094074925) (lf 1035944469373648980) (lf 4094074925) (lf 4094074925)) (lf 129207851638955) (lf 1053944576715079738)) (node (node (lf 88521357631641) (lf 116560447045686) (lf 88521357631641) (lf 88521357631641)) (node (lf 129207314800843) (lf 118760544362566) (lf 129207314800843) (lf 129207314800843)) (lf 2023655) (lf 117657945423896)))) (node (node (node (node (lf 1204363) (lf 83570400690200) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 8412670160794827784246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6375989319) (lf 972868788104249352) (lf 6375989319) (lf 6375989319)) (lf 1958079)) (node (node (lf 1433745) (lf 1026906483659112476) (lf 1433745) (lf 1433745)) (node (lf 90673421238057828838834188) (lf 117661435084876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076798002144061571270) (lf 1044939578295173158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260747)) (node (node (lf 117108525670533) (lf 8043600165833586163756) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405335) (lf 128649974775880) (lf 3691405335) (lf 3691405335)) (lf 15772475619) (lf 3416479)) (node (node (lf 8043618172539877081226) (lf 98962489540660) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 117655798153302) (lf 14161600707) (lf 14161600707)) (lf 62129856897103) (lf 1106040))) (node (node (node (lf 1122437) (lf 810733701276532764) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 112162668904506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 972891878117212172) (lf 62128917192783) (lf 62128917192783)) (lf 3195149)) (node (node (lf 5435957261) (lf 100066832859176) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 119861129461846) (lf 11879702699) (lf 11879702699)) (lf 104576584825608357357961242) (lf 3473755)) (node (node (lf 118209782161559) (lf 126455380754476) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421737) (lf 963882476886474828) (lf 3691421737) (lf 3691421737)) (lf 13208400242012121219142) (lf 85771236081692)) (node (node (lf 720662262378037388) (lf 963869283820683316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 1053967664647323748) (lf 1630279) (lf 1630279)) (lf 1007735) (lf 1053967666459263076))) (node (node (node (lf 92919001391241) (lf 837755300651417628) (lf 92919001391241) (lf 92919001391241)) (node (lf 96768366002312) (lf 918836586618650682) (lf 96768366002312) (lf 96768366002312)) (node (lf 14698586323) (lf 972891878788300822) (lf 14698586323) (lf 14698586323)) (lf 3473693)) (node (node (lf 1812111379) (lf 11275075624) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409704) (lf 917600) (lf 97318457409704) (lf 97318457409704)) (lf 6510321693) (lf 3359079)) (node (node (lf 88520954929301) (lf 963864885774172204) (lf 88520954929301) (lf 88520954929301)) (node (lf 94905178115550791936065562) (lf 1026932873280389196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 128108608659625) (lf 98965106982964)) (node (node (lf 10671579287) (lf 1053941276905127988) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 127554087247904) (lf 1663051) (lf 1663051)) (lf 135255098540210) (lf 7822194189957278826520))) (node (node (node (lf 81000834017446539126980612) (lf 8412634117704157593628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 1035930176393625658) (lf 129205167022243) (lf 129205167022243)) (node (lf 14564368533) (lf 972891879459389472) (lf 14564368533) (lf 14564368533)) (lf 3424565)) (node (node (lf 46732801187861) (lf 8634103139577201721384) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 1053954470104891464) (lf 12550824099) (lf 12550824099)) (lf 14967038159) (lf 3359091)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1026937271326900308) (lf 34638576148527) (lf 34638576148527)) (lf 129207784521898) (lf 13691314252)) (node (node (lf 88521290514576) (lf 125356540198966) (lf 88521290514576) (lf 88521290514576)) (node (lf 8634058123378647646346) (lf 127557308473424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577781943) (lf 126454038577176))))) (node (node (node (node (node (lf 286725) (lf 83569326751768) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 963870381587365942) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 972854494452875272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1007675)) (node (node (lf 112710479093893) (lf 8412670146501176623132) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 13690830920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104419007622332438) (lf 127554489204772) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440955)) (node (node (lf 117108257235091) (lf 1053934679835361320) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187605) (lf 116555749425224) (lf 3557187605) (lf 3557187605)) (lf 1585320401457348640) (lf 3252619)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 116556286525524) (lf 12819325103) (lf 12819325103)) (lf 7315742765) (lf 14362435670))) (node (node (node (lf 1597603) (lf 6346436651858344083484) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 963870383869182006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989007) (lf 972891877848776712) (lf 14966989007) (lf 14966989007)) (lf 16040845503)) (node (node (lf 1302663) (lf 1026906485001322524) (lf 1302663) (lf 1302663)) (node (lf 96768634470540) (lf 128656551526476) (lf 96768634470540) (lf 96768634470540)) (node (lf 9076798001593970114710) (lf 1044949475510583358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375445)) (node (node (lf 7822230220957885309074) (lf 102266124582956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65425170161687) (lf 126451354222664) (lf 65425170161687) (lf 65425170161687)) (lf 8634112179769926238370) (lf 3383707)) (node (node (lf 15944730714125) (lf 8043699249423435006004) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609411) (lf 1035947768579670106) (lf 15369609411) (lf 15369609411)) (lf 16040943823) (lf 112159514951756))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 125356808634426) (lf 2751782949) (lf 2751782949)) (node (lf 53331750363153) (lf 972865490374623252) (lf 53331750363153) (lf 53331750363153)) (lf 3244303)) (node (node (lf 9731940489) (lf 7896044225443127574568) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 14362214486) (lf 12819226795) (lf 12819226795)) (lf 122060489244874) (lf 3408225)) (node (node (lf 7896026202252887867526) (lf 1053936877918814252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120623129) (lf 981896875395989580) (lf 8120623129) (lf 8120623129)) (lf 131407277777063) (lf 819749699509993516)) (node (node (lf 1302559) (lf 981883682867068980) (lf 1302559) (lf 1302559)) (node (lf 127008023044291) (lf 118756383612936) (lf 127008023044291) (lf 127008023044291)) (lf 1007699) (lf 128652189565034))) (node (node (node (lf 106507) (lf 119857237147676) (lf 106507) (lf 106507)) (node (lf 127555161366664) (lf 954865383637680186) (lf 127555161366664) (lf 127555161366664)) (node (lf 14430134419) (lf 972868789312208922) (lf 14430134419) (lf 14430134419)) (lf 3277089)) (node (node (lf 14161191059) (lf 11275272232) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 15301804132) (lf 1466419) (lf 1466419)) (lf 53332690034775) (lf 3391851)) (node (node (lf 119307280507017) (lf 8634103141776224976940) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466155454634) (lf 8486466160781729382484) (lf 104466155454634) (lf 104466155454634)) (lf 1925227) (lf 12214919222)) (node (node (lf 1318945) (lf 8043618185729653817398) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 118758396878886) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023543) (lf 100065759117336)))) (node (node (node (node (lf 1138821) (lf 918817894384107544) (lf 1138821) (lf 1138821)) (node (lf 1017911383730471075) (lf 8043699250522946633782) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 13758980237) (lf 5903633718300100444168) (lf 13758980237) (lf 13758980237)) (lf 892989)) (node (node (lf 7526974222789667537028) (lf 954848890963263516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 786504) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110881943) (lf 118761215098916) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 86321931657349) (lf 7822230229749414133804) (lf 86321931657349) (lf 86321931657349)) (node (lf 33538661720085) (lf 1053959967663112264) (lf 33538661720085) (lf 33538661720085)) (lf 6913040483) (lf 3449251)) (node (node (lf 120409073885339) (lf 125356405981236) (lf 120409073885339) (lf 120409073885339)) (node (lf 860289795624386718) (lf 117655798022230) (lf 860289795624386718) (lf 860289795624386718)) (lf 7315693645) (lf 1138784))) (node (node (node (lf 1409359877) (lf 8043537106642709839900) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774371) (lf 1026920777310273590) (lf 127004935774371) (lf 127004935774371)) (node (lf 16040714443) (lf 972862191302819852) (lf 16040714443) (lf 16040714443)) (lf 3227907)) (node (node (lf 1695903) (lf 94569274638376) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 119311374647448) (lf 127557845958726) (lf 119311374647448) (lf 119311374647448)) (lf 3490133)) (node (node (lf 1237015) (lf 11543314476) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 8053981256) (lf 135801968320663) (lf 135801968320663)) (lf 13134604257418382426148) (lf 10201653272)) (node (node (lf 33537319477261) (lf 918833288083767348) (lf 33537319477261) (lf 33537319477261)) (node (lf 15369609349) (lf 125351842578528) (lf 15369609349) (lf 15369609349)) (lf 1076488969238724782) (lf 112159515148364))) (node (node (node (lf 1237127) (lf 8043600157037493141532) (lf 1237127) (lf 1237127)) (node (lf 3288670245) (lf 12483231802) (lf 3288670245) (lf 3288670245)) (node (lf 14027440272) (lf 972891878654083092) (lf 14027440272) (lf 14027440272)) (lf 3227927)) (node (node (lf 11879456905) (lf 837761897184313384) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 999919527894007962) (lf 3514795)) (node (node (lf 1677910037) (lf 7896125292435443646508) (lf 1677910037) (lf 1677910037)) (node (lf 8120508441) (lf 981896877006602316) (lf 8120508441) (lf 8120508441)) (lf 135805726941383) (lf 819754097556504628)) (node (node (lf 2080595991) (lf 98964100350004) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575395639430) (lf 118756652048396) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 111830139851395718072385586) (lf 85772107743256))) (node (node (node (lf 1155211) (lf 128653330300956) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 981886979791339578) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 972886381498515482) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 12013756563) (lf 8043735271623384268840) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 15704391786) (lf 12282405043) (lf 12282405043)) (lf 53332690001951) (lf 3285391)) (node (node (lf 119307817394313) (lf 1053936878321745964) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094124085) (lf 8634058127770183745620) (lf 4094124085) (lf 4094124085)) (lf 131407411962059) (lf 12483354682)) (node (node (lf 53328528777233) (lf 837769594302578742) (lf 53328528777233) (lf 53328528777233)) (node (lf 129206375243971) (lf 118759067918384) (lf 129206375243971) (lf 129206375243971)) (lf 7986798679) (lf 10201137176)))) (node (node (node (node (lf 1204359) (lf 954846691940007960) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 8633995060882726027318) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214727) (lf 972865489569316872) (lf 5302214727) (lf 5302214727)) (lf 2023647)) (node (node (lf 1187979) (lf 8634058096983858167836) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 917576) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 127558247759908) (lf 118211661586583) (lf 118211661586583)) (lf 3424585)) (node (node (lf 117108257235077) (lf 100067101294636) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148162708) (lf 1035947767908483144) (lf 12148162708) (lf 12148162708)) (lf 15772459235) (lf 3219847)) (node (node (lf 8043492070650799079562) (lf 12080578612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1728707) (lf 1035945570093285462) (lf 1728707) (lf 1728707)) (lf 62129856929895) (lf 1106032))) (node (node (node (lf 2483200005) (lf 7822194192156302082076) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 1035927977907241014) (lf 127005875298467) (lf 127005875298467)) (node (lf 8781650092566125297862) (lf 972881982512414732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178761)) (node (node (lf 1140957193) (lf 98967321215016) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 128657088397396) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905995) (lf 1044957173300052048) (lf 52232909905995) (lf 52232909905995)) (lf 3359067)) (node (node (lf 118207768879251) (lf 119858310889516) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107986125593821334) (lf 8634031101774372962380) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892455) (lf 819740903416971292)) (node (node (lf 88521223397517) (lf 954862084565925940) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358017364100) (lf 128650914381920) (lf 125358017364100) (lf 125358017364100)) (lf 1657386792661942320) (lf 119855828107354))) (node (node (node (lf 79790579942186610048679940) (lf 819740902141902876) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 8043699252721969889338) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107603027) (lf 972865490508840982) (lf 6107603027) (lf 6107603027)) (lf 3277083)) (node (node (lf 14027202705) (lf 116559507521576) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 15301640288) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241869853) (lf 3457381)) (node (node (lf 2214797333) (lf 918828889500385324) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 112158239883340) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9076870068535266394278) (lf 12080021515)) (node (node (lf 10805829783) (lf 1035926877858742324) (lf 10805829783) (lf 10805829783)) (node (lf 180325276262470) (lf 118757591572506) (lf 180325276262470) (lf 180325276262470)) (lf 1859795) (lf 92369177608216))) (node (node (node (lf 1155085) (lf 85769960620060) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 102262635233338) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531287651155091476) (lf 127557845598234) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 3178801)) (node (node (lf 29139004497941) (lf 981877084186689576) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 963882476215304264) (lf 12550856883) (lf 12550856883)) (lf 122610245099679) (lf 3457393)) (node (node (lf 972861642219094152) (lf 819754093060210740) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 1053958868151566420) (lf 4094074909) (lf 4094074909)) (lf 130857656139978) (lf 102263910498362)) (node (node (lf 88521223381137) (lf 117659958689846) (lf 88521223381137) (lf 88521223381137)) (node (lf 129207314768067) (lf 127556637384774) (lf 129207314768067) (lf 129207314768067)) (lf 2023639) (lf 119856968712216)))) (node (node (node (node (lf 1335435) (lf 83570937561112) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 8486457137089800208438) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7449731143) (lf 1044926382142177288) (lf 7449731143) (lf 7449731143)) (lf 1827007)) (node (node (lf 1695889) (lf 1035913683048071196) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307602444) (lf 119860458373196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8191327264458147414166) (lf 972886382303821862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391821)) (node (node (lf 117110136348821) (lf 819749696624312364) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309031) (lf 8053850184) (lf 4228309031) (lf 4228309031)) (lf 15504007363) (lf 3441021)) (node (node (lf 1286173) (lf 1035926877187407924) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1035947767908532314) (lf 15235342531) (lf 15235342531)) (lf 62129856897071) (lf 983051))) (node (node (node (lf 10000375941) (lf 8486313007608072929308) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 116560715481146) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395977) (lf 1044949472155140108) (lf 53331750395977) (lf 53331750395977)) (lf 3244301)) (node (node (lf 2214731785) (lf 8486322021404397453352) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 14362083414) (lf 11879702695) (lf 11879702695)) (lf 104576584816600607743361050) (lf 3490139)) (node (node (lf 118209782145171) (lf 128654404042796) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421721) (lf 8412679180088710447180) (lf 3691421721) (lf 3691421721)) (lf 13208400242012121219110) (lf 11274616839)) (node (node (lf 87971467575444) (lf 963869284357554228) (lf 87971467575444) (lf 87971467575444)) (node (lf 56630687899719) (lf 1053967665184194660) (lf 56630687899719) (lf 56630687899719)) (lf 974947) (lf 125353654616164))) (node (node (node (lf 684626317392527492) (lf 10469572636) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127555161366694) (lf 8043735281518988918842) (lf 127555161366694) (lf 127555161366694)) (node (lf 14295916739) (lf 1044949472826228758) (lf 14295916739) (lf 14295916739)) (lf 3490077)) (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 983136) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241820749) (lf 3408231)) (node (node (lf 84122774184073) (lf 963864886311043116) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 1035940072535146572) (lf 105015911276715) (lf 105015911276715)) (lf 15638249700) (lf 98965375418420)) (node (node (lf 12819095707) (lf 98964100481076) (lf 12819095707) (lf 12819095707)) (node (lf 58829174317131) (lf 14496522276) (lf 58829174317131) (lf 58829174317131)) (lf 991349) (lf 98966247473176))) (node (node (node (lf 95118293082253) (lf 8633995046589074866204) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1035930176930496570) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118761551708308) (lf 1044949473497317408) (lf 118761551708308) (lf 118761551708308)) (lf 3522869)) (node (node (lf 46732801122309) (lf 1026913081534218280) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 112158239719496) (lf 12550824083) (lf 12550824083)) (lf 14967038111) (lf 3391859)) (node (node (lf 50031738724379) (lf 8043618184630142189620) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148511) (lf 8634112170965712289876) (lf 34638576148511) (lf 34638576148511)) (lf 1071985919098699946) (lf 13691347020)) (node (node (lf 88521290481808) (lf 126456051843126) (lf 88521290481808) (lf 88521290481808)) (node (lf 8634058124478159274122) (lf 122060287205470) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577650871) (lf 128653061865496))))) (node (node (node (node (node (lf 548871) (lf 83570400493592) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 100063611781174) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285601153036) (lf 5534689829625983565832) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1007725)) (node (node (lf 112711552835717) (lf 8486457122796149047324) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 14227767368) (lf 1417261) (lf 1417261)) (node (lf 122610110882003) (lf 127554757672996) (lf 122610110882003) (lf 122610110882003)) (lf 3506491)) (node (node (lf 99516339626131) (lf 92367030714408) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074917) (lf 116556286296136) (lf 4094074917) (lf 4094074917)) (lf 12986944728738600452128) (lf 3375481)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 981902374564741206) (lf 12819325087) (lf 12819325087)) (lf 7584194661) (lf 14630838362))) (node (node (node (lf 7158066364012550996100) (lf 6862945485923151052828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 981884780768084022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 127557845450760) (lf 16040730831) (lf 16040730831)) (lf 135255903944894)) (node (node (lf 1433735) (lf 1035913684256079900) (lf 1433735) (lf 1433735)) (node (lf 11611226252) (lf 13691125836) (lf 11611226252) (lf 11611226252)) (node (lf 119311441764505) (lf 972891882009526342) (lf 119311441764505) (lf 119311441764505)) (lf 3391829)) (node (node (lf 7822230218758660702340) (lf 7527109346167288709164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841255) (lf 126451891093576) (lf 105015642841255) (lf 105015642841255)) (lf 1876069) (lf 1138695)) (node (node (lf 33537051025429) (lf 918833286473154612) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369674947) (lf 1035947769116541018) (lf 15369674947) (lf 15369674947)) (lf 16040943791) (lf 1026932874555457612))) (node (node (node (lf 319495) (lf 7527091322972686172188) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 126456320278586) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 8781397857995132813332) (lf 62128917192721) (lf 62128917192721)) (lf 3260687)) (node (node (lf 10805715085) (lf 8043618178033072422952) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 14362280022) (lf 16040452267) (lf 16040452267)) (lf 122060489244826) (lf 3440993)) (node (node (lf 7896026205551489900678) (lf 94565516771372) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557105689) (lf 8412697194487219961932) (lf 3557105689) (lf 3557105689)) (lf 128108608413863) (lf 837764098019508268)) (node (node (lf 2214846487) (lf 1035926877187604532) (lf 2214846487) (lf 2214846487)) (node (lf 127008023109831) (lf 76974068629516) (lf 127008023109831) (lf 127008023109831)) (lf 811091) (lf 9329115248))) (node (node (node (lf 221195) (lf 10469769244) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 963872581281824826) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 972870988335497242) (lf 14698569923) (lf 14698569923)) (lf 3195173)) (node (node (lf 10403111059) (lf 8043699242826365239336) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 128658296356966) (lf 3691421747) (lf 3691421747)) (lf 53332690034767) (lf 3441003)) (node (node (lf 88520954912905) (lf 1026915280557473836) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155454618) (lf 963886876543598676) (lf 104466155454618) (lf 104466155454618)) (lf 109412288176133265261609034) (lf 12214255627)) (node (node (lf 53328528793629) (lf 837769592691966006) (lf 53328528793629) (lf 53328528793629)) (node (lf 120410416455883) (lf 127554489901094) (lf 120410416455883) (lf 120410416455883)) (lf 8121147495) (lf 8412535036313332006936)))) (node (node (node (node (lf 1204357) (lf 918817894920978456) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 918834385984782390) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027432077) (lf 972859992011096072) (lf 14027432077) (lf 14027432077)) (lf 761917)) (node (node (lf 7527046280383705464964) (lf 8412679153700431380508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124898341) (lf 15301640264) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311441649815) (lf 127557308121124) (lf 119311441649815) (lf 119311441649815)) (lf 3227975)) (node (node (lf 99516339658901) (lf 8633886968994110799916) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025196665124454420) (lf 117655261069384) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7181475939) (lf 3473785)) (node (node (lf 120409073901723) (lf 126455917625396) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 8634103164865969160278) (lf 1597507) (lf 1597507)) (lf 7315693613) (lf 15301959780))) (node (node (node (lf 2483101701) (lf 756690505747988508) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 100063611977782) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966972615) (lf 127552744357900) (lf 14966972615) (lf 14966972615)) (lf 3285391)) (node (node (lf 1695919) (lf 7527046293573482151976) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 14227865684) (lf 4228259887) (lf 4228259887)) (node (lf 14564376728) (lf 972891882277961802) (lf 14564376728) (lf 14564376728)) (lf 3359063)) (node (node (lf 47832447000599) (lf 112161729380396) (lf 47832447000599) (lf 47832447000599)) (node (lf 855784546461073558) (lf 8043735291414593568844) (lf 855784546461073558) (lf 855784546461073558)) (lf 1603345246266892324) (lf 10200743947)) (node (node (lf 85837127663781805736280084) (lf 954862083492184116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369674885) (lf 125352379449440) (lf 15369674885) (lf 15369674885)) (lf 1657386792662171728) (lf 116557561659476))) (node (node (node (lf 1368199) (lf 819740900531290140) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 102262098165818) (lf 2751766537) (lf 2751766537)) (node (lf 14027423888) (lf 1044949472692011028) (lf 14027423888) (lf 14027423888)) (lf 3293463)) (node (node (lf 14026940553) (lf 837761897721184296) (lf 14026940553) (lf 14026940553)) (node (lf 62125695688749) (lf 128657491050586) (lf 62125695688749) (lf 62125695688749)) (lf 6510321755) (lf 3375461)) (node (node (lf 2214797335) (lf 918828888426643500) (lf 2214797335) (lf 2214797335)) (node (lf 1405152774043533336) (lf 1026932871938179148) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 131407143297191) (lf 837768496066019380)) (node (node (lf 4228112411) (lf 8634103146174271488052) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575865442438) (lf 936830094608564244) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2023651) (lf 8486204919017992585240))) (node (node (node (lf 1269899) (lf 10469900316) (lf 1269899) (lf 1269899)) (node (lf 129204361732267) (lf 8412697184591615311930) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531287651155091538) (lf 972888580521803802) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3227943)) (node (node (lf 14161240211) (lf 954855486422417448) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 15704457322) (lf 12550840499) (lf 12550840499)) (lf 12913148743045081579550) (lf 3375473)) (node (node (lf 720660063086346376) (lf 1053936878858616876) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094124077) (lf 981901275053113428) (lf 4094124077) (lf 4094124077)) (lf 131407411962027) (lf 12483387450)) (node (node (lf 53328528744465) (lf 12214403126) (lf 53328528744465) (lf 53328528744465)) (node (lf 129207314784459) (lf 118759067967536) (lf 129207314784459) (lf 129207314784459)) (lf 7986798647) (lf 112160387203096)))) (node (node (node (node (lf 1335431) (lf 963853891194765336) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 8043735279319965663286) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 118756382900232) (lf 6375989323) (lf 6375989323)) (lf 2023615)) (node (node (lf 1187975) (lf 981870488190664732) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 983112) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609976533143) (lf 972874287675736102) (lf 122609976533143) (lf 122609976533143)) (lf 3457353)) (node (node (lf 117110136316053) (lf 819749695013699628) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482900) (lf 119854284357704) (lf 1482900) (lf 1482900)) (lf 15369789635) (lf 3375485)) (node (node (lf 8043618172539944263818) (lf 918833285130944564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1859779) (lf 1053959968065929302) (lf 1859779) (lf 1859779)) (lf 62129856929871) (lf 1138800))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 100063612108854) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 972886380558991372) (lf 1712209) (lf 1712209)) (lf 3227913)) (node (node (lf 2214731789) (lf 810740299956912168) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 14227996756) (lf 7449468967) (lf 7449468967)) (lf 52232909840411) (lf 3391835)) (node (node (lf 100615985504407) (lf 11543511084) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220062870) (lf 954875278705459276) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 56631493189671) (lf 10470088732)) (node (node (lf 86322065875085) (lf 954862085102796852) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554235012) (lf 8053981280) (lf 125358554235012) (lf 125358554235012)) (lf 1657386792527724592) (lf 119856096542810))) (node (node (node (lf 79791760605864921497911300) (lf 102265050841116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 918836585008037946) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107619411) (lf 118757322424342) (lf 6107619411) (lf 6107619411)) (lf 3391773)) (node (node (lf 7674638256168252833928) (lf 117659019165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524526761) (lf 15435874400) (lf 97318524526761) (lf 97318524526761)) (lf 6510321749) (lf 3506533)) (node (node (lf 1677893641) (lf 918828890037256236) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 8634103159368411021388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076843046387410583718) (lf 12080734260)) (node (node (lf 12819112095) (lf 1035926878395613236) (lf 12819112095) (lf 12819112095)) (node (lf 180324806475784) (lf 118757994176544) (lf 180324806475784) (lf 180324806475784)) (lf 1859763) (lf 6641602569237720039448))) (node (node (node (lf 42334217805837) (lf 7822338307344378200092) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 8634103149472806371386) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564368595) (lf 1071975468905644058) (lf 14564368595) (lf 14564368595)) (lf 3211569)) (node (node (lf 46731190542357) (lf 981877085797302312) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 981896874993221704) (lf 12282388643) (lf 12282388643)) (lf 14967070927) (lf 3482023)) (node (node (lf 972865490711134344) (lf 7896026217641687826484) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094009373) (lf 116555749523540) (lf 4094009373) (lf 4094009373)) (lf 130857656139946) (lf 1105992)) (node (node (lf 725166411895472272) (lf 119858981978166) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8043708269824413548682) (lf 118761215402064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023607) (lf 10201333784)))) (node (node (node (node (lf 1597579) (lf 1035911485232824344) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 954863184614424630) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449862223) (lf 972874285662470152) (lf 7449862223) (lf 7449862223)) (lf 16577847519)) (node (node (lf 1302667) (lf 1053928081825988636) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 13690994764) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571222) (lf 972891879862042662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440973)) (node (node (lf 117110136283269) (lf 8633895976193365557292) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309015) (lf 125351842578504) (lf 4228309015) (lf 4228309015)) (lf 15504007331) (lf 3473789)) (node (node (lf 18143888236565) (lf 98963563282484) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1053962166686449754) (lf 14161633475) (lf 14161633475)) (lf 16040943847) (lf 1138808))) (node (node (node (lf 1155205) (lf 8633886960198017777692) (lf 1155205) (lf 1155205)) (node (lf 8486322024707362447494) (lf 117660227125306) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 62127843418185) (lf 127557845483532) (lf 62127843418185) (lf 62127843418185)) (lf 3260685)) (node (node (lf 3288473609) (lf 819747499211669544) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 125358687682646) (lf 12819243183) (lf 12819243183)) (lf 122610245066955) (lf 3211615)) (node (node (lf 118209782210711) (lf 11543642156) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120623157) (lf 8634040108973627719756) (lf 8120623157) (lf 8120623157)) (lf 13208364209366475784230) (lf 11274616843)) (node (node (lf 87971467575436) (lf 981883681256456244) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217785703672605851654) (lf 125352379547748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974931) (lf 125353654681700))) (node (node (node (lf 756683911430455428) (lf 112160655638556) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 954865382027067450) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14295916691) (lf 127557845565462) (lf 14295916691) (lf 14295916691)) (lf 3522845)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 126459138850916) (lf 97318457409680) (lf 97318457409680)) (lf 6241820701) (lf 3424615)) (node (node (lf 119307280507029) (lf 981879284820557868) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276699) (lf 1053954470507790412) (lf 105015911276699) (lf 105015911276699)) (lf 128108541542568) (lf 98965107179572)) (node (node (lf 14966579355) (lf 102266795671606) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 15570264100) (lf 58829979623499) (lf 58829979623499)) (lf 958565) (lf 8486313005409049673752))) (node (node (node (lf 112710479126669) (lf 918820093944234012) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1053944574903140410) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641372183) (lf 127557845647392) (lf 52232641372183) (lf 52232641372183)) (lf 3178809)) (node (node (lf 83418980732527781374738436) (lf 1026913082071089192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6863008549520194945170) (lf 116554675683400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1004422578034032798) (lf 3424627)) (node (node (lf 50031738740763) (lf 837768494790950964) (lf 50031738740763) (lf 50031738740763)) (node (lf 1432179319744348190) (lf 1035944470044786772) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 7584194667) (lf 14228185172)) (node (node (lf 88521156264080) (lf 128655075131446) (lf 88521156264080) (lf 88521156264080)) (node (lf 1679437) (lf 15571026043) (lf 1679437) (lf 1679437)) (lf 206716307161204) (lf 10201464856))))))
set_option maxRecDepth 524288 in
private def p28191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c38f432f865e174c19b400780d6001a33bc0650ced1bee0688cec80f7019403d4055808601522b5c6010ad515a630085688acf18042b344b98c0612e2112c0470449060e0338182877f01241df407980ca01e2114c0470451089e02382268263011409846f7888232ea187c5e3061d11ce2f0847288eb178423a44718bc211c21aac60506a912f630184bc8977180c25d46ed8c06332a1adc60506b50d66302835886af18141ab446f8bc211ba297c5df0a5d14ae2ef852a8a5b177c29646df8e1a1bfa369c70d0dbd1ac638686b08d2b1c3434a46cd8e1a1b4a34ec71b0e311a3638d869c8caf1c6c32b46498e0a1922320c7130c811a2634686888cfb1a3433e46738d1a19ca32fc68d0cbd1b2e36686ca8d7b1b3435e46b38d9a1aca356c6cd0d591a8e36686a28d331b3434c465d8d9a1972374c6f70dd11b8637b86e08d431bdc35046978dee1a5a36ac6f70da91b8e39286fa8db71c9437146c18e4a1b6a334c6c10cd1199637686648ccf1c5433346118e46184238fc7210c211c6638c86108e2f1c5c308471d8e3e1842381c71d0c21173638185cc8e031c042e646fb8df6173205ec0bd008620fa6a9c04f1aa51a0e30186829a1f01c46874d0980e23422685c0711a15337e0288cde87ef01cc1fb409180da0242047c06d011d08e6027823887f301cc1fc43fb80e60fea120c04f048108f6027823c8477013c11d423f809e08fa142c071050909f6038827c84ff01c413f428180e20a02669c07119a50a0e0388282879701441e54141809a05020a3c04d028d05260268148811b01b4046408b80da022a0a2c04d0289050e0268142998f01bc663419580de06520c9c06f032506660378198879b01441e643cf80a20f3a1e4c051079133ce1cc8cf29983013c6604d57806e0314317483f907e01526a1c1d5009a056c6a14d558a42009a338c6f70ce10b5628a857a82c3030c16a405d809a0584065805c8c9b19340f843d180a20f426a0c461099511fe23f89f499c301bc0ef863c8c97008c00783b681b30364325405f8096017a66ac1d5016126ce09980f08dfb01c466a469b80763382323c42f0ab1024e32380928d170d0c526464f88a6335a31ec0d5064b1094058400b80160c9431e464580e20aec05843fd80e60ff231bc04f057a02c2316c09d05c101ee015807a80af024c322863700ad0c96382862c86470c941918cd68c83190404946398e361bf42e6402f8086091c01780548c53010c31c864f0d350dfe049837f0c8e0f96376868a8557002c04982ab0c51060604983e5030120fe6a081f0902718dc31e4683899e115c27284ba8cc71c6c341464d8c9a198a3f0c0fb15691f463e887e1136603dc41f47d18fa203d407c88888fa3204c07d87d09aa70af411c4d518c221c2438d87189a9f164c2ac46338c661ab235bc71b0d6d1c2e386870a8d4f1c6c3534d4d845e0cc26a5c2310661195606386549a93109c0584d4780720182337c7050cdd350633186378e0a18da340c7250d0118ee38a863a99af17343088cd70df534fe2968d3d8b9a34fc36746f58c8a024a347c7050d1d1a6e02a8003026119de03c82d50c761c5433b442180e61084058464d8e0a1932335c0c30ce9195603681b90de9192e022830b029a0d3c098867f0e26192a328c055012634f431a46439a8219aa317c04b00b918ae389866a87cb1944155c7150c85001e0c186510caa18ac31786430d36024c00383e480d301a41558d45818607c40498d3d0cc1065e03781969a87037c0a04d418e2618d269fc7250df5086e0388d3e806b0c2c01a821a8dcb1c6c3724d3f858a0a0233ac2d5012619d469ec7130c811bd601e808a80c3012c03046318c621bd2672c03b19c9066e037819a9a77110c6834d39840a081c2ed46338c661c4269bc13b066934d62f385fe835f05f40d74d199a321a02699c10f1a5134c62f683bd090134a617683128a0f18442838d290e3134be28285e108a61b1c35484709a5b0bbc1894d2b8a061a9c694c71b0d89349e0fa8d25822206f2691c459094e3486088847c9a3f0bbc08b83128dff1bfc2e646598cb21aa638686a89a3b1af436686869a371a9435ac7250d69346639287069a2f12ec68ac5cd0d721c3437f4d1389021a94357c7250d5d34461b3836905f609fa33dc70d0cf5343e10582c704fd34362f8812f0905342e162827c9a130b0c13f4d078bfe140c227c70b0e1a1b1a224c449013a113a682c5e108a611ba681c00f00460eca251c3990945340606f812099ff01441e585f9079133f6177831099f7028c054802699f3161c67bc5df0a5e33d630886d30e1a1c72679c05108520f220fbc0cb03aa05840fb4cf181ca11aa0ffc5cf0baa127a0fcc1ff013207e2677c425089933b61708ceb815607ea674c0d105bd128e039842907ed127625185d10939339e02883910795339602580cf00bd338e02584230795338602580cf00b9337e21183c899bb17641884cdb8972336630886b519af1c9438b4cd5858e0a02669c20304f9334638486d18e361b42667c5d90ba208c419a4ccd8c06134c1ef84bc9997133c25d4cc981ca03bc0de4cc781de0652662c86f06e2292a661c45d08be009a660c2030586090265fc4cf0c06139422b84b8997b10f465b4cbb8b12136420145ff8bba17fa65cc43f08862d5265bc3bd07a9) (q (ReplayFast.packedGroup 6 0x31041ea4e738c6611ba738c3d3196100be15b8247005d38462fe8e109cc306347304e698bee39a23cbc4d10f2d39be37187069cdb143c2c0852c9cd7144c2994d318baa173c2504c418d321c42606c50d0a5530261f78574980f085c2c7852e829b029404b814b03fa05320abc4531a610536026804b02ae05340aa814f180d05360268157009630340a68c0882af05640ab8151188139a6027804d07060bd419c4e678a26155a732ce331b591c562f687151a611b0e2298d310a061abc3614e638baa17641064e6185ea0d9a113c2b7044d397e67d83ca9cbb146c2be4e5b815a02740b181fc9cb3168428d85529caf103472ac39307ed060e06d81a50305394e2318e518742176a727c097012a0e4c02080269c9b01041da4e4b87ce13c22b6c42d0ada0e841fc4e498e3a1ba42b34e478dd21aea722c7090da214aa68bc4d50c060bac0be8d169c8716442014e4188b238fe2fe85da9c7b16342954e3b88ba0ed271cc50f0a5538de09d85fd1c6b11842628dd1094937be0eb8dee9c67161c26b8dc29c63171c2964e2f8de216da716c4030d461b5a715c51504de15da714c71d0d421022713c5fd093538961f484109c470bcc08583149c1f136419b86f69b3f16542888566999705642844c79807e024263bc07300e23582637c0f3062d31b616685b098d701b403882a698cf1abc2414c6580e601b42084c63887e16ba621c50d0bbe335a61ac4410ced30b66f88504984337246ec45cd8b9a304e356846e8f7b045c18b47bb81e607023d4c3df0acd1e9e1ef84b88f2f1154238478980e601bc39cc45b099518d6015805480c7018c3cf44198e3a18c42d744178e3a1b5429544159b3e15a218ec60506de383a159c07300e215fc2c485870f520b543d341f783ee161c2c087c283ef1eec2bf87bc80c7027c00d814100c6057c18b8e2480c7027c00d814908761e2404f84171c461dbc050838d00c6027c04a81fb1841018e39c801b013e05040a5807100de05f43cb8c6718d607dc159837d014201cc0368063003a01bc6218c6f185a304c1a1831d0062010c05a805518ca18d412084190c8231dc20a854f18d9308639a817d0f2f01b40378c4318c606a46164417813e02841c684168e4f113420844178f1a006c04f814102ba350c07981491c461dbc71281170ed210ec20b8788887701cc0378d40882f052c039806d00c601bc2678c2106f60df439c817d0f021c9c6318c1318de30b422a834303da00ac02a84710f2e18d43538641082e1b1421d8502984301b4713817f18f230d461083431995389e0378c6a9c4b1da419f87569c4701b40378e211a860702710c06d00de06fa70fc63308e13876036806f038136966d287029c3737242374e198bba17fc3848e178da21a742e1852c9c2b0b0c101823a9c2700fc0474e118276116424f84a1085e339a707c58504d21c5c34083549c1b082410585da9c170bec704c5db04160daa20bc06b082e1902703c113062d38160ee83610325380e06881d7016138060688dff83b202c26fec431079d37ee2c38dda9bf311846d44df78a1e14b26facdef016201bc1b54c478c621c3a156c2ad0562311a6f9c81300f137c6365871e9bdf01c416280b09bdb03b40cd4deb8a3a37a62fd85da9bcf02bc04e823b0022017a6f2c1db01ce05226f1c48b1bc310bc1e74dd1885237426efc1dd06c20b141c6465b86c2342a171c65b03610b6e171809b05b5377604481c29a5f183c6974ddb8a1a14b26ecc45308e1375e36086ce9a7f143469f4dd5821e0c4a6e9c461098d04ae0708192824b04ac00781249ba30e641e54dcf8d9a1b9a1dcc08905510ec61d880130771373638e86310b6d372e01f840d07260eca6e4c6ad0e3d371e22d847c9b8b0bbc1b54dc38d4e1b4429585c708dd3706044818d038136fe09d8dbd8bfa12926ddc5fd066515ae38e86e90ad536e622c847c9b6f0fbc2654db58bfa04ec1994db384ea0daa6d8c5150ae936be1f784c49b5b1b142814dab8bfa04ec253849e9b5306342634da78a32009a6d2c6a908e1368e22085890809368628c8517004d367e36d87169b3b116c2624d8189a236026cdc11d0629366607d81b09b2f09d42bb4d958a2a14ca6c9c71705d21a041ad4d919aa217fa6c7c27506c9363635086ba9b170ba41ad4d89823a0c5a6c3c70b0dcd361631183669b07143c2b54d8188aa12f232dc6a10cb535fe2fa8626883301ac20c86409afb01b406380b08e031b843804d7b807e0232192c1d901a60c926bcc51b0ae935de01b808c89e313c46bac461098935ce0ed80e7032504c618f813084b3033401d8258817b072405e4d558282052424681788a9b064c0cb80ef098915262918d54873b15242a685da87370e741cd85da9ae31bfc1d94d6f8dbe1ae425c425984b2017a321c455097100be100802f0c8608926b6c431079535ae17683109ad303541704d6783c6050266ac04d19a918fe03c863f1acb19940f84d63824604ac07183109ac3146c2bd4d5f819a18ba6aec0df0291356e31887009ab31bfc1db4ced801e18ba665c02b034202f265dc391079120fe17483548e4b0e4424583c88e4700941da47218862339a38dc1e10e33037c0a047158d661732389c0c500bd1c361c883b48e0b0e441db46ff872e0e542ed46778e3e1b2c28140b9817200cc14a8676866f) (ReplayFast.packedGroup 6 0x39027e9c2350ab136462ee8d909fa3175c1b24fcf89aa136c5644fcd8d9a14b27e0cfc115b93f2e28c85329aa3354469a4fc986961fe27e3c5f90bb53e8e2c08fa29f8b371c1c98e4c9f870d144b94fc189b621c27decfbd10fe13644514fbd89c2136c5aa487b9f7a136426d887a9f7f3efc54f84e110cd3efe26c84db10bd3ef65a784e111353eee2fd8e7e91073eec26784d511053eee5b484db11013ee62c7869c9f6f134468d4e39982638e27daceaf1827304c36b4fb388aa3ec62298b869f5f085c10a88ac9f033e0441b4f9386ea3e4a449c4df11250c6e2728cbf0d721ac436f831b09053d367a685fe9f5b163470d489389a2135c4494fab88aa386a7d4c089054d3e9e19f891c92370cfc48d4f7d84623df2182c30519ad3e161b98f849f4b134426b89be968b134426e84d716893e8e2c289389f4300446a94f9f867e24527cec4d7109d3e6e36087069f331c3c370853a9f2f0b9c2f786e29b4f14cc1d68da69d573d741f3818d1d56131c2ec8367058a10341d6827f037e3c7400b8dee9f2b17ec19a4c218bc227fc4fa858518413e4e1b988329f23135c4334f1d80fe06fc78e81c09f1f11847c6c5fd0276127a7c5c7030d9a3aba7c4c64d1d3539461cf8e509f0f0cfc48c4f85842e3d4a7c1c5850b06242a7c0c37712113dfe1b989309efb17ec74d440780ee1c7c35184069ef72abc26d88609eef01342524f759eea3dda7bcc88d09c22ce27bbca9909c221827bac4dd09be217a7b9cab91ee33c9c4c24f6f8b022a827b6c34911b5238647089909ed7160c2c08b5a9ed3160c2c0887a9ecf0cfc4f84f6592e60d0c45a4e279b7a389c09d84b09ec709946bb82a89ec31c2c69a4f5f8692234a7aec4690322131a7adc075055137266e484749eb30bd46f54f57873210a41fc4f558bb20d9a7a9c6010a1e16047a8ccf50a593926300850f0b0239227a7c5f50bb53d3638486b7197d3d2e2fc85589e930d2c3fb4f4780e6330c23e83930212009a7a2cd9f1b0e34d27a1c1eb1be13d0608289b29e3701cc78d444f8a0a113c2ff4ec99d92264279ecf3d13013cfe2ee85df13a53cf61b68a389e771e6c19f87649e7317846d24f3786da292a79ac2bb05093c2e05580ad1e153cce35b8dac9e630db45204f2f86da2932761cec3131d3cb61a488d89e571ba46c14f2986961fc2793c33f13e53c961a587fe8feb0d2c3fa4f23867e27da790c5eb13fd3c6e1c980268033006478d4e3188ea11bc1858e309b0716046c14f1f83e602c278ec1f5024d3c6e05483fc9e330e0c78c4ec39ce634d275aceb51d853c662fb86269e2f16fc2ff4f158be6144c2ac4f1388e23c4635686d69e1f17cc2ac4f0d841614ca785c285004a0ff2784c5d50b9e126a783c5130ab6154a782c3331e07076c07381949e030cfc5004eff81a6113277ec5bd0bfd3bee1ba88709df3171c2384ef78a1a161c20b4ef5888637c2779c2e506cd3bc63728eef8de216ba776c37510dd3bae01382fd1b0311942ed4d1b88aa360468d846e9dd3119409e8dbc9dcf370c3844ee5881a0aa26aecd5d02ed362e1b68d8a9dc7005c05382849dc30ef429d4edf8afe3afa76ec0a7004d3b6e09684829db318cc2374ed78e2217fa70dc5e11c353b562ee85e1136d3b4e0e980b09da30b341544ecf86ea219a394c04d009605340b787289d9b373c2964ecb8afe2efa470caef06922382764c37510d93b1e38485fe9d8b0a1415d82a89d8725ec1b888369d8326141ba88608ad7177c2b54ebf8886373275ecae51d770cfc4fd4eb984060b0c142456b8c0216042b54d9386da364a75bc6010ad7143c2b54d938c0a364a75ac36d06ea215a759c33f13fd27465e185871779273e75989cf0afe2742759c5870b0227626aac1e31aa938462538e109d33161c74c44858bd212120d7c371035d03fe06d80fe9d5f160471c4e03857e380a6cfc57f1b3d343e26b8dd880f702d403d4713806e1c4a2b7c56f1a1d334e1618cd29d4f3a9c757808e9d630e4c1fc4eaf8022004c13f80af07f13ab60c684c89d570634754c4c70bb20daa753c09b013a09fc01283f89d4b0b1c0584725885e1c92751c4410a053a862f1860506da1c7274fc5ff0e161a7a74ec18d1d053a6e17a83309d3308542964e978426163c6ed41538b0e14aa05ec5d9066900b60a9802d01793a5617783669abb051c6ae81789d2710b416385710b590896100824504493a462fa846109e6126a747c4f31ba53a361b687dc9d1728f41b8886090f3134443c4b579d163a342c4858716ad3a367458bbb0b1a2d7a745c57f0b0616045ac448588a6121243cc4df09ba21e2744c37506ee244a743c5fd0bf60f32738c98106961fb224bcc271ce232b202ac5fd092e0cd2015c02b00a904c60a780dd034202dc0984d77818a35da742c273054d3a0e22d84c69d03077c09541af89aa06ba73fc5db0dfe37ce28f802699bf0e4466f4d0989ae3862326c2031a11015605a8df300a904c60e3864d026139f629083ed0ae90cb6039804d065a0cac69c85db0742009a155c2750545022e01f808a839b019c06e81cd0555089e29c82269cf706d40464e7989a211542374e778e12134422a8e769be337c4284463f816e18fa73bc6a708dd39d623585da8ca7079428441a59b8e0eca07fc031034a03fa324c6490ca518ce31985fe9883))) (q (q (ReplayFast.packedGroup 6 0xe9468889c113b306cc4ca49c1829a0eb41d28d1113823d922e5c5cb0b823b624e0c14d075a0e9468881b2934f39e423784d7144d267e301860116d91cce2ee85e70a2239bc69a47298b163642393c5eb0bce287232ac2d11b9911fe17d83648677175c28c8fe0855b135c2688ba2852f39c454b427789ae134456441b381a6280c19d88e481a70d2419f88ba81730d243ea40a9831201bc8108e5f1eee411a00cc27f00320634054861d06ce0da42ec82fd00e2132c1d68e0a81533aac75640978692235200cc14d017209fc25483ad074a025c4e080d3002a006204bc3a5075a0534688827f017203cc2548531012e174c2f285f30c2a185c30983cd0ac2267c1b28367014e09dc0bd8185031237940d98017024e05dc029805b055a02c405489851f4a11d414b86ab0d5a10d434b8711086e17fc1ec89a08153178c80a83070152135c23a86ad0d521c442ff9003206902a679389d8812f053413f8cf1134e176c82382fd0033012c0268097015200640938177089a1954208414d80da01cc04a80a30e4d02e670e827f09520eb41d280b91382034c025804d00a2025c054814d02ea113439940d3a07a411c1b28617134d02e613f84a901721ca413f80b913160e941d68e1d207a411c4d385e50be6185430b8613079a412c1b2817b030a09dc69381c308fe07f404e80d307fb0ff4208447f83ca07d405889851f4a0a5c21a84370a121b1436386a70e1611bc2ff845513890a5e1ed8d1b131102e61d283ad1c3a344479d83a5075a3874688827f095240f48238021134e17cc30a86170c260f342b0899f20960d9414b8243030a09dc69381c3206606740fa82df01720ab66418c911916315c190847e81730c2c62482ad017230a2693c07f1b96103c21a80b09a230e0c2fb899f1d351ca6025804d012e0294394817503f927665838b8516de2d9c221833c9393135c23a49c19e1a029a399c4970e65269e010846b2041267e027864d0ebf40f41b2475d899e2dba053c0a7208d1d6e037801d1fc10cf626789c0852f37940a480ab1a2109fe13f9023075e0e9c1d4833d133e11642fa8d2320421d6c71090471cd20a5c3af475b8eba1d6c823499f8752408c19e8953134e390c4c1899f13b227244ed89c5205626f24e4d00b12ee41524d3c9bf1372269c4e48fe5139a272c4cd83df0bd210fc74f840293b311042218996937704446938e130381267e72189bb1356270c4ec899f07be10f480e49c18d061394799440589b217fc38886cb0a0611044c942979c8627044a9899312e617ac4c485ff1b221c2438789910d1a18c44c1844107be16dc2028297121141562ff870913221adc4c38989197e0f7c4c150538a2216542b449c18c0618044e049778bd617a44bb50519a762602827c5eb1b2109fe1778d9a814f029c13f504da0620d9c7ecc1d7037926a62c889a89c87136426789a4867b408c1d783a71fb20cf422c85f52042390c71090469c8739a479d433d9c863f641d490450679412e1b3836900e240f2721c3a91c854106037807106d13f661d489530bc6348c8168e431fb23fb45698aef15e241045544fd9a0163f62721c9530bc63fcc7ed902d15b22b2454f8adb126e2a3438f83df087e1a8c721504988b23d3a710c095013e07f47105047a07a009c0c48fe0a08b40440c490111fc606140a15043813a13fa80fd01f174541061ef8e0ea07f257c341895ca07b0bec17e8026a07717ac2f489f4a07334441b4809b1d4e07f40df4fd9867e3f6281bc11120650cf67ef833d1fb140d68178702a0673f7c19e8a02a06306f40e080c703f93f667ec89f713e227d450089ff088240aa817c6030c022ea2816c6030c022b3a815c3df203928a6301860114510cf619e88009dbb17a42f58a209c1706341f586150c3a382c76e8d109fc70bd41c185f71fc60ce2814c2f51e320e0c2fb83650ade176a813c5d90ba240961c18332a047116c74e818d099610ac8114c3589b230d2811c3a91d61408617d85190bb5407e2f18fef176e2d544b18b1d07be0dcc21f83371c8540762728f33197d254e4a9901b8b0616142bf8954962f110421e8b16a00f11048035003a00616142bf8970a03340642c1858512ad40664b7859116c124862c2857f1241405e2fd82310a26156c2aa4d4b8bf6352a80acadd20270cfc4fc4f898aae15543ddc431079119c617a8f888537178c381871d0cf619c4187829b00ea1eea808c2f507060d9a807c2f507060d92806c6031f55402e17a83830bee3e22804c44100ee1012803c43d16514016576858b1279400e5e1858b12dd40062f98e7e96bf009c17d8e7e92db085c67b495392a62d7c2c8896c9fff136c26c887c92a716242c5895297771204358c6b10d7125965dd858b0b0e25927fec2b10ce92eee5dd858f12d93fee2f38d909ff305042524ff786961ff25a4c4d9099e2d2244ac4db099e22527fac37312753fce1b989369fe30dcc10b8f509fdf3fbc26984cf16a93fbe5d184d91699172633d85c9061d3e267c483649fdb0dcc4a04feb8bf63fa628f85da9fcf3f9c5d184d511453f9e26784db11313f964d384d3137d3f8e32683649fa717542e88fd29fc30dac1b382c504fd3f7e19f834b0fc90fee1c983fa9fbb10f42814fdb9fb22a7c2698ac89fb3133c26c8a9c9faf33442ff486790ca133c4334fd585ea) (ReplayFast.packedGroup 6 0x32442238995041e05ec14d420f9fda133c30184b3051e177c1078cd1042e257422b8218841f0a3c2e3850f041e2e62668c4cf0c063fb41478ccd8bbe3d4214dc44719220dac1338995099e180c7f6828f12820a6c1738a02992307343388ad2852717f41494671831a0d9c22d8e9d0c463822223cd9b03990f867f1904508b236e42469028863717f469b428f8b1e16044b741cd851e00640e6831b131a0cfc80589fa8637006480582ef13f60d146ea87f8851f073400c8ae4839b0a3c49b828f07c20c6c0e680a70bbe2b64564898b09a23e121f0c3e1039a0a3c64885f50ce2111a648c383088f0bbc4fc834519990f8656e828f839a33f4223828f07c224242fa86711f3d0f861c18f9f12110a3e18d8447039a32442fa828f0ce2163c684428f8bea19c467e8991014e135c66c8455205a17d44b985eb0a1e163c2ef8d910bfe3344384828f0c723bcc1f04cd98bea19c43764c918636135c223838319220cfc69589fe992307340538cfd0032163c74f46ed9e46262235cc3df0ded111e4a081cd088e0c6a241c6b516d1111e577858f014e135c7238ad287c7163c2ef84470d3a1c5c7a986f10db616c41448f008637073455c831b07c5111e76686f10da21b946fb828f1e010f8e1f185f50ce23dc21f1c3831ee10c6e55c81cd0bea0a4c18d43e18d6e1b9425d8f0109c6164c313431b85de27cc1a28c9085270e0c338420fa05e177c107850f12de2ea41b98cd8841f08641b9903f041e248a10cc7030e3e3ccc35e86831455083e79986b8839b33f40e68add126e2b6455e8f831315073600c81cd0b1e3e8c49e41cd9c723e1c7c58cfd201607346848f9e839b40b426b85df12121d444c8899312e625dc4c389890a1e114c272831b19a217fc6c883e107c60a3c10c820f05261c2438787070d6e1b9431886af0dda3c042db84830b32111c0e64e39803225947c38f8b19fa063480884d70bbe38e46848933127a24542f484530c02143c1738e6f0bfd342626b85df042e0dcc6848f851e4138e64c8898708a638e27c5cf8709ae33f45638aef1282265422986010b020dcc70d4f8799fa2ae4555898512622ad47c1c5e9042e163c668c5ff19a237da761c45709ca11041ef8c288d63115c35884ba9b1b36342014017831a116c00b84cb07563b0a7bbcff31315021604281c29ecf1b346fd4f3385ce17c436f4f2782f606f234cc6990dad3c7627284809de705ec7794f0d888237c2766c50f0b620a2c1498ecd1e0125967d1896499b33364341429b842e0a6a780c50f0ad13bbe1b989389c1338247f04ed98c023e2a761c3eb20793aae0868085038139962218e649d4f38cc7774e9f932226244c68985099e391e22a8e388a7b14442f78595044614f200bce430eb63f841b583670022005c01082c51c1a0e1c058845b1e39390e27b83e709911ac635884829c27391c2b34e0b842e376a6fcc17b0d051ce60c687389bd306348264de58dfe0ed2695c5df1f09349e34186b50d9d346e2ef8f529a2310fc2014d0d8afe161449f401999fa0062666cdd50fed32466ea87f099070d0c48a4c5786861f924d4c9a90a0531262318f4e9853133c79984b89843118c2ed4b458d6a12ea514c0f30625289e21e8a159a5639e24d4c6cb0df1269e220843d1529253e220843d1609243e50e86ef807e07022d9c45709ca3432202c4410b650cee29e827f8d821bba00cc90f132a09fc19d818d0032243c4a78e8f202225dc4d384e3080a260a4d3c18d098e1764514494f9316243e2f1827f00320cec48790191fda253c55c84d715e22bbc554860108821a74362818d1be2140c0f284e3037e3aa475384c8929f243c56e49198726245e21583f8921f0cec0c6801904fe3a3c808890f1e4e245c1b98f9e922f135c4a985e31e023d9c220833f1d6618046f881e5037a24540798c20921f0cec0c6890e8c6717a43198d04921f404480947b5968a1ed219dc33b0032262c48b89891c86243c4c1898108aa246c1ef8990922f0cec13f89848677402c00c8a15168a0cec48c860d06e6245c4af896f12ae252448fc45507be246e21e894f08dd245e1b9891b06e618345a28f87067e115448b891f087a0f7c4d3894f88061a843554919942a2d1448c8ad32032403248ccb451e462464806433b944e253c19d89a9203e2ed24d4c94f067626a250ac27f16d9246619f89190b22160c48f4919942a161448c4a2786e63e9c4b149a9968a178c38f86ad067e39e4513490f9f0626a44874b6988aa1bb2514c9611fc128760de81c1018e023a4e0c4551999258600880250765253e3018601173d124e24985da8f6b1ed426c84cf165d1ed659884d316d11d662df8e1a8b97144c6f4433b8676160c2c2894e86772d4c2c88960814f13cc6fc40198b9626542e58c290032029c74783ad20220cec0a683a50eb21ed43998f648b9730a400c80a71d1e0eb4808833b029a0e942e581b2814f053400c818d075a0e9405389c1143a30a439985cb0eb21ed44ca475988a211547a7875920791ed67d28ec28b97172c801902f1fda0ab470d845108aa3d3c3da903c8b97172c399c55b0a65172e19f90131d6628a426b89fd13ee172c22a8732985309fc4c2827f143a2db67938ab8943b05341d683a51a2102a67f68994814f17d42ea85d70a32144c05480a70c3a0d924e0c14d075a)) (q (ReplayFast.packedGroup 6 0x2ef42c68b60a16309e4136801680af010c02b50ab9a7208f2105c28104fa082c2ba4e698a2a15da3c1c79b0ea61e0c855878b009e01342f4833f0eca39a4197909d066a1db41bc85d90eee1e542ff84430e121c3c33186b70c62428c41f817b04ce42cc8588792a1670144027857f0b5e164c2ca8f0f0f2142c62bb857b0c4a0f6c65f84c70f0d3a9e22185871d4d42be3538692a15b146c6cb4e0f8b12383a6c2c5d30ba206346c28da8a15742ac3cd50a9a1521cb2855c753067e17dc3b250a986961d4a853c3db0ae937ee10b8dfa9d47136475150a582fa1a0a851c2e906da0d5a850c4df08e9427e38785fea13b013c026909b8bae173c19a4e1f9c3e17fa84cc89304ce0a8a7c9cd9704ea3f42780cefb132934f62c08d3c9127160478048839126220a7c0cf931f013cfe2f18f3e9f73177c7dc4e178bbe385a84bc4d30e0542560208d030245424e26e8d04a12301041d9465987ce13120d7c4d508aa03dc2388659035d423e8478bc30b122d82847c57f0b062d8a846c03f008206ea845c57719a61562844c13d0942411424f50139fca404a843c133066903162fd82311f11023e062808ea0cb02640fa9064a10b40544c550838a66145c1d9421998ce0862806c4d1201942062eb85cf066541fe115820c89e3131426584f103be02c281bd03d206d3f8e1d78fe2a0fb116c22f819aa0f738740888e20a06f330c81b8026a0f3074c0cd41278082049a83bc2f9033541d621d83f9004d41ce0138189209541c617a831a984317f4610506f820226ca4dfc9af1cf226fa1a3c0b9068d41b645d87d5868a1f5262bc34d18ad41ae4c0834911a13d7e7af89829e5b3cb44c4501d899e407252bd06b14da134c52b506b899e136452a50698b2216145524d818bf236026d6c69d09c636b2833c06f00e20daa48dc91b16f2136459c491b89ae13745aa4337887a135c48d84030b8a0cda832c19b037d418e7f28e3ea0c324c426b8936a0bf135c2844ebb83163aea71fc4611c7d417615d82c10aed416e134835483b7076c0a1505993de0d143f6414183b6039c0a0505783ba066a41fc36d107d41561628284a0a30e7c1fb504d866a0cc40f081429dab178c76a5047859208ea05cc0b90fba0d3445a5045885e0f2a81fc2ed1c7d05c609a817087f311a40c583f91f63245c26543f9898a131c1fc818b19f507360e68fb116dd40e605884f589ea061c26350379f4a04240c480f1037a058c82650358bf63f942ed50339fe2176a815c3911fe140a64c390238692235a04bc0971309407e19a80eb0bb5276e4bf826913b5404e2fe8d809fe7041c0134ff185e20bcc0134fe3874e3f8a7f2c2f71fc93fb609981709fcb0be40134fe3823a388a7f0c45b099606dc6e34fdf89b23f7a0ecc1d920613f7e21e85089c47388c18a82f1004d3b36766898a923f160c48f41b5836a039c0b74fc3830e07cc0de4fa78bfa119417c85da9f4b330c013810908f93e8e0e181c103e6066a7cfc13b1f1a127423183ca9f1702242084f8782760cba7c2c10f062d3e0e2ec83309b27178c6c94e779cee34d27b6c43f196d3d9602083b3024e0bb437f4347932a23941a388009ea735a42084341940623941a088009e4f061c26540e381c603942ed4f23813a02b40fe4f1f83ea3c7a0ecc1d903793c860df8169038102e61a580b881d303a42504ef38692238a766cf6d15b92fa65f48dcc9d7711a42634eb38b1236424ecc0d313b13aa628a82750aee3acc0c68ea90c4a0da2759cebb1d652bde2218b1715ed3aee13a8fa89d67145413a85770af610b472a46218c42176a069c0d31ec925b61b9896c9d3f11542688b449cdf17e42aa4d678942359c24d4e47951227bc09787ec9c730dcc4964e098a1e38f2633cfdf18cd37de0c684ca84bf157412f48b3842e08544594df387220f3269ec50f0acd34de7598990957711542298aba9a1316547704b45968a1c5a327cd3d1bf5111e1c3818506cd083e2f8864e839b115422b8b66803316541f14017841e006400b81cd05ea0bbc1f0cebb1319083e805820f039a006400b8eba841f005c00c84471319073600c8ae5002f073400b820f05ea40520e6c20f05de262c00bc20f002e07341f082f51d650f8600b8aee839b005c10782ef1321005e00b8d09041e0bd40e68d2320660bd417789731a460bbc1a287dc802f005c684850f0b02180410782f505de0f8437684cf1f3e177c7f843e1802e342410782f505de0f843764017841e0bd42ec818d039a36a426584f71a6e0444819820f05de07342ec818d1b5213dc2658d37022213e43c485d30ea6005c30e90389a1325046848fed0a1e160430085df042e3f3438184cf15a6083c2ec81cd05ea3a740c684cb09ee40dc69bc1c1081a3ac2684c20f05de2652147c4d316a5083e147820f2016405266cc5f91cfd334628e8df299231a94238429b8a3e08b42ab428f839a083c6cd898a841f0a3c14d820f067e402c4ff428f85360a3c10784cf1a56402c7cf46719e4e1a0a14dc671039a083c223829b1a46319e7e187dc8ce3402c338475b8bd23642338c28f041e111c1f0c977099e261c272905113250a6e7348e411a4617f43ad900f07c2082c08d86ff208d0a3e805828e8527319c383428f839a083c22386710dd9083e1078293039a083c6918447043340cc4ca420fa016) (ReplayFast.packedGroup 6 0x141635e86b70e3e1b140d585049f1f13cc7c746398c0a0bac31c515b89e638da831c4f3205711846d74e3189ae38c206dce9f0baa36da003c0db000d3f761348d8a9de312340734edf89b23f720a3c48d028d372626784e50ced215e3008ede8a8b0eb4831423f8a8a08fa419c83306de215a408c05120551f7e2f08dc887370e6c1e447cf804200944b08da7076d041e08c810719a10ad63e782b501ee03ec3ef42b5902203d44d842478c0a3bc2060c2b5048e03028acc26920a5455e38185c30a553e661de8f991a6945560708194a2a7031c8a8c03d0119395e1cd83cc9c5b0b9418a4c1d86ea36425a5c5830a1e2c5e7168e3c95ef2bdc58b8b4a983315ec153842d1cad091660e824b048a30628a7c587216d4536012827d05060b1c73e514b84ea0a9a8a4c4410b5d37fe08c8d2c98673fc418a4c318b7e16ec26f8da48aa714741e28552985f137c07b8da4852301cc2158dfe85130a446198c2f051230c283bc2f520ed437e2e885d90665363628d85150ab920c6269858307be363486f414f829e20c28a3c4a71b71101e1bb8591080d414e2bf9052a28b16542d75143895e11f28a0c2750af544fe013852304f63a7a7e7c11f1a593a7e1f7857a9947047c18a4c879f9e137c26d8b788ebb0e8c01342ad855a1d745bc42958c06178474f4291852a328c1488c88852b0a541468c86a27b0b0416f513b807e3c6a89cc3e91af144de7028c550cb544b669c823a9bcf017c6f3912c9a9303546a4513581da03bc89851338c3e176a898c54b0aa2176a7e9ce6b07691bd617b8fd31fd5104e20982b90de935261608d48a1f7383414240c18182015a2d6c4310b591a3e12b868e9f430b04170468f8a8e379c1e5466f8096033405843bf84a63e8402f4227826e0cca004c539083a1a3c33783bf0012089a62ac07d0385305623e8d2102551fbe3f7898306962aa2486c45921f520d6897836f12f520c660a815118a91f6e28685408faf2ae443880fb13291f267f28dba81f31f243eb883501f220c23ebc0f501ee24323e4c7db0f9203ec3eb512f86e60db44924e8d9d1a1fa2896c013079544ae09d84a8a25300f40944ca5808204a2642c03b00bd3076642824f1839221e1b581dd06c920f682883f72236176a3e7c7cf110e03e441e4c7d8bb60d742bd4c7389ae136c4154c5d81da064a61ec8b51f5e2372098cc73194a317463e813118793f1e22c8fc68e9f047470e47478e8e1d3c1b787429e1b043c70e4e1389b23c323b9c6050c021dca3d9c4410a111e96635874883ef31dc0fb47718c0618143b847a38f661e9426787a28f67134c26c87b28e8f0db41b987468e631cc41a5875689730f7c2c18e13097139262ef8e489cbb01cc0388e5ca24f174c2eb85528f7f161c2bf87bf221e1f12152c2e10549449622b84baa24701b403882a0a243028404f838ca23f0bd4833511d80e601c42bd4dc580e201bc6e250e98be6146c874511b804a008c17f51198a26154c2ac855b0471159e2c186010bc6115c1ef8f330dce159a88bc6010b06138434e4fe98be63fa2771c2a705523b8c32251158bd23f5a889c02308ce444626590cb09893a6641b886f1d3220a27e7c88d09ae228a5cfc4db09ae2212433cfcf10cd2d265a482710ebd2d26013819120950a3e5a4828f173d443e038807305a90aae13a82ab221b0a9c064808c912b225444f84d5173d442e1bb84db0d3944262ac8cf30ae9204e129816e80f7204c03d510787d215d2811d023158d44162868416a207034415451018b0e162459e4ed98b023b6287fc88d01f2210287ec0c903850ce62fd8338a1f735b42524e6f8ac639ba87cc51b0aed43de28d90f58b3e15da879c2d905511ba616686e883c3038c013414386620cd40f0901f1c82050a7bec3831ef943c622d847d1d03132c74084c4a1df370c76350ed84e20daa875c593083143a62cf85528e4700443914091807a0242809d013004d3ab61f78eaca1cf17cc2cf85549f773f947dd50e588c24142871c3d5215e39e2870c93b15ce09a45234f4188b60bd40c88f409a0f11642fe813b0941023e2f484e51a0d00de01b808e9b5711646d54fd79fae3aba689cd0508a6344a86fc4570f4d3e0e2e88f8288470b1c14243cf88460f3a64cd0df048a093464c50df9912092464250dd84620972607c5e109be1a72108c2110426274a0acc7bf0e96085c3b0414f829e056460750db803e0ed286cc0e30241313e706827c8a9b07741b0854c9897313c1e98c4aa1af10ac72a50d59c1a342a4a1c58b0b0e250a869c0eb029143461ed84c4a19f064c680c00f1a0143361758356a197077c0c9414783c6051a680c02307690b0e012802305fe1bfa11cc203058608e20edc0cd057a0b820ead03103aa06f2073c0e703b533b601c8d008f970c2c0aa81a90f9505160a38145013233b21e8c42907320f42431c7f303d6218a864c41f0826140a399c5130e65431e6ab825aa18b037c0a2423f859608fa861c9f1067e260a860c13b02ed42fe2eb8532a17b14741e285569ea3161c70cc5df1c3216f42dd8f508743175426384cb0742245a85dc42b07ed42e62ec85d3093d42de7eb852e8e031c0429d4c41988217fa85ac5150e6542661fa84c49de30dc434e46e98dd2426268ecef10acd06062798d748007347425d400180ce00040018180a167)))) (q (q (q (ReplayFast.packedGroup 6 0x1b042218b0313622df45b5899f0afe133c38e8307191d2c0e73c84d7174e3c5c23746c1973a39e45b9469196fe2e944ea8e790d4a3c6434090a314f514fe29f8b030bce0f5c2a086c10d212c0e4ee8b85175639e435286811e32428c541453f9f360ab41eb86930d221a9c360853f0a8216542df846f1705267658189a11f362672581d1c116062c545928b230afe40341b68f191471470654b8f9b8bce34d47cd8540a0a30e4401d804b012a02747f283cb079208d42a58c20985726044688349152d01ae032806b185534c625f842b20a112862fe84a11a62176461051bf87be3eda809c5df0bc22dea610cc212025235e4fa8ac70686235a8dec19701e146ee22b8aaca19b0dc486651b98bb646de2348467004d1a2e1b889df0d1623028dac9fb15ca0d0c46e51b3905221141a18870a3630d0c50051af89a614442ca84b8a35b0fd481e51ab93060dd442f51a986e20db442051a78ffe0d2c4c950bb9982096a829c4af1f89379e2fb85da9b0f148c139857698bb06445c5c46901e11a3e12b868f0a8e00946f3809b04750d7e0ee835f18b926de290852320ed20f64db90bb02761484729857706ba20f20ffcd351b0e414a023cb8b03fd0116022804718b10786025803903c13de67bc84df09ba21fa2bec52107ea15f20cccc5d033202948898ff081ab035422651a584ea39a28d1c5d91b3546862e985d70aa9022e0458410a33f467c5ad859112d1467e2c7858d12ad46762c7858d125d42be68290af07a9466e28885cca0ff09cc291907ea33309cc106439b8736156238ac45709ca1c528cbc22b04c126ce17c89b2a32b09cc291820ca32715846ca51858b0e310a0d7c1eb035d25f6301860512f945ce2ef8587048d43fe2ef8ed8a1b71a143548796a19b11543028da4a00f41746b44fc9888216da7c8d1471a0e0e4483b4f7b9fca009c2918e409ea3177476c4efd8b1a4612761c00d21b5374e1858f5098831fd44c44c0f885a0fda3f1c7e310b52ece6bb82a0975b08ec70a82bd05412e46011801302512e3e09e80f0971741146984003800643324dbc4a320a212823f1c0fb14c91f4e6818ca48c6b02d431a40f58fa643fc07b80f5136d1f4e40a87d301f61f8a5c4c33f13dd2cfe60786c50bc210f43ef8509035238a241dc4d710752cf67bd84df1f212cee41b87cd069621c258cc5870afe2b8258bc46109e63a3c2fa8d73093d2c3e571858115d92c3668091109617430c5544b099aee096a165ccc104820b2c7344afb8ba6128257ace35091b12346b98dd28f772b9434ccfc9131910be2e985d921f50f362eb85d30bb2383475c84230aa90666076819886530ca402884a7079233cc2178d9d079a1eec2e983bb0c4e464c1d58d79075e1a6457a8b1d16122c6488a8b1a95eb2d5c57a8bb516aa2ebc5db8fef07be143c65c8b1695eb2bd457d8bad171210fc2f48c4095f72c2c21f8b8b222a2eca57acb3b169e44545a9469995ea2bec34c84818bd2115c27284810d663b5a34ccb0d16822cfc59e84431d5e1a641ea4b0d887a2c2c5c88b8f07be0f5437b868d0d252c2e1ea86930d2e1b443878efc95f72b1c26784e515f61b2676f843d0d912bee5b184430a061b2636483d49063139421e883095eb2bd45958b11165a3b0c57e4af5899e2d5c57a8afb161a401c0474af595ea2be458f8ec316152bd62878fd70a5617a436b8b0f15ea1a8c35c4329894e0f2421787bb0ba6189c02884a70f760f2405180af015a10bc8b984a719e60f242178d9d015a0274057805123260ebc1945193815a02bc051903d1fca0e3283bc105022a009a194c47b076a00ec01f919320ee0ca479081fb02dd464e1c682ef030545ce2e983ab207a3f941c686269f7704cc7dd51698b1a45ca8a9c4d708dd444e1f591128fb7179c3ed43f980420fe26ccc4df1b31439e06a91688aa717e42a943bf819a0efa41ac287106942f606a913c8f4b0dbc3d241db84a6076a676c15d19d9407e28d90e69a0f129c68350098bf242f20dcc1b922a53d966818f649d67179c75943378bc20cda2e6c5e10b993fae17c901e87c718041f14f3389b640221fcc00f07f106d607081b48033180400c4ea58bc63cca513c4d7144d36661ba8d989b471cc43cf4d7b89b2368a48fc4d1123d337e17b8fea8c9333cc66f8410886315d42bd84311d49031e0638d7a83071bb456940ff8306192407f4e7b818e39ea8c8c0410241463e01f8393081a0ed205ec5d10179463608d810919a1462e3fe81eb10d9462626c90eea30f045c8a351858bba1c0c6c886cd0b7a38f2363cedf0d8a1b1c368870b1dfb3bf471e518389ae1d646c851818da2177426c8e3d0b1a170c34e517f89e63a447ab8d9c8f6713643d94cbd8d3232f28bec50d21263c4471e412f825e316a8bdc5e70b1e3642364c6970d9145e66c885ff0b8639128a4c589229145de11a820c9ccb135c7324293852617fa8bacf0306cd3c162fb901105ea0e0c7824b4589aa05f45a2517389ba370a617c5e1185d45c607b8e1e99eb177c286858d19ea38f2850c0fb214145be4c9916d940245ae19f8af0a2d3109c226516787de40e62bd85790baa186426244f189e20fcc81c51658b3e35e28b1c18d14392c062ef85e1160145861f78e8108d20104091515f81a207f2896c27b04190b261998335059244b28aec50d1c79) (ReplayFast.packedGroup 6 0xa430c80150c2a1ea43e48501005218745f884f31bc22fcc02484f909ee443c28a86051b6239a46008c09098214cc13d8279057210742248bd50ac202c45fc8067039e090c0598413012600241f28be507020c6412040298c2a140428a87c90f5200a42308e911e9e3744266836305a900a630a899d17e22ff428085150f92015c6008c09083e00a202bc0150f9214043d48615133a2fc45fe910f0a2a37f45f9841b0c2600a46d78e9f075a176413d91b880531f2428087a91eba18545fe81d1221e14542a8844912c22fe42be8029007e00ec2998bdd179a2f142b08065016a090c02b80c1055e2f9412a8bee8c2b140428a85510f921ea42dd84a9096211842fa84f31e9e408417a82cb133a35fc2c98e3502ca14cc2b0825b059a188c30485c50c0e1c2438786a70c6211bc2d88b048a031f2458a8afb10ea18542a8850112922c7e08984b08c2b1f2430a8b1589e6154425487c91292146c2cf8c090761185630a85018aa21f242808afb8be6167c4ce86268a0315744a48c03095212c42fa90631c6a38dc224816317f62f6c280908490eb1ea43e48f5d0aa221d4254894918ee43dc13d857c929315745ff48759eba118421d85490afa0bec7a7457d802a46dc84c80268aa315443d48fcf0afa0a5a2a8c55115f5185669687a88aa300542be87c908b615446e387890f52185428a83a7207a3d3c25746158f521f2422d87890aa215f46e38af90726367427984ae8afb1f2422d87890f522bec30a8875152e15f457c8949162a2a4257cc015076a36dc0c8913e92931ea43e4845b0f122bec43a857d151a18541d18af88afb00542f9851b0b3e176c17d82fd207a3c6c2be8363099521d630a8afb0f921ea47e783ab007e452c58f8afd13422c844a48217178e01dc43a818d13752c7e3d48fcf0c2a26045478349067e2c5446889ef1efa2a4257ccaf90892157458f844117f52c5630385c31c8a34d2581c5490bb5185630a85bb0c4717fc54b46158aa21f244f48a89002a1c1c35787c90f1215441d787a9074e40f457d85c50b76185413d80271eba31742718eda8c2b00543d487c90f120e9c1d7903d1605154600a86150aa22c543e4878908b61ea42578041072640f4591818d1d3a188c7a34b23802a1f243c4845b162a154425780410f5218541c9903d0c0207e45ec8b2307de3f1428a85db0bee43147238bd28c2b154458a87c90f12116c3d486011b3a37dc26581f9032212bc5ec919105de3f3c59185490c2a176a2a4c0150a912c8e8c58b1a8aa32c543e4845b0f5217d42798e8f1b3a063c591803d164a2bec8a590f70a3609e42a84b2589e617d471a87191e323a4c8074b23802a3a3c0c784f31eba36742fa80a70f12116c09082ef19b2394c71a80270e3238348074b158f92116c57d8b15099600543e4878915f626dc3d4845b162a2c8c2ed836320712c8e3e48b150c2a367258ac0150f921e2408a87a907ea41dc81e827b160726741b24afb8c022a4a311c01520960dac3118e0c93d3129c6e3499f8b3e42b24cec7a9070627bc54b833f119733f44c047c98c062a2a3d4c60514711e6e83c81c28f2b180c66d4793802a04647f94791804209c483c478b81a20aec17047878bfe311c10347838a2234223bfc5bb0b8a387a3bdc4531e711dde2c6804e8edb176457d463f8b061ea229fc11d0a7e366a018c0310c7d1d96272837116891d4e22a8c2e8e6f3c440a9472d8a1a12ce22985cc814b12cc1fb40518afe335a027c603212d01362c69188802b00543a98f3b213a013402780bd065e1e6c85487770f2a01443c587831a0e36fc3bf84e30c4a135c69d8f4b0bce1e4200acd6b0eca0c4418b85d901e61e6c67e876d0c0a1e5405280150bd60d143968f850f7a1cdc0c9877f06e2137c70f8d9108aa15fc2c487870f2636dc3bd47458afe45123a1c51b0b3e3c3a377c18d0dde36cc8d68df68ddf17648db86c184f60daa34dc0410ddd1a4613a8db306d2175c30d8d968d1f177c77b45518bb60d8c627454f89b636422a5c4f71d0514fe2ec847c893315d42bd82c7189d10e6162842e87fb27a41a188ca877f385474d42898b2e10e42d742078b12318a0ddceaf1b9e34f20a2c06f1da501860dd80170335012e1c8803b0096081c1fe8145046208d402f8061012a04cc01341458d1e00ec1c8820707fa1a441448145079205740b280ad21a611f2144c3bf040e0ff41c8803b0d1e012c1e3848f0512153c31780990e310ff601d83911be60f2c24c8495015e0274317813b1a720902103c03b07221a3c025853f07fa37cc1e580a3015e0904102820720921f3a1fec3fd0a7e0efc01d83910d1e012c34882890146027402f822d198644c46619077065211f2144c3910d2215441e48459094e153c08b81051a72009c038806d05420a243a1874b067e1d121fec53f077e00ec1c8868f0096018434d862f1aae025404e8cff07960f242a5822d03c2153c39283fc8a9f36e434843fd87220f2c1e4802708ca152c2a78cff0d820ff42bb8eeb0552334a360d135098d1a4673583b687fb0e441e583fd1fa514fe01d90510c5e012c01d905100be08ac1c882311cbe0be400d8df30f921c84610850b06f211943478ce30796411474383bb0442014c7c68dab02d635646b88d2901e23b546ca8e4b02f6267429f869107ae1a4c34b86a70e1e)) (q (ReplayFast.packedGroup 6 0x42948518a8906f2341c7c383bb044208c43ed8a908fdb177c004858709b61c7c35e81171b8e2a2c852918715111de614b87ed152a2a3c2c3805710ba1de4327854f0092002454b81f9151a07ac26d8d9118fe0d142f4855d13de34a454482ed023e042c60ec4591739153e02b80490a9e2a3c54a858710ba002454b8873094e347c5448a8d130217a426d8c1c90e733f4738454f80ae193c024800910e6129c5478a9510ba2a5c5448a8d0b0e17a42a74d09822e34a2439c297152e1fb41a2887299ff416454b43c98b3e0f22675c2691b05338e1d580268c4713cc3114c4f85ae0b64058464f8c9e28e21e4ce7d079243a2610c09b19d5269e6718a96928717cc2cf86268f3713ec058445d9b8e11f422f844f8f360702047cdc708fa117c22e83b519fe00fc3cd40578092308402b8d09189e005c6618d2302222a5c5448a8d151617a426784e50bfe113c38481e50d6e19c202bca95184234240248c4f002e044470e8d230012250c5468a9715122a142f484d9134e36440478e391516015c4c0450789ca141a684c0491842313c6918111151a2a5c54485e90bfe1c2435b8d09011237040e08df9151534265428cd909b2269c0478a8a99b3063439c854b0d223ac2661c3ef0e7130863bc8c2100922a3c6278cd9198533fe34d83b499b30124088845b08be348c66c4cc39a462a5c79e8a950b0e330c1d583a319c617dc57c85db0a1614ac36a870f19a1338e4f7833f130133861d5875c99b7133c0474cd99e7a2a542c382971986317454b800919a22a34545892d0e12133c7dc4cd18bfe17a45444cc3952e00245448a85151a17a426c8d9093373f146ce4997933613644cb4c638dfa086c3134c5d81123e8a627cc21052d31261308d5f04b9311e15182a701920b82619c26104ba00ec6af4c219b1201220eac14103a919be12e866f04c10e6e2ea85d90735304e0ee8fd8828b03ec1ba87de802b00540a244a1802a1282601c0152371300600a91b697fb005461049b7802a26da5f8c0151f212f9600a8f7a97b7005483b4bd5802a3eea218c01508612f4e00a918c89e300542784bc7802a30ca148c01505211f3e00a87ce974b00546684b9d802a33625c4c0152065151600a8544884300542104b7f802a44ea5bec0151a911d7600a875c969300545a44b6b802a40d25b4c0151b412d7e00a8eea8ebf00543af4b25802a41d2591c01520e52c6e00a8f1e962b005481b4b13802a3c6a582c0151f492c0600a8ff095ff00547f14afb802a388a57cc0151fc92bd600a903c952700548004a29802a2d7a502c0151b4d267600a8f469333005473f4975802a37ba322c0150c89253e00a8e00929300546fa48cb802a380a43ac0151af90c9600a83248f930054670463d802a18f2058c0150161009e00a80268aa30054661404980922a1a20dc5211891041e07383328093041c5808009009215445478a95152e161c3e48d910b7e33f420d898090e735ac4f747c9820e012442e837511951b7e04382a68093012408380a70dbe134426b8b128dbf012408380a7160200245478a95152e2a2c22a86df1302106c71c87c915260c1c1848e6d1e221e5a20dc58708351f2613a900f17111b7e08385f50dbd1ba617a83831b691b7e1778dff1ab10f962a48d9680932a2454b84531602041c36f8a8f0aa217a402483e48dbf2a2436f8a8f0dd2041c26884d716262c740c685e90f923f5c58d47c99b6e1a6c23383b68dd318cc54b40498092387a1f2ca9510ba26041ba83e48c9f0dc442e46238bea2bd458b455189be135c43945018a1a17b43274107952e041c54a43e58b0e00246c885bf0bd617a46d28a0501e6374c6948998820f2a1c58083e514722a3c3748587020e140431185508f530fbc8b245518b0e00243818d910d5216fc2388d6b0aa11406280862389ae2a32280c58700121c0c6c886a90b7e17ac23885011ba625d2083c015029a183c79e837110ba3b9c3118d350bd617a454889ef151234a42308107207d1bbe30784c10b7a16fc60981528dd32a1c36fca8f150a2a5c2828a8c8c2b43dc7ab450589ba01342de85bf182638f2260d1691d8d120e03f9064834f146c84541a389ca069c3cb8d2f0d4a068c24141a7834e14145b4441d8d561b54736441b9ba636921f2ca8715162a5c51c841b1602130454784d108aa002454a8a930b0e143c38f87030d5a0f944f7841d1302374c3cb454d8c62161c37485b0883b161c2a6441b883a106a280c58718de3692260ca8b151e13042c38a948983134422a8b01151e28e4004841b0bee1074308868909821854593851b22ca167c2bb83db04ce1e54271862706f214041aa461596022a542a684d1001211546d285519ba626022a6c00905da134422a8a291b49130620d841d09822a5a280c2e91ad62682260c4d10012354220ecd6b1e79106e2688455152e27bc2f58e730c45104e1b7905a87cb0bac2f586de86a7143c1ef845509a646fc84985cd0d560d4c79541bb87be06ea1c0c94f15fd0ae687484a322c907461d58af8839f09d47e89140818303ec70f40b381660d846db40b387de18942bc40299b5e3ab42ea802880af00547e7845b031a04743778db722c501260798d2c80530fbc74f854d099100263008a930a0214543e487a9001217cc2cf8db11cd22bec27984bf19e6176c17a91188013) (ReplayFast.packedGroup 6 0x1fdc3f385eb0bfe1c243688a131f0a1e247df91131fe6369c285852b10d2136c56a4a1390ce3f6c44ac74f07463caa3fbc6d10bba1a742e1852b14ed14fe4b28131095e14fc7438b710fee2b6426b8ab48fef3a1c5b887f7112a284c26b89f294273b747eb48959436135c51647f78bd617fc38486d11d5e284a29fce8716e214fc433878908b6371c8788d5102162a4c1c98b00826333f44b28131230e12343f3cf851679123624686050b76180453b85ff1dce2982246cd910b7e17ac4fd835f93fe3ed44f9413199fa04c44b285f309620d7c71083111e560f8e1e28fa486bf177459e8e870e06364436685eb0fce3abc4ff413188b204c46e282ef1f8e3fa428e835e826325940988d8908b217cc74383e313fe17ac6c888951d1e2c5c279848d025612942a18d7e87c73a1c1f1878910ce36442f5876887c73a1c7f683e28ed717ac7eb43e39b2217ac7a889fa826304c43a7811d03aa0f8c79545539422136451643e38be60f142a986191be904c6024896503f20f8c037806d012a028c0319121089a04c422187f7068a1daa1f1ce8708b217cc1f18fed112a3a3c58b84f30302123409584a51afe0f147ab8ff307393fb67f68ff11fae17ac4278ff32226219a7f9c3ab16013fc678f888e87c7177434e8d910de217ac4fd89ff1fda0bc41f185930aa624766a4831687c716bc1f1844312393fb622c8fc71fd20c5428e8d48985f0d143fe4949870e0e144a44859a3762aaa3f5c6050b761714300885914c245c43f54b718bba1a745a9c709207617fa3f3c5eb0b7e286c3f38c2f10a122ae7ff8b7109c22d4a39ac73509b61daa412c825104e0ddc4554feb916a0dcc4564fe59fea263a7bfcf7f13093f8e00b8834966b08b459a4fd19fa2291279bcf3713253f66522836d13193f4e55f8dd915613f461b888689363271c26b89b0802b070479180149f9f46c44714fc596020c4259ac27104192cbe26a8b2e90fb2cd444484dd10f92cd626f84e116693eee07d8dd8911f28b426d8850910b22146ec888e96ef3eec44584db16ed3eee26b84df114121ae4c7837510d528c65fe886891732e7c45c4a1395aa135c55847278b7e17ac2f3872714263eb45184a238bce288a3d3c4550f4d28663fd89fc86bf352469641dd93fa0cfc4c7412b86be07740958312941f0dbc5214a099412283c26e8a189413136426b8a089f733dcc26b908489eb13d42308ebb1ff13e962ec82f31acd3cae188831702322c02794c9df06de245241ad12f106a2422427c84f09b6138450747f19cb60d143e684df0fe1396e7948a1909b62122639c34510892e7e1a188c0909f211c26c884e96e33ffc44f4893973e224c5b848ef9e5631cc4774a238bd217ac51147fb868a1fea078c189164607041b581bd01e201f472d89749f4704d47114f9d87720aa404190829f3705ec0d84f91927e0dcc4c947ff94020d143ff4f8d862e3dee1888f5d874e0bc46a44f4b87463d1e5ed9146941b138426a8a0c965335241894a7f927e0dbc52549478c0a180453f4945928a2ca42c28946928b15fc2c589449bef137c6fb49c39cf2270a79dc5c508dd3cae26f84d7105d3ca626f8f9c904b0dc41b788249e3f0d143fc4eef9dde263278dcd5704c93c5e19f898c9e232e942aa4ef7931613644c141e383c613fa5d9cbb304c92d962f38b649dd70b6402d8264844f0e2c1134edb9cd20b54769c5a507ed08ee70a823a8247038c0914ec786da2302756cb1b038526be70d8096907720a4460817d11b120e641d883909b626ba743c6050c022922733c4f31c6938e62328e389cb30e9c72c4b259c7e14645924b738a2608c4733839101892d4660084c496672ccc5a884dd16e539fe27190d081cb0394093423b84760af415148d1874a2342730c32b02e9396628983af1b49394e794898495f7352457d4e478a2a3e9a722c1011fd938e62fe90889c6f175c2e78e36940b0e945024e37866a0ccc7e590469c47145c0234e03813a02b40fd4e018ff60d2c4c74dff92720dbc5224b3389ae13645994df992760dbc5234df786ea03ec79c483390660dc41bb892494ef181453b4df588b2129227ac46109e9082e105857886530e441944defa19e3a0a6e9c5510bb5373e01f81c29b4f116c2ed4da58aa22daa6d0c1630669366e09b832e9b2f0e240584d838bb20cac2524d49823e35226afcd5f08fa35f61d18bda9abf0eac2a84bd38baa2f4c23e410785ea041c1b34d59963604340b74881a22e013c4404d51808211f241dc4df1075352608580269a7b0be48434d2f8b12013a694c3831cc12e2e0c58b8a8b5716ac2d480b099a316247094bfd86ea263253bc60114ed2bce099802695173fac82648d195f22ff244dcaf90bb5224e5cf84df113521ce4f7834311a1217642e837513011fb671c898088c7118c5ce438187022bca3edc3f50ae91de604481be811f023c044845c8b4716842d180b08c9f168472c84291af1153e706828280af1b3c36d88928093015c024885d09b62a32024ca8f152e2a542c385df00ae21742a78009009226041ba833f0d3a27bc38482f5070621cc6da8cd08093153c0248d1f152e21cc2a7c779152a2a3c2c385df1472015c42e864f0a9e01240048a97151a136c8b9871f0e2e1b7438486bd0d021fb44c0833f13de0d2446887db15163e3c66847db82fa))) (q (q (ReplayFast.packedGroup 6 0x3cc2c08fd29e8b0a2478fc7bd0261272669680f3139123ee63583150ffb0e9c1d78b008b333abc55f454d862e33f40798dd91d150a263f285eb06860cfc84289d9134e20dc4c385ff0e1e1b8414488fb1e2d0a262ee85ff0e121ff448487110d961c3c31884db0ea21d542c0916f088634ec144854d0b6e142427685990cd51ff630087fc9d8b180434e91171edd37be8098a309acf0bec138836b110e45523f2c5eb02621f9419f8ec50bfe1c243538d671bde135c18b8d05130d3b160988f85210937be7c28f72941f283c49b4d6781e6043c19f89851a1e261a481c45b1f623a0a3f2c5eb0bfe1c3c370833f0fca2bfc4ec89a711f71ccc7fc47e58bd617fc38486d10262044475783171e2d1d8e47d8587120504c63b187e50ec604c41a688ba8ec704c43b14c6f878a31b62588d66987b0ee43c58fa8985f3b141534a0194a2110452f47d596263e2a3b1c3430fa90a2e7d78c3d04262422098c28b026227fa2c2c7330fe50d164fe8a011a6a15fc2ca81ff0e1e099c3188c6d054504c61a2828b0ec6319c0988601122a27e44228de513fa161426d8ffa8ec70a2c1a28c67026230bc1438243140227e44fe88450afe179c69a84db0e1e1c4463786310d960ea43b14c2f98ce04c41458a0113fa27ec2ca8d350a9a1c3a1a2cc67026218041458c2f068a005c4908f290fe327e44f989fd0bce3d421a2cc2f0516319c09883451f4a28044fe85e703fe37bc1338fa88ec71f943b18767140227e43f889f09bdf27e44f989fb009a27c2617c28b18ce04c457f8c2f1a6a27f2617c70914ff1b4475789fa85170a2c61747f19d4611048a487b3039616dc86482b11ffd0a2e53f8f450bd60a2c3008def1a1a1fc46c84a7f868a3c7c6338f451fea17ac098828b0c0237bc53f8d909e8b3d1414587f11e8a319c2f5813118df17fc38786310e121a9c637904a9e8b3c7c6338df998d63e3253fd03510cd249621f8408851717ac2ff870f0c621c2478f834518ce04c457f8fa50dca18042f58017051618e4492857f1ea224dc56b915914852496300893f15b616147a8463992622adc559915914790a2e2f585dd0c1a29fc6518df90a2216547a281ff0b620f6c1458181124a24d422a86389f4b31ac57f85f509623cac18883911f49412e5578ab715662a1c81fc4430e8940f62c18aa68fb31f641a58908a07324bc1b78a3aa06f3a446e881809e3f17ac7eb8f1ea06b17d473381411d1d40ce2ca9148a0430f6c0c050139c1246aa800c443169d1e6e27e879a9fff07bc33a4edd857a0902639c07d01611ff62c2910a8ff7165410347f385460aa466090c6868b3b7451185ff0e1e1b8467f834513fa27fc63989f4868b33fc51185ff0e1e1b841a287fb0ffa1fcc639c7830ffd1f3663987cc9ff3261c4c7878313253fd61d489529fe331ac1d38fcb075e2bea7f1cfe31f01388e2898e229b07174c6c147cf803a1f3a072c47901c93fb62c38c0c857f0afc6744fb58c0226421fcc02307f101ae033806a9f2f1774809443986ba10e2739c4d71ce52d163028b44882b180420a4c19983215da6e4c5df22ad30c63018dc88ca3010c328440789c2101a2dcc5b918613d4626b8d909a3b15fc68e44f188c213c23e7c0110f9d305683e8c148973134c25c4f338bce150278dc5e31f2d3b9e0ee8aea969316447994a21a0822d223afd0410ebd1e0e2f687829417282c26c8a209dbb04c4633435f8082358a098c35f02621ccc7c28cfd0f7a10bc7458fd11d87183c699cfd70b7e3ed2637cc6f08e9328e498836f14790d7e6b587331492328c6b581310c1e34cc38485ff0b7e17ac1af4d338c1e18343688dc31d5e2ad2651cd8919fa04c46518d6b1a6537be1a287cd06ee1f626f2c84506ee2452699c3451a33277c1b8884499471f341b887e8973b2b6455a8d0f15852bfe3a78afe972f40ec7eb4b7792620ddc4304b75927a0ddc4364a499e3e27ea246ca3b06e2217a217ca4906e221b2098c73302622c64587413182623e146b587bd19fa2cf4399848c826333f409843cd810243ca098c131079a10bc5a9484b8bf2175c4258b0096a70c5c18882f116a6358c0438b7185521b7c1534b539f520ee436fc2d7050910be0988b53079b1ccc1d88131062e047c6c48311079a1b7c5b882d905ae454421782a696e30c4412d8d570c5e0a8404d842e8dbf3ae412a82a288970b5c12e43cd889604c45b88c6b062e0c441e686df1f52004c6b146df879a1b7c5804b718e660ec4225c13108962d4e63583170622047c1d18b009653355c1544a61815a37ba509c5f31425112e09887330be6012453083cd0e6617cc53087231d860c5c619891d08f60e4489385a916520b640ed844b092d2ca678d82a094c3328c6f241318e6604c24b2c5db0dfe11e484849479fe60c52444c51f165104c64448a610262251c6998d0916ed251e0988a61111225947be894705da17ec118833106f20c6c2ee87170d0236442e085e912b629a482d8b9691132984098888916a63e144374b5389b62b6a444c13119fa251c4b2888894c335ac09887fe94272e946e9488f823a468c8a148899b2217ac500484b878a15623fbcb7509b622223f3c811173904c66b581308a7f34641ad413199fa14fc09889650fce1fdc7c2888f13fe445451084db10951fde3fb8b528fcf17cc2f585ff0e12) (ReplayFast.packedGroup 6 0x1cc2a44a0d982e32341e98c8a84a301041db424b84a209241258c1e84a3306c1288c969417306c64e83d3193d27fe5118d909393358c18b495b9a0a256a380c5110b2a1c0227fc0af09fd023618b811319fa3b3c15482a3011a026c87d49a980820c5a4d3c443110125ce23d893d8746251a490cff30621240e6a3831691130ea4224451d8bae147444448fb91d60f7c47b48f5877a10fc871441584d21052455cc87111a20545bc8a6503d60dc45eb8ef49133137c2688898913f10f45b14881935216da43bc4df0c0a0dc479c435f86be0c5a427c5e10e3a1b5429585c71c3521362218f42908f0ef4857482f96d22be4720482d8c1e22045978876905720b4268882a8fef116c481839309951dae41784d511e91da617a911315f11d3e6f58ba516d51d161dc8fa9057643ea39ac5e70bd22b022dcc1811d1e0fac0c580268aa716e46c843459d8e22d2098cf451d8900c6018813113fd08b6506884709a62132098c031026208b41a285530752396c7c28fb88aa70d1401885530ed2155626b89f88aa7154c1a2822d006204c408b83a30e9e1cd44a34553868a00c40988fb9210a0f8426d88451a4644544fa43458ed604c411683450aaa3b3c01885530c021d144fc476b845a155401883a913e51da601889f28aab00c41a285550ed227cc4fd86010b0236442df831701e63ce23b4c9f31d8627ea2aacf1f068b15541a247459242460a2aac9d9210a00c4399916f13de0774217c7451a690d162ee83e11db20d147b98ec307c10d1611683a907c243fc1168031026229fc38485ff1a6a17942f481dd13ea348c2538db908b234640828115029a0e8c514422d806210bc1168a09109e2bfc84284d9218508b601889f9045a0d14018860113e227cc2c19182868b00c409883450aa73e1467e8d18868b10bc01889f913b2430c399855303ba3d84379422d885e00c409883450f7a180484290c30b061774381870b0e3a18c44ec8d911a6a17940ee85130ab645bc8a485931e0e15543b4903b078a08b47a3455393b21ccc8b7903303b90d1621780310262154c088889f11f6276439983448aa737947b7897306ea2112217c031026210bc504884f1a46282c2f48fd70aa51c9e3938d90885f00c4098876b085e22ac30085dd0fee1c7436a89f11c1227ea455c8ab1a3e3462455c9f913e227ec28289f2885f00c42178130913f005c794442f93e210bc4fd47f78b02160c508476b806204c44f889fb12e610bc422837521fd10be4fc850513e6348c5cb4031885e00c44d3876b11560ea43fb84d709be227a3b5c42f153e272401889a716ea1dac2f5893d15b233f474383a9156a3d442c58aec953f272401889a716ea17ac49e9069153e34da76fc7090e161b446e44d379d0e36424e4c13113921dac767842e854b01c4036809501420a92217c0310ed6269c2f5813115c22b642178a9f1d0e1ef455a8f510b0e2bb254fccfd0ed510be67e842e939334dc4d38031154a17ac0988ad90ed63dbc55a85ff0e121a9c4e48e87085e2a7c2c48aec9a8b3be42954d3780622a9457085eb02622b640268ab50f7a1daa4d3c1311f0a1dae0188d368a9b11042c491490f663a8c2db90c90562072c6a2428988a639ca018c2890c0204c42a6918700621dac76f8d0d106617ac4d34edf99fa15323b5cf170a9900c609880310a9a1dac767cc6b1d8a044c1d28fc49d8b0e946358bc7875a2f1a3b5c131051215347c291870c0217ac59e876b15c63e942bf8d90934f2cf46c8454d8a9a17ac84289d922de1ccc4d385ff03ba1d16221870f0c621d126f7c1f518a934b64c4837510c922062c188808d1746cc67e868a96ef2adc73c8ad0806318042f5803120363b147df8def1d9e36442f5883316ee17fc38486a71a593b3e6f78289230e04c26f7cec51f7e00c480d86010bd63f8c6c845999b222a7c54c84d9155d00c60988def00623dbc7628fbf0bd617742ff85990e1100c67628fbf0c0217ac7ab85eb0bfe1c44365870f0c621c24353868d1d8a3efc1438def051204c40a591ab10ba06ac7678ec1006211d2767d1ab10ba06ac21e8131094e3cc4069873310d60fec2248745195e0f7c56841ab9d9e262a018c60d1dbe10f47ef8409035600c2798c4a722fd3b160988f8502620a2469186010bd617fc3848ec51ee23cc454fc5dd0d3a3d4426e8a9e9eaf3644798c58316153b162f585ff0e121a9c14481310c1e3b147b48faf1eae39e479889889eaf348c23085f509e606047ab84a51d22058c6e581c29f5f04c41448ec5014e421486186ed123e269a018c1cb00613da638486a71e893b166918f709bdf17ac7b48fbf1d8a3da46f7876b1f4b33f47e84f699bde3c5e7c281309bdf37bc2f590851e2e3dcc02690c29bdf0a242f581311a463efc6f78ec58c0217742ff8d910e123b147b44def82620a2469185eb0bfe1c243688dee9edf045c47d4d2d9a5a3d1607984749bab0c446b3c2f305e20e9455dc3ad004d1e8e3c487a28e9f1d3c1d18ff31ba91c4e38982590551218622b8f1a90b304448338d6717b51f9655d88588a9b17ac7eb8f1685131f942f5813105123d142a68b3d0c0217742ff87090b3233f44198d0d1b2116663538c6b19fa0c4418b82f305e203cc089802708ea0e944308e8b222e2a622a6c5ff0e121b442cc86a7167a18042a683171b22)) (q (ReplayFast.packedGroup 6 0x20b404d404d9016052418882f10bae0c5c1c08d6b006231ac026862f02263f141f88c4f09fa04e485c816b1bad1e5e4e480391bad01360a48d6b00620c5c40582d922a20a9c13380f306220b942ec8cfd070231ac3178113022e3f14026848d87ea3a02026c04d144612342ff8eb10e12198c35386b70f9a0d6c43c8ad10f2e05f444548799eea16242c39101169e22148528b468c5f05246b5880b05b20c44178882d0c5e30da416c3810ab9202e0a48d6b0552325c15143f187e216942ba45b5993a15ec2bb80131da50e060a48c6b1baa05246b580310a2a1c846358317008233f41888f7b0bb2174c17882f305962c4c6d885930b4a16d47c287f3059a313c740838109fa057a1c0ca2301e617fc384870f0d4e18c41c047f396120aa22dac1491ad600c418b831105e201041798b131b6216942c985d30bb231ac7bd80f30a2a1c843f989c9059a313c6368a230bfe1c2438786a70c623c9c1c0c7b516ee11d42da85b1070216242218b309007202c40141499ad60522189c5dd1b2217fc43e88790e121c2c4164149862600c48878dd5128d022e2d285a705aa3304045809900b6052450c408b889a022a50cc7ff02ed251e67e8946942f0e9c6a44a118ffa4122507c6ff1ce9282628a910f1e560c441c983951bf9251e1898031221e3e34189803112c2340c4a3831500822a7c58989a984fa169c6d8494780620c4c4b08d030a2a17642e989a9183d1f6e51480710a921f6c01348fd8bee0e246a647ff99d2096a393c7351b21050e2fb85490bb6050c11585508b7310ec2dc46398a160b1a189cd6b0625130631c8ab4862700c467e83130ffe21244548a0f10a213043938a09166617ac69a85998b321c22428c5f30b3e146c72e884d1e5615641cc9164909339046c047ff862600c467e88330ffe167c02488fd167a3a2c2ee87170d6a00c428d8d910b7e17ac4288d7918120f6c424884f13f5212650b89e1109205f425e48519b2217ac20b8a1110a228b459f8a1a882f36442de85dd082d23f63ff80310b3e146c67e85c30c0a16ec2ff87090da224f46048a451c7a28ea426ccd321ed1ffe67e83130c0f181c7458833167a3b0a303c8330c0e18142dd860922f22912026c6030c0a16ec4aa8a5d14aa013453644c18c0a16ec51e8a3b098229123e6ca47147a28fc51d917d14890c4e6c4803119fa1f34189859f1cba37fc47e8e7d1fe50c4e3e68cfd06261fa408b83a3029a251a3f4c93d106617744338e8b0d3a1c2469a8a188f9b33f4419831311521f348c3893d20763efc6c847cd99fa0c4c02488a9106617743ff87cd1f7e29243f486051b223bf42f589f08fd3290452187e90c062132761cd910bce17ac4fe493d8c0618145204313806233f43c4831307de24f46e4c45b023a3a02189c45b0f1200c467e8dc9023a3cac189852107ea37f26e4c03119fa372474784f30c4604ac4a14dc9806233f46e48c1788b617cc28d8da705e2305a6e4ccfd106622a451185ff0e121c2c3688fbf1b921774384869d0c0a2912733c5f51ccd37fe2f9859f1af233ce67981a69947296426e8a62941f283c6ff8ca30a0a40e2745ce8b0b16163c5714e8b927e161c49c4c4b8b22013a605cc4b181533162ef910496b720045ad8870980b14541068a9e80332bbc00c8940966b3c4c71e437786ee25aa58ec51f166912362468cc48e4337443908574891b3a2c2468fd0961b2c744b8858712d129865308b0c8a7714ec4a0481b903630120a3c141028e3a0a758c8831b21396e64381f9109e22aa530c3fb123229847584dd78aba30da04dcc371892026c317453b86de2932296c2df04b9087e0c6846707ea132a10ec50d0a76375c2964005843a001410f46ef8dde347c5df4e419e1a38826fec5d3093137ae03983991e5537960128023072e0b1c3ea90e7077136067958d578a4245343a94d47806e05b40e1427984f21d4a36fcb79170a110459c408d9c0e3b3c64e831105e2174c2ec86df0119347e2c3858d16c5327688682a2992f35dc85d4c6f9132444c7e287af09be1cea44cc89916de13544464c3784ca3b7413042c78af60b1c2ba48059972201260fcb130931306e57f8498982f1e244a8891c96b707ac56e46ef8b12161c5ad448d8dde12321f1c5d307c52f5e0a78800972f1574624409b813609025acc62f1aae033415442ef85de2c048a6896692a3008c4a84b2f9f663ce2537c6030c0a29c24b3c5d70ea62c024aac6030c0a29ba4a8c3f522211d4e1f6857a86ef229c40f8b81174e0ddc3a948a99152162c2c4858712a122a645489670b222d62454c58d0b1e25520d7c8a9170a2eac5418823035e2eda58ec58b0b1e2efa317c62f00720c5a57ec0230bf231ba16ecc7715f9035616e80d48a3b0f1428e415f82be129228ec51d1f8e0bc448e4b1199722d8c21e8bb682bf057c24d48119352204240dc81b18750b76057809d05b92bf628d84639b02118c0134a079ba235b46d848fd8a363f1a404c5610a65201e2c0857f11f904be22488091622281c0978805965a2bf42208b1c9007201c401844110092bee4d4807307262bea40dc3d3186d202e597881b087e202a5baccf31bfa36c211fc239047e39a2597c43d0886203257fc07307da3f12213c44d0146109c73e8fc4953f2c4c16a4a7f99e6150c6d842c7858e09f2514c5770af2) (ReplayFast.packedGroup 6 0x14ec3998b53044e2b921a9c00b15e20c5400a8e211e560134577857f157217845378352809b001485a859f1cfa0ec200ac00b062a2ae42f08af114de0bb41bb8aef0afe013400a437780160bb418a8ab90bc200145788a6f216a2b942c38353862e03cc00a4315911e002c18a832114de3f9c5778af10afe0bb457285df0e2e1ad45268871158e2b748528ad286431ccc0024315801629bc00290b50b3e397457285df15e2161c6ff8d87123a39f41c042ed90e20dc452642278332280c5548ac7149a2b4c5778ab90be20d4a0d0c84d203d04be2218846823311847a7401993a216047654015855a1c7c59786b3143e20545b38b790b662dba002ccfd044e001400c8015062a00647c281a100320c5c08c812e8343001400c81a1002a390400590030a7606641138f8505da12c40799037055a12320d0c2270032001400a81a1062b3e145a941a1801600541138317157203cc29d8af112820684177c4d715b90bb66b38314802b006400288491c823e141e68089077200547d44227800a225400c408b8bee089a00cc0050016006418b80f318d616d40458ecf05d9022e00285b506220bc418b8d6b01161e5a176ce071f8a3e5c8898ae50136037606e8a4c8137161c578408b87520d7a00cc09b062e044c002808b230e002c64385f505da0c442ec85d71836006206ecc8701ba21c2176c00b06220e943cf815083731ec43bd87ae811735ac18b808b0136044c00287bd001631ba045c09b062e03cc3de808b001606e415cc605149906e67cb8b0d10661c0c3548ac715ba343c55c408b813620cc002800b07520c5c07981030372022c8018199038b321c246408b8a2a0fbc60484a9011506e618b80f3000a0ea4419800b14de22640dc8b2f157106e600589410b162bc2091c0490962396a04dcd6b013503de7b387028137026c07b800b02462c3441980490aba12c45ff8b1715ca396c0d7409b81ee17d409184590aba0c5c08f8c491a72026a0a7c50d15d503de005812303f22d6c07b412f85720c42091c833000a002c1d4812f0bea33fc0919003033207e42588c87162e25040d78aef06ee22ac28885950bc2105452641238752145488783a5075a048c5e3412f800a0ea40058af1025e33fc4a0879f0b16001488983a90016321c0fc84ad1066053c0cc8151062a03cc45581a18332162c2f087170db61dec5ca8a6b22b22e620a8c3ad1601053e1d49161075a0bbc18a412f80162bc464381f9095a20cc53789410b1633fc4558fb31c3503de2ae84af18fd02d67e08018809b21c440080f71571001667e804d016a0c5c08c831105e60bc42e985d91b123e146b5800500162d64635881116262dc463684b1037206dc862814f0996068205ac04d0016362448d831701e614ec3e68005800a17d402680b51ad60c447c28c6b009a362400282f30bb2204463640b585da013450483b0800b001417683b0800b0bb4026800b04860c042938d6b0a2a3e145ba910f095e2bc418b909108920fc402089611a06282486282cb153e0a1c2c2812f16b20a7c627881b1416283465c81c5000a316c61286690642054405a862885db3624026408d887e4002026ccfd009901ae5b38b81077a2c1a026c06b0c460bb402685b5076202341af45b5862e0c4400587bd023e1e7c7ae82b885db013418885d7062e35ac03585b5198209bc1768c6b0622175c2ec83170bea0d7c3f9872105b21e6c0af42ed82921ef4176404d801620cc026880a901f3ef44388aa915ba2ae459f8a96829314548878a1080d705240358317022e203c04683b0901f002c0a48833101701ac18b81171ef203cc3e6d019033212363ef8ab8829301ac18b81170016013418882f10206044c63580270bb212340a48af0809b35ac026479394fa29ac52d8a7922fa299231bcb951702424c5ae404d80d60c5c081811702260ec428a909112c20e541658c1f0ba60132280c2eb0a0118be22d8a60884f14841da406b862e01ac84a438f9db60e4c16a438190e22aa45268b5b15ba0dc4709406b862e002c188879f05e201ac176c11f05730bb4178855d013507865ad8c7a8343208c407881f102e206440e882108ae13948d741998c0a1804540414995d62aa45638a9715a623d455c401995e22b9400c8aea825725bc87f896881bb2b4c8668ab88177173c309857480d7285c84a404d980a42444b083931351011600980110b4e169413e83f70af500ce2c8858b16c5002e0a48d6b006231ac005859f06220c5c0198e7d00822c02019c149062217646b58031001645942f9899f18d600cc80f90e90c9e0ae46f58f6305b218dc27c89430256131a019c149062e0c446b580310016459428d85f30b3e267c635803304aa3c3c88484a31bd6147458b8b1f109500ce0a48d6b0062002c3999165231e0aa2005c1491ad600c46358287070201341e68cfd06220c5c17881e11f0a044c7e28aff12ce06641c78cc10c5e0a7c035855d186e059c0ae816b084e01146498c7f194231d461f8c5f1962080401980bb034201e406e800a8c5f0e042ae862e83c3052418882f10bae174c18b804d1ad631ac3c9882d186e00e40f083a31ac51e4e0a48d6b00620f34635808907723ea48a5801585ae09cc00a81190f2639f41f68de4802b00540e1462f829235ac12e8cc1054501366b5804d06220c5c08c8f8505e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e001918702921fa2001c1af05da000a00ac24d1b99000e0d7801501ba000c081811f003229340cc8f97190e2bbc55c8ae51406026c563411f990e146c2cf8c09149a181455c8ae515522b1c2298fac820706bc00a8003000a39ac0d18af103322bbc2bf8c8715720c8c5634015835e0bb40d780dd0f1200541888fbc802b000c00a81af028e083c6fc811e81bb06bc1768003002a06bc11f8a6f15e2040c572858701b9040e2f980051cd631ac289835f03460c5476283a5020605445074315a11e203a11fc1af05da06bc0018015028e37e408f8fe7041f43fc57741a38b3e068c11f8f14835f000c01881478be6001428d859f0aee08e4884409b8a1e0bac10740158136000c00281af002a2bc4002814712820b4446b90030332321c16d883309522fb438f86ad1a0a2ae20d7c5f30062146c2cf884d034215640d1ca7f0ac5026e04d80050f7a0d0204dc031002b000c2cf85f303420054028c0050ac500566798db08007000c018819905da026c00a8005190e01440d18f97035d068e002803105da321c028835f016a048e018908f190e066417681230bc22ae205acc6b000a3b1408185611409014605a8199120a240445f88cf11e623c4483851105d6114c2f080508137000c04d80151bf2068c00291b505da06641788fbd1fce1e24188d11312410bc62ef81af8032048e34e86dd0245068e00288e4813700c4001c1af0c0a0bc405a81a30006321c1a98f97013628cc50f8a25146a215451b84530a1a0dc42c3887719ae03cc716409b8c0a321c7cb800505d60c448b3831f05da099c0bd835b0d12184404d8ae486230bac3028c871f2e0c54377831107c60ff41bb83711122229c8be887e87fb2f043968b9a86ef1c7438186d50d5218dc28691851c7a0dda1f1c6ef0c0a22945c983710647114c70d43118dde18146438f971702223436f8b7b170a14341b88dcd049a33320d7c1a300060bc4643800506a6157c7cb8a7d119e27b45358a7914ca2a0c3c9850d0446114c2c383ef22ce0c7c0d782ed0472377c62c8be70646326a178c003167a0c44511800506a617fc38491b305e246d218fc3ef1b6e13242ea861918110c464ef8005173d068e001835303462b940e68a6f11060bb455c809b1c35068e0018353000a068c8da8a23110617fc38491b305e345cc7e741a380061774441800506a60ff4178834313c227944f389e31086068c4f542f18bba220c46188c9118e231441388cd0347180c2c381a30eb508b622b9184829f1634089c587154d000e18885d905e60bc40018afb2221000e18882e5022600140018a6f016a2b745268ae50bbe053c5128a2b146a215422b90a50a1a34520a7cad310e202d446b85df08ae13940a78d16800700141168415087e000c1a183e28007288c45d88d923660dc426d817d11ae115c27286b1063e000a21fc3e3000a0d0c45c4415800a236c1a189f887e3110466d43e39a32288c2ff87090d6e27dc30184cf13fe161c429838193ea42944ef422d8226047e00291b482270e0418840b5816a28942f68a34816b17bc2f88b94802b0f8c00a80310169005600a83e306220bc42eb80051aae0b1c03983ef1fe6181c089401587c6001418885d90ba642ac179801522220f6c08f80050abe0b6c64c88e4823f288c002855f05b6326408f401587c6001408988a91066288c49e80151b220d0c1164015801600521f1c3110bae00144044381a21e1ff21bbc45316850c5e18b8aee847b08f411f8fca8017002c458859111d10d4e0029192802b00543b584cf09b2239a190c82b09aa137c476431785a216542d886f10de61b9436991590a7a27b218ac8f111d6240447f917d11e5089e2c58589125d047e00288e5000a17fc384868d023e20a20d7cd730996132427c90d2828f00c447241238062280c5758af10a7a2bba08fc8d311c6236c5a488ac822729bc5698ae511ca25045018aeb158e293457884570bbe084c280410b8c06181449440dd94de2b4c55c8871158e293456e87e50bc21d92019c03312ae16244b840398b22162c4064015904a27fc3018605118d002e2c58589115d001667e8d6b000a00542fc80390016118421d84f3062e044c08187e702bd002e01c8f85001629bc01c800505da0c5c08b88990e662b9406e80190099037601c80050e66045c089800b05da459457f86ef101d01364278ab88073005401c804d162e12c4279843b000a17e428e81471be90136279843b000a17e479583c509e900e600280150622176401c804d1c422bf4795404d80720014399800b14de0bb40d78ae50b0e048a01cc005002a002c18b811f00721e7c580847b07c500e600a800500161164085811f1fd21e7c50940159ad600142f98015009a00e47208f2b004a008c0098467044e1ccc06e87450761089e00580050072214480181990a76013455c832115ca2b740dcc4d7109d00e60268005002a002c1768c8706220c5c39982f105e603cc01c8e0701ba066400c81b9004e444c1d840dd8b3e1f6a01cc4ab03f2358c862803917ad01366c4801501ba045c6e387891f1a01344b9862e81bb223c00a87891f1a0c4418b82f11b9224748899052809b005460b8004802b00547c2804d000a005400583170e66381c0798f9701ba1bbc00c8aff22c901363de80159ad60c54002800b002a3884795804d06a6) (ReplayFast.packedGroup 6 0x1c844b08d03089212c401c80f907120e0c13e8045153e3a4401d83d30e4d03e61258f8104ae00e42588d950ac2112428a8721024a07e47ba8c790b0a04fc3938bd9179a2f743e58bd0807312c4224812509560d2c401803901f104fe2fb8c790a2a443c6ca8e91008a0bd42ed8d7105d600ec7c1825501ae36ec09f814684af161432682568cab1454887827d18060e3a326c3830712258413e861b1cd118de1a4890885d715d4698862684af16142fb8f750a2a36541258f810e421f4c4b08d030892158431784a904ae0bac2ec8c1f007605e4730863598421ffa175c5850bee35c42ed803b05d5095e2b0858505ea3a6c2ed825705d711441e986351b22386c1754635824611bc35687351dad18be7c38db505ea360c27980448c530ebc1d3882e87f737cc1fd84348c0f36ac68383a7208916462b085908bc3003c08d844e8b6b0a0c72c454f81c6329224ac179225605ba211c5fb12c20ecc1ca83911eb23ae42118558873709c46d243398ab64372141c2f722ed0a0623180270bb20f14252421b8bf6086c326828305021bf42a78209015e1bd419c8495073516ce0b58d468b4f158401f90828b2338dc29944ff84ae05d207cc0f91899124e2fe84931b75002e2558349001513d627a84fe8b0b00c412580d3218642148b7873306be34d4773457d89b237322afc6030c0a2792078caf5160a1544013847b01e114fe13d8b148a7b1c243538a3b06be297c8498a66895b1c2435389bf095a0d7c27f453b875e0e9c582802708f6062448743778b120dda28eca63194634145344517947628e451f8f6d148d14060de81c318aa062c0c38083028e361c09844ff938626d21afc70f0c621c24346835e89eb162425644ab895624442c889aa895b268c73c89a482e305c401344ab8b12162c485449186f220fa190cd0506410f4e1e98008891b1124301860517f22bdc53643d3978a2fcc1e98bf887ef0fbc6048e9f04e6009c60084cb1b5e03b4899407b80f618d216ac2731b0e0b542d083f681d3119407442ab855600fc8a5443f95662adc49e8eb3153110565288d0514a503a62fa80e91e9d0ff60ef80b087c7092c06940cb990a032c0b9432186422d021c6cf3b0d390dde30581230b1634144a64321824616444ad40458a2a258468183210b4e011413e8a9e86bf1bdc8a4835387b60d4a119ce150466311a1adcdb11b960aa21a9c5931b610c8e71f851716490c867348db104fa02bc72a40b5816a249c2c4892a862f23541a189f2862b01f43cd431184e6306208fc11f11c90bce3028bf91402298a178c515141d0a4e2f4829285db201c3b142eb8bd22d92162c51b0b3e39ba14acaa315662a44566891f15ad083610685da849b0a0463180ab09fd092e6b58002841b08342a842458132410a11fcdd11ada15e211ec51b221108e61f780ba8447349c73641af810210340a3857880af015c73641a389ca0a52001ccfd0005054661e8ddc829343dc86a8942823f047c57841478b4e169405841318afa18643ed412382462cdc2c889588247162c2c4894a816b16442c58a588137110c32a405f97862d8c5d58bb7170a247c5964015984e00ac61f400380063e1400a404d9ed642ca00ac0050682315c002906c8007000c02f8af080070054001800500be0bb404d80b5033200645728fc1028e013205ac51b0b3e02d4737409b80be0bb4002809b033221c44728aef0afe048c1d48a971572178426f8add0e06110c3548dcd0262047a091c05f01362bbc2bf819905da203c02f879f002a144c5088002823f0b444a0409b802a144c00185f5000a167c05a8e691b62156404d8123058a0e3404c82e11dca337486a405f802a000c2fa80050062146c2cf80b50ab239bc7348db10136047c09182c5071a02641708ee504fa4354008848900be092a091c3c50b3e397428d8943092205447a7411f8062167c73485f50a36001405a85591b62026c83182671176230441485eb05d60dc441d853f0bfd02d62cf823921f1026e1e3851b21ca128c7a784f305e6250c7028e8e802b0054578801505da026c0018005024602d40a48ae5149a2bac50188e50bbe161c302850d0bde0bac66b82f120c6047c5698455157105263118fe6816b052405a835e8247005404d800511ca068c1a981490245068e00a8aa910e213845758a4d0c0a0bb467a8ae4829300142b08ff0802b00147e78031000600140a4801520c60d4c49e811f03460d0c68c87f08347161c8da411f800a0d4c2af85f5230e11648558903048900560a4803100060d4c7df8623127a00541a18d18802b047c2ee87030d9a0d0c4fd89f113f227f46ed84410029052601880051176236c460882909b618141b8835311ba161c827411f8b12161c550409b813600c4578809b0062400c00288e515d60c5c4a0409b81362bc404d88330006040c08f90631fce29bc56981491f562ae20a4c0030136051e00291870681047e04d800511ca040c16d88331f7a29345758add1282280c554860504460b442208dcd0bbe2f8411e8ae48207162c4a0409b800a026c7e740dd87b60b5204dc0030c46026c4198003127a040c433800501ba05241a187f08207026c2c58c8281bb177438186cd068646d448a8e9713f9026e0018623000a037404d832081bb001441988ad0b1622e430285dd0e061c2c8278d351179)) (q (ReplayFast.packedGroup 6 0x161401c851304960114027834700160e847af813f11c21804805883504360a0c5f890290bd2364426c8ecc827f3654887843f0b3e396453f86f482471e2422d8b6a808b00e42c2824b009e002c04b8f5f008a402c41a862e808b161401c80450a26340c0918d9514fe17ec289859f034e0bd46948a0e824725842cf90f522ca0e4c6e590910382196c6bf84f321ad013e2ad83390462405c13080cd227901161258f8100721ccc7ba809700160e3201cc24b00721fbc70091a70bce04fc0918e70807300e4022804f0b0a092c6918111074e38741d781430bee0fe436f902d09ea1cd40fec5ff0e1e1a5c12b84151fb60db46c8414382220e9c70e83af15f2365428a856105d615446f341238f0e165407ccff71321013e2c28039008a03e4125813f1ce238042f387ef0bfe1c3c34b8631009e1b740918256809f38042f385ff0e121b9438583af1b460e9c57c82030fde17741918fe3002e40b40278d91126a0a3c26c8a5722b22e8209fc24b008a16141a38da30285048e7b68f2481f3092c02280391a461cd42c280f912a63f8c00b8e871b2217dc1fc8fda81f303e402280390b0a07fc091413189b2265c4e389cb1eda26e2091c3a7075e443c57c85150bee23f42ed85170456195207cc0450072348c12585611b2a23843008fe31d9a03e426c8f5e808b092c0918e530fde380473884dd0bce17fc384870f0d4e18c423a804509ea0e3418489910ff6264a022c24b0246394c01c8045068e38042f385ff0e121a9c73c8d03024e258409887f50959048e4b08039008a1614125813f09ea07f474384e10ada2dc403a808300fa0ecc1ca839105e21cd415a85ff0c1e3cdc79e87090d1a1a9c09142f18d6236fa091c925024504fe02280390b0a092c28a8ea9089204fc39a84a90bfe1c24387868d0d4e18c417882b50c1a183c19042b58e6a0ad42cc42f18b8a182423782f2856b1cd430583d3062504fe6ca85610a2a1c84754910f12c2340c15a8c1904de0c5482b869b07662c4c1ca8db10c4a36fa022c24b008a254c01c8fe3002e3a1c2cc85e716660e3455940b596262d42022c24b05e220d428a8585016a1bbc09f8044816b20d439a85ff0e121a9c05a85990c0a14f428e45998b3217fa377ce530fde080c317c4dd07190bc612585151a061c841788e530fde38041018e7109ba34d41c687090e1e3e44346863101cd0bc601c858505ea17dc69483830c5e0bc21fdc3fb01611b7e807827101e11ac63cd85a7871208bc7c3456d8ac2169c7ce8f35054d07f614385f7033a0bd41c1900f088e1bfc6b89091010600ec15481c30f16034412181fd02960cc46da8255095200521fcc3a7075e1e2457c83f916d2369a29dc00d16364232098d10f02621404041869b03a643cc0fe4315827617dc1998f871b06095418a82a88a2f117c2fb8da70662415c4dd44e1803a01b45b882a4846708cc11d44ab821a373a246caa7127e312c56844158a2e292a12bc98704ae26021bbca6914f632dc52741ffa21e0e9c1d78af90a2a3aa40ff853a86433cdc09180e71e79081e2378f7e824710541b6898281cf081c6888593214d02d6305812306ee0c8201cc5850496177401c80b5068e2cec3f78da309c2050c27a8e010bce34d4384838f048e15b40738a4b1d6a3a1c759438fa05a36447828eb4828717dc28a83af074e2be40a1845f0bb5080e3f784ab0b123c9205ac0390b0a092c7df80b509ea181c39a82031d6a34da101c5f705ea0e0c88f83330d6245d205ac24b1f7e00e42c285dd1b2a443c28a843f0ac20ebc1d3873515f217fc38486630bee369c2ed838f08ee1544133820304f60bac1988eb5091a0de434e80b5107e12aa36ecac3158a2b0454d87fb15111ace46f8349131d03e6470902901f21d6a1d0c75706921d02073c38305ea17dc6d383a101ce4202358c2f51e82369c1d78b688cd30e0c5108f048c530acc3d541078bee0e0c083456d8c4613cc0c08fd50ada3c6221fd10f1c8e18a2175c22b2331095e4c989831eda263a0ffc22b225900e62c2824b087e00e427a873503fe3ad47ba825683ff13d439a8f75201e099c12b8ec910d607fc17545ad91c2180414a8eb51b210efe7798992852b17dc1c183bf201d03e62c18f5e8073092c21f8585007213d42d68eb51eea03e43f58b3b052a394a07cc24b087e161401c84f50b5a3ad48ad80f88b5b403c782826d09e6118478c85ad1c4d13d627a903d15d913d62c4857f15490e362ee838d0e1217fc2dd8758887f092c21f873500720aac75a8f7509ea0c4c6c88605147913d6125843f0e6a00e41558eb51eea0f4a21fc24b0b0a00e41558eb51eea0ad421f8eb51eea13d42ee900d071a1c242ff85bb23062b221c6c6a7071913d675a85dd09ea1ab435487111a6a2b345748d2f154513d673c82b509ea428443243d38bfe1c2435385dd1a0a11bc2e283d30d3919362c98f1887a72b142c48a9a86272adc2c48a9885d73bb44c942b58a2a13cc23087211c4d04fe09d84f308c21c846de4039827e00e41258f8112a6394c59d84df052a18043e8877e852b137c6c885530bce0ad212bcd910bfe180438489910d4e21b43f08b9c827f00e41258f810b0a254c7ba80f922b612a439a8d910bfe18045ee870913220c2c3538b9c81f340b418985e7052a2b9a01cc24b04ae3dd428a8f810b0a) (ReplayFast.packedGroup 6 0x3e523a9c6dd0b551d360888dee8e8331dc2d1823c892b00142ef84950dc6469c2c38005052e11d40028b3b09b63df41fc8eb51d0e3bd43ad8862892b044c0a684948e2b2e4412844958dc608c436e85fb1a7a3df4002871507f2149c3a0825b05b207ec24a812922520044617474180b601645d285ab0e0a3c3a396c87505511c563718417022505de1188f9502ee1bf602c8af8882f3df41fc82310bf634f40a686ef10ce105a377c45b2226337c67144178dde00147be8e871d6a105a37ac71d1b221b542de852a8ddf149c2c38b0e8dc7149c2ae46dd8716366a364cadb156e0a2456246b78e6a17fc38486d10d6e30344d846b78e121b4438386090bbe1ac426b8ad7157a14346ed845306061b8a358c7090da22acc7f68ab68cb32cf42c3865913251a2e1c18e9a8cb321bc5628fbb156d14ee01082f704564132042c3b704a20212050c06f003e0284051853a8a3b02246ee851d037d19561398fa88c7306241b5462d843e355a29dc53b076d17ae1f680268b97022461e8fa9077237740df826f04e635a407082e11c9e104218fc3ef0756367418f91670c32062c13987da8b931a6c1db45b5955a133c557458588b6330c1f783ab1b6e36bc0c585491812187c24c456d831a0c7a2afc3a31609154e38185c9199914f622d84f70cb1147e08090568a3b0384093446d9cfa15dc13d802687c704340424381828e3e4a1a6c60506da1a720e7c7231a022dfa0d5c1cf1645000e01883e3069a02041259085035617ac2ff8709067e000c26d853c869b092c84281ab0bd60cfc00184db1f0224242c7917883570f8c28e824b0062149c23681ab0102092c236908518ce00c41c0839b0bd217fc38486b7069a116c6d7916f0092138c69d4381894e2c5c0a6838088db421426d88448357092c1f18f81122a163c0d5851d18ce00c470c82170e9a11b44bb917888db116425391471e9617d46a889b704f60bec69c820c8357092c48a858f1f02147463383e3006206ac2af846d22f636443ad8ee70bca0e6c63b90f708b238347a5451d849600c41f18f730a3a17ac19f85ff0e12147c04080030496421426b853d92f645cc8b7451f8496421428e85eb0bfe1c2419f8f7309ae24242c78dc28a3b092c7b9803107c6147c040824b210a135c7c0851c8a3f092c8428f7309ae3ad48b785870719147648a85178b1e0e3227ac147220d06ae1f1906307de06ac8b286d51446427a236c6ed09aa21121c0cdb91e9626dc18841d18746116c0e8408184ea452c043808105aa01b457a875f110e25240a383e90af10d364fb83811089091e2868f1a839f09ec3af41ab88b60fbc88880210c7214aa085c5df0d3a385c4be8217021500a61f79141039e17540144195832a133c26a88a0832b2e8426d8896827f008c0ca41138072044c5508039022606ac1a6813f022600e443d824710d22afc4c68ad517fa17a43ad85ff0c06181430087090e222b2c5228ae10d1a1a9c36582f507063eec6c78ae3156224e4751845b1cfe2d221a6c589022600e457142478072044c1f0413f848e001409f811300720d3468491b4869b00e40898247000a23741a687f887a708ac18d42478072044c09f824707c2341c6d583bb09c62b543648a8e848f00e40898698827f00e4089813f035700146b591b4827f00e4089898d06961fe409f86e907c104fe01c8113131a21a45fe887b156203ec52286050aa61624571411387c6044c09f8d6b235504fe1f18d6b02263e0475a81ab0a0a3b041558ec910ba183c21e86c71696138c1ed83df1b3a34b2089c46d1f7e0f4c09f85dd10be260c54d85e90bfe1c240898d911c32091c300821714762a94155892e827f0f8c1e987ef09ea36ac27984e31ebe177442f8a9d0c06044c6c885bf0bce04fc5518f7d147513d61e98a9902260e32270c98b0a0a2612256c75b130d11d67a4898a88db35ac1f144239c12238220aca911302382c49643f98bee167c118823c87e3264c4c3898907e2262a1f1c3e307f2001434543f980620f8c7c082ab1d69000e001883687c70f8c0028b0b07a73efc19c439b930e0cfc4fa43398b1a0ce21b8c2171c310ce676f85ff0b763bf2191c457027d0c8622b91ae862b1c8c17f43138bfe364438486030c0a25546e18a5c85e7116c4a842eb804638e2141c51f050509e6290827885ab14843a942b5885620f2152c58918690a4e3018d6e851f137459f42818a2638da12bce1d1d59080e6e08cd883ff00346ac41438c061c5209fc371168902ce2898fa2805302cc01441239ebe2aa207fc0fb21b501162f48f988083074c74140398496161401c85130bf6002c3998533054a0d1c8358f5f0296010423683af074e048c0a18e5915f22dac47084f5046a07fc045896508a211dc7ca9029182a04b42f482930bfe1c2434684491d9a136421e883109da102463880ff18990106125803900161ccc7af83470a26161404b84dd0c6640a409d8041027e01142cf91651c56372c72a862d055104fe17a90270b95010628989611a061ccc15285330bf604ec71f846109e60bd46df8281008a150c020803f21ea38ac09f41ff9a0e151c18d41438a260e9c1d7839b0b69048e28983af074e048c16a8e58827f118427982a91286131c170878b226d01164b085fb185e00fc21183b3193a0a8c1c8807d05c23e8411b85588017))) (q (q (ReplayFast.packedGroup 6 0x2d610b830b08e624c201acd090296005429380cb02260174766902920d617a401a405d8bf608c469e875700ba096c0948477016a12ac0b182bf065d02d639189bb022217ec5d283b50e9e0e447ac8ded0ab202d489e82c10866032412b4129822234840bc82bf1f050176088803700b216cc0e18d2100ba333a065c0150a4e052c39a855d0226021c766803520d5021e088808700b216cc71d8d20810f0984132822f05be33a487e40159ad60052032c465171d01562fd8af906620ccc11a8af2802b019400a834700aa08c46194065802a39c470084751a6a1c24368915d0fde1c3c31880650112469c2c384431da216da032c0151ce2380423a834704860a1c59d91a709b634d438886cb0e1e18c42f38587088634ec28485af0b6e107c0f381ed03d616742c6404b819605d200ac0151d9a015404380650252025c26b8d3311c20d2c29382c5133e418c02582370141012e7668129012e135c69988e10a4e012c28d82c521d212242458943064e3d3a025c129012e3b3426b813b0a4e3e3c7828eb521fe238428d82c521d23e9c0258ca502e904a6766906b074211646d584e319be1b1c7a5812280cb021c00a8055029640a42f48ecd20d600d42ff87090da217ec0328eaf11c1019632783c8806b17fc38886cb0e1e18c4384868d0246053c8c084d9087a3f7c85b8307081206b403289930ea2153200ac08704620154293801520123e1c18d91a102e600343128dab035d005604385fb046234f4121814b00aa0a1c01a819d025202240a681310952005402d80590ea63c42098c5fb19c2192414d4129806a021c02a8527076208c41948260806b021c2fd82311a7a14d402a8287063204c42548ca1048609846498059040204a41148c510cda199c01a41318226105c04340cd845e0b5c1314087810e04c469181fd0696172c7d480cd046610e418d41fd8262021c29381fd027617f48ad85a701420bd481240a1811208ec050800f07c641e4755423b813a120c08082568143348c050879b035d07f609880871a461d620b9c31b0dfa0982066cdb51f0e0bdc11d4087826205cc043823320e1021e0b981310226384429383a1078e3ad487f88e11c2204ec2fe82331f0e0c6c69e838905ee07f4009808705521bec17080cd04a205ba0fece11004e39f431281ae82e731ac0b941db845e112a0b9c52700aa04c4708813b1dd605cc38a81db035e004c02c816f04ca380c46583cb21be36fa0edcde3090e0bc20b9c13b05d632940b98c211c061e6c7cf41af8e0a0edc1ca8dbe826331ac098873503fa06bc1f8811102a106be39a81311d9a17fc38486a703b606bc04b83c70cb2370a0edc5ff0e121b4429382ed11c2143c74c84db0b5906be09880550e6a07f483585f7074637cc1d58af901160ddc0d782a103b6009c5d68d3c83b7008429191951606401c0ed8477092d0e06013855109290dde70a82731a7a009a0fececd0bfe1c2436881230846048c26c814f0bfe1c3c31887090d1a1b448358e3d216e45748c0850b01ce0c1c4ea413182621cd42ff87090d92161c35b8dc30d6104c634a8111026207f404483a31bba07040f985f707561b7c3b141fd8e6a17fc38486d1029e3f5c6068ae682631a5439a85ff0e1e18c434b87090d1a1b4429380490e9a044402a8381011e07f418f85010892053c0b68df3181642dc2958c0d0616142c55189d50262039a0fec6950a4e04443a68381011e1cd42ff870f0d2e1c2433186d10bee07f404483a31bba31742f081c115f207cc0b1845f02f623f42ed83330162051c28583791c4a0fa42bc8153086e099c79b835906ed1be617b907e87030bd42238383070107f60a787350bfe1c24368852b0b8607f234ac73500aa17dc34a82f70456465419a826119da05946288c9306163f5c4c8469580aa3bac08983ab0d2a1b8e29e876911fa022c058469582260eac2a88f050eba125617c8133020a022c8de405580aa149c2b143f1a0523b3404b82898bd20a242ff43c791de0d2441c42ed85da0d244e7434b82463b34282809680ab0d2c0028055078e11d472984b1000a0a5c293855d234e08c42218ea71c6639942c9869309c60f541dd8f091e1d0f1e1a583f10a4e15740a682dd846204ec7c38ccf0dba0e241e682f1078e02c202ac00506960fc402a8475052e469c22185870a4e15746d18243050e177c7be82dd16763ad426d84951b9a3bd434e841903d607b40f386c5056243242c6c72b0e5e19d224ace8720c624f216ec45919be17f41d5874505ba45941f68af880ab341c6d58e1107460eac2a38055029a2be21f8c75902260d2c0028d2308ea1fbc002829709b20ce42c6843d0a4e15748d38f7d07e23a341668fc90de61be434a86cb19960f621f8c2311652096a1a5c6e3092a0d2c29380890aba17ec7be83f90a7630ba1a5c6e3095e001429387ef052e11d428286c709b2394c2718339133615747be8e8d06960fc2371c5270dc612543a0c741011215747be83f916e2004401283b68e8304446ee81f3011207043a685f70aba08c43a08f7d0ec741f43a246e38dc61d6629383b08dc71b8c24a852720f61c3611887570e9a17ec3a08d3d1efa16ac3868011010630ba386cba50e1a3c3a194d07b06511d5e088813718260cba194c5fb046234f402c8ba50e9a04447be86dd011e16ac0b28f0f0652) (ReplayFast.packedGroup 6 0x12422480cb0aba023c17a83831cae0ccc37f83b500b212ac0b18496811f005429380530bee032c2ae81db01b23fbc68f874d0222348c00282430632023c680844f01060ed437f809f04ba0994195816d037a05ec0cd81df01720a8c13380db139a364c53a40db958e1394569409f8a4e34042278083076a0e5c00a855d0892036c27190d7053e15ec04f8b55171a2e8c5db8bb106422ed206dc1db0a4e34042278083053e073c1da83970af6036c1c5861b07f5036e00a85f70c4e164c04f8b55174606ec5da40d98e9a04441018fc30e4602c427b8d9d07e6073c5b840cb9a461c3205ccc9518a6320463081c701b1027e5638a9715522bbc4188ad280a700542938b0d00a501865d38b5d172a10f46184053800a00542ef852700a60124054806112c6027c043895e813f348c4ae8c31088625c2030c053002a0e8c1d58061002e0e0c0d540618a4e021c53783a307562be40458005015217dc691806108a215441158e63049a0fe405c80cb14ea27345c6809f1761032e00284cf006902e65378a71138a2e1c5d3809f85d2085c2f6812880c304441d183ab15f2348c0028d210bb6142c29586cf0db21ad43408673013e33842a4822b213636840b2806104b601d41668299053a085c4ed409f826641bc199817b06f2027c04a8683137a428c535409594ea02544e6409f94e2271404ac2e906ad021e08883a307562be447e808b0bee116c29e85851b4e021c4cc80b10a4a016c115855d04c1021e0998b8a80bb059419740538a4e014c2ae808680a7149c02e40358bbe00d488289d6805f066406540159ad600bc00a80b8805f00bc00a80050e61005601780151ad60e8200ac02f002a1d242c7802f000a014c00a80951f021e343c084d70719025601780050f1a014c3c085050efa135c00a8095013e1e1437488350ee2213a04fc5e90bfe1c243538dd901e6387204ac07300e201bc6a080db0f0a3f8c00b8e870eb5014e0178527013e02543c4907b03f6042c34987090bfe17a43c28d07094e43041dd804900a60f5a085c0151f0200bc88f8867021504a62ef8d3e822708c47ca40cb806a2642053c2170bbe154a017c24b005d00d62c7896c805f00bc01a80a708ea00543ec858f1676136c7c085df03da1f740f581131ce2032c62086031dea469a065c4f30302418c1ed80f90ad6392413485931e3225ea053c035005e11d41a380150252394c26b80cb106a029c7be8c411c0211547398d348197005401780ca825300bc0c58c410c0604a401a80150fb2163c2ef86f508b220d47f1900f05ea3f541c19011083615bc6dd81ab1e323bc46a841ed8b1e0dcc1b8418b8252005401787d90b1e00d42ef81ed067238643f78217031634a40c0897b01f20f6c1348eb683db20d47f182f51bd2087c08d810917c904a601a8459002a00bc3ec847509b2133c3f78c410756062c2dc8cdf1c02179c094418b88b20eac6db862d03162f9201ac02f08ea005401a8f8103f22cec26d87d90b1e386410b87dd095a07ac2578bd8806b00bc23a8015020e20d401a8e5309ae032e28b87d8806b00540178107106a11d43ec858f006a24f462084cf1c32085c2564035805e0d1c2fb853b08ea34a406580350fdd032e00a883509b20ce201ac3ab095e157a017cd6b002a00bc0648035012e3b3426b80cb016a163c70c81e78dd220d205ac637115900d605a802f01922cf400a8f8102ea1ba449e8035109e07b20bac5fd22b63a3c1188f7d1a7a1b740c940b5802a00d40178175002a03240f381ed1b8602d41c68709106a34d47be898e83db3dfc4c283711261079e0a7813b0b4e06b60d681af84ee16d20d6ce4b0b7201640ff4175805e03241a58113002a467401780c902e605d405ac5df016a16f42dd85bf0a561b5c36a86ad040e1c720bac4e1130505ce0a7860f0c121ed42cc84610bce2ccc2d384f31a520604713827d0c29053e17b83d2819303247088f4b05ee04c611a831a8193348c089402f8496005401790290bd2053c09880150bd203220a7c5ff0e121b441a48c07115904c62c78908816b17fc38486d10d4e02d4297402f805e005409887350bfe1c2435386d1029e262c4c98e331309053e01a814f1c622acc7058930829f2b6c49b8217229d04c600a80351efa20d46ff8e8702622aac0dc8abc826317a46c89061025317fc38486d11fae301c4c840b5816a14aa017c02f205217a400a81288193032c85b402f802a00bc01ac5271d1500be01a87350bfe1c243688243002a052c18c802f0a5d00d600a80c91f0200d429385fb046234f40228e8b10ce053c1b881310959053e49989350c061d6a098cf7d12f9011622d86ef07560bd43a7402f8e6a17fc38786e10d2e01142c78529125a24ec499802f126d011639a85ff0e1e1b8438486d1082a04c44c78987069e14341de80450cfe150415b862b044904c610b8c0d127500be65b83bd008a11142a0802f07ad032600a80c9205217a4094c5ff0e121b442938e8b0a5e032e293828a81930054293812901921cd42ff87090da2032c7458e191bb63f92065c0150a4e3a2c06540c9802a032401a41298c1604a4297860b019504a601a80150daa1c3c2ff80c90e69032e01a801501921cd42ff87090da2303449d8217131d03262fd8231075634f43ae828307f2005c10d40b58b8e02d201ac0350eb1)) (q (ReplayFast.packedGroup 6 0x140178da3002a001400780a902ee293402e8aef1efa00540028177149a2bc45758595201e099c02b8307132905de1b6899482b32ed426c8b6082ab2ec426c8b5c801f0054007815502b205dc082820f002a00140178ab915d61434578868f0c0617145698d2920c603d459a87ee82ef00bc0834159802a05540ac416b88ae0a4a0b3ccbd22b9055600a8005005e003c0b3815502d60054002802f15e2161c56e85df0a4e0a5c2ae844302ee10642c98dad1e3105de5788add052e110c301860117f62b4c5779063089105ae56e84db099e2cec6948ad282ab059c00a8005005e003c5788add048605ac0aa829682d7116400a8005005e2b7429384d9099e1fbc56983ab206e13cc0c08e67091e3ba41968b9682cf0054002802f15e2003c56e8527052e15742578443196211242fb853b02ce07e45ad8c7e82cf0e8c1d58b04801f3df4007801502b30564578400f9efa0014017800f052e00545788add02ce00bc0028243002a055640089950886161c2ef87990f3a2934302834d0832373477a86c521920ac40f781e902aa029c33a416788b200bc002801519be059c56e8fc109b2133c3f785b915a5059e56e84d907561fba007cf7d002a2bc40078159820a2ae45268605029104161778ab8801f0014017801515e212bc2c385fb0a7608c42ef800f0aa211f40b38121020a05620b3c2f901be044a0acc55f17a62c1422480b907222fe46a78418820b157c4ce87ef1fde112405c8caf1fc2100461d400f801e35442ec904c805f0414002802f223e31ac3a34105802a00bc3e3802f002a05643e080050ec2161c88f87750c0a04143dc801f0036003400e8e5f1a0e06e43d741058f6217b42c3850d0f72177c30282e902ce1edc3c487af09ae04120b3c5ed099e08b20acc7b900e601c400285df0a4e1f1c0fb87a102ce358421d87c50f6e133c42b8d1b059a448c0ac41678f621f1c3dc801f001a177c29387a1088630c43db8789076d04a62c7812882cb177c67b870306161b343548d4482c746a44bf837510b505262c3884e826f02243a08649195904a610b8ccc80a7014c81f410b949a0174577410588a60c143bd405b88a617b42e640599a7a098402c8ba500b63e2205fc521008d010e1f78498805f00bc00a80bf15e22ae40218adc81b30c246878ac6808700140548287048618343ce8043152d02fe05f802f002a2ae456e85870bbe135c06c871d0daa386c2e3815281b3170c2e2873722a502fe00a8af080c318143008a8300ba2f0a029c27f0f05010e30784431cca38cc75386930d8a1bc486483d90a1216dc02180bf03963ff2020c5f70d1500d61c98498805f010401a802f00a6149c2fb855d074604540028bdb15f208ac1308ced066900be00a8053005e010401a8061000a3c047de820e817320145db889f1659027e7068c9c80c3027c70880050bbe01747808fbd1a3e0bcc03080b914de33d204fc11517b62be483f4035802a014c0208035000a3c0429380d900320e8c094405b8722155a01ac053002a3ef40178041022a04145d2810b000a3c0411885df1a3e03640cc871d0c621b7401a816b00b6059c676809f02ee0cbc1e18d96821717ec17a8b1d1ba5036606c83f881732d0c5aa887f14b62d3427283228083014c00280151e0200bc293804107460eac0858019025215743348199017204ae1d58eeb0dc504a61d58af90bee00142ef82311efa352c69e819906f2009c02282831fce099c38b868121fe264441f8a8082170eac06dc05d0bee2be483f8027070215440998daf0c3a0cca020c053000a00547808fbd041e005468f8527005e036c2ae804100bb0bd41c18d8e808300bc06d8053000a0054293804114de02e2020cd0108b6371c179911100ba0ed41f980591dd602c409b84f9008205ba06dc5f7000a08c41fc859f1af23e1c4f48dab094e0ad205ccf010bbe3f9c8828aea806b347c12d82cd21fe2d8456c8fc9178500be293802f00a600147c08015161a036c0858fe7017204a481780348253041408a85f7136e1d7417b84790bb502e608a83a308f22be405c410b820a045429e8769008a022c47e855d0cde08ac6be40db802a149c586802f00a600147c0808f1fce036c8178035002a014c01780db074617dc1188f7d043634f40858af9174a0832085c3ab005d036e293808f1e0a451c1fc8527011e3f9c58680051f0229bc01a408f874617dc22d83ab0ed21b8c47e8da700b6023c05c855d232e149205ccbd50225023e22d8daf07de074430c820a805f014c00a80051f02149c8cf8fbd009202e404780d91efa3ef40028f81005d03660a78d07078a2f6a017c00507f243fc293802f0255023e293919f000a023c7c08fbd0a4e02e402440cd96860ef45ae40b98a4e11242ae803516222fea047c0051f023df411885f71a7a1b740c9808f14de177c7de8527233e1c7436a852b0a1602e4066805900b60ed41c8809e819b18d40bc40b99f7a3e0487f8477128200bc3a187250291023e4f487f70a9632ec3a14061964e01845d840358bbe00d4882896a80a7014c00a808f1a46044404481c102f637740f983a30e9a0ee47d483ab059a191429e86df0f222dc427a8e250a1610dc05c8587176e2e6c19e8baa817314ac36886f10b6e2bc202ec389045e0174066409f8bee08c43a98558811f014c69185270bee) (ReplayFast.packedGroup 6 0x2e0a786e91c8e068c0054035818a00d480540c5811e010456285e91f22035401a8e8702163d440628ab6806b023c0208ac50bd217fc38580d5006a0a2455b40359f22177401a83a909190356007804115c5032646e8349131902d62248ca6806b116c2fb85151b4e0ebc17a803515f1010e28a8042813712c40fc80f5024a2d6c622408f80822bc2043c4e50bda0ef468940418082090c7668041010e0d24121800f011e135c04b898d07523bda047c087088601042ee8243011e02d42c582d10b6e1bcc38585ff0b7617a404d81e72051023e1218346810f01041218ecd010e135c55c80410886021c26c800f011e0ea4554408f8486158c4b4821105a2323c06a818a810f01041218ecd010e0104064810308863b5412182db023e02a40478dcd089218045f788e120c612a2064c443010e3b5402082430206047c0548dcd0c062b4a043c041010e090c76640878082090c0078443010e0b6c08f80a91282162c444808f97d62fa2043c2430ac63cfc4e98b0d12d20844168837317be3732020c08700823b32017c02f1c2101060208087001e023c064847515aa013c708915b035d032604780410c12182c3078087001e2b540648b3d035e34a402787350b322b5c39a85ff0e0e1abc38786e1001e2b5455e8aaf077a1e0c0ab848515b2138c09685151d3e36bc66980bc8193003c043808f018a2b52020c0871d9a021c047847500823ddc0078ad5126e013c2c58ad70bce1ba452186051b2101067bb8937157a162c2f48d910bfe170c302870f14861b847be804115ae08841de8f32811f2b74043c00f010e023c26b84d90192025c09183a911b9032647f81b9075223aa047c087068e3fac04780c9205222b437481130c0a2302089c58b0bba052c2218dcd02a210646c88ef5059e0b4c45a873f0e7a138c20f85bf039619046d58661012e37dc0f840c98bba110c2f48d3b0bfe138c384870f0c6222d4456858b069a16bc32688c0811f2394043c1130c16135c09e8087011e03147298b3d0276053c2d381ad02e503161d4800a811f003c34c80c91561021e09e80870016021c09e83a9011e156c28983a50189023e59e84d70c16110c39a85ff0e121c3c37286310b5e164c0d78d2902f21302043c13d09b2135c267800f0d322b2c5588aa1010e023a09ec4d909ae003c0aa8ae502b206ec399818107d613cc0078ae50bfa38d455c813d075e20ba0acc91b1f7a348c3f741558bee064c0bf84d709b2064c0d381c7075205540ac80531685071e5b38b8300a62e020d3c4cf09b613640d341bb899e2b4a0d3c871020a2b4c2c28aa882ff156c5b9411382fe044c0dd858b1d16042c7238227034e1f620ddc10b0b160fe439a893b0bfe1c3c34b858b088632dc49941138bee17742218113037616ec2e085e7037a38047f287350c22106433b86e90b4e053c344859309c6291c13e86271cd20de48708354837b3df480b883521d506ee2218d3b0bfe138c38786310b5e164c78c88351b223a1c0dd893c822717740078eef0d3206f437485a70276053c064827d038e08c40898f8705ca0de487b893915c20c7452241c7801e1a643748adf0bce456c18941bd801e3bbc0de8f7d07f23a1c3ad8abe837b3bbc221855d15be1cd46c88bfb079e2fd41de8abe82ff064c027810302fd069e374814f0347355c55d417f82fe265208cc6030c0a3ed44e2897f0a2a0bd408c417f95d6178c22181930152068c0bf82f50706010411081c70b26165478c8aef0a2a124a0bfc5e30152110c0bf8199034e10620bfc5e30152110c4a0817f057210620bfc3190b2616742cd8e6904ce05fc27981ba82ff178c53786111b9a1a241698a4d0f321e745698d8b107e05fc1bf41a38152068c80581bd034f165457741a38886064c2fb80a90a2a068c17a838300820ccc2ed8221038e164c78c8db1097e069a0e3c4190b5e170c2dd833a834f3c646d8842b03c5068e0de85930346069c27181ba837b110c20c85af0b8618142dd86f314d61b4c77041bb8a2a17dc7348c090c4e4354685845b12c1069e22182b90ced068e2218ac718622b4a0c9c00f15c905e628a8c0882cb10a421841518b16220433b82d10bc622d2085cd0d200903661d283ad15f100561d78477074e226a007c24b002a26540c98179002a069c0a88165020a05941a8800f1d9a00540d1830715721ba4085841d01b1068e1a880150346085468d810a83470594007801515e2161c76688f11a52404437488f702f6068c8114165801e3b3400a8d2302221d3481181bb02ca136426781231b822b4a0ddc351001e005476683071a5240440858ad302f6088a0b2c00f002a0a5402e8d290082403c470823704ce346c170856b042a0ee447d4151801e00540a881051e5e2bc40b28a4d0c0a33e20b2c21502ca1814467416595e2161c10a816482a3003c7668193034e05e408881bb09b2054409141bb801e00547978af10b0e06ec526860519ed059647888cf06da05920ddc21511c9069e0078ecd002a21c426d8af11e02064c0d3805d21fe23820d3c01510e23c0415c84db0b0e069c10a8cf6834f003c00a88e48327003c00a85270326277445b891305a2084c0d34193802a149c00788b3032506e647c84d711e1069e16d818a83270b6c08f818b8ac632220bcc00f068d015e2cf81a6805f116466f8bf0801f)))) (q (q (q (ReplayFast.packedGroup 6 0xe4399805b00ba181c59e805f155e2b64300857f0dd2053c01c805b0e66177475a8b711b22184403a81750bce2b2432f889d138e29cc043c17d1b31017e01a8009008a00bc01c873300b601743038b3d029e1ba42d381751d6a3a1c14282a3059a017c2bf899115ce2b3c55a886d0bce1154060405f8bba36446e685e708862a4202ec475234e39c4700842f01f1016e37c8094805f0174022805b005e348c1d8402f80ba016c01a800f008a2b8c5188aa10b1218bc0178ab080bb011402d800900ba011402d814f1e9600d4007800911262ac4434817505ba2b2c56f84550bce387c07d898c80b700d40078698806b002402281930e66021c0a786071daa00d448d805b211e02e437485a722b60164142819905460b346e6805e80b701140c980090e66021c303803512363b5409d851500b61c8405c80bd1d52456c60c8a6f04ce03145548589176e27745418b2d170a2eac5138e7909c61a9471386810922437a062c0c5170a40345d540c5883237342c982cd06b502f630387d3055602f4554858915e102f605c84490136028630281190fc62f3a04dc7d7038900d60a78095006a0224045c6e916e100d6780814f012a1ccc30380d9074a0eb401386e902ea022c0cc8197006a03cc0e28aef0afe2bc204ac515075a2342043c0450326021c39985fd089203143f780b9012a12c46468f65189a0c2c4ca409595e210fc57785110b2a34741ed83df03022b4a043c009008a064c39983cd075212c404d82eb07723ea428e8a0505ae0954791897519aa0cba032c5e3132901860e9915e80bb1ba42d382dd22b6028202dc05d00b305dc797897e808b016c562808700b601642548009008a1ccc032806115861cd455e85ff0e1e18c4560903f151101860308038810f016c56340618bee1be428a8d95075a03641d283f70bb6009c67880eb09fe02f202dc05909520114399805b0072112405c806117822cb41de8df3194d018601c891b0e66040c25480390172112448d87330a2a2dd4653806b1a0a1aac3508631152e03342c480e680b7016404a805b0bd21b242ff405b812a01642548009008a1ccc5c289dd176e2f04596806109ae021c5e18511077a37cc02d83031915021e3998bc1165a2e1426b8515075a0e941fb80871755025602c8009008a1ccc03280950bd217fc387863101aa182c07a85f7167a06bc0448df31a520ee47d483cd0e8a0b3475c85b70b621b747c184370b263b8c30e83e7086903d60048515075a0e941fb81ae81ab016404a85e90bfe1c2435384a900120114399806501aa03d46828ab281eb17a42ff870f0dc21c243538d05150e1e0c55a409580b20024022806501ea183c3058c87055a17dc0448d2907723ea41e683a5059a099c08387451d721b747c18ee306f2390c1f3817b1f1610dc2db86f10cc602541ac84d714c9041e28a83ad07ed03d602c8009008a1ccc03280f502072bac54b8add077a032c0e340f58952035637c85151b2a0eb41d28027026617dc07184ff1a79032e22190ae80b301141d48039158e01141d480390e662bac0328009008a016406585f707523f2c29983a717b617542eb83af01162da40998d3d136642041c1905501aa2dc415182530369035677581fb10262eca065c045075200e42fb80b908921ccc29883af074e37cc00a8af9191a329c4b283bd189a0c2c4d040158bee14c400a40598df214541d783a70aa22be46f3404580b201141d8408d89ca1b0a02cc00f15c60114004806501aa11240078a8f15aa0234065805881b7180c28340d5801e011443d8449151e2b8c55f8ad5011a01647be83f91fb229dc5ab80da80b32afc547855d15be0ef465483d11bc2367465a84e5159501160078ae3001e00240328045151e2b5455f84430e82035425480f50bf608c402c40f5801e2afc5478137077a2b7a06ac00f15aa00240448111075637741d181c115f205ec47e833d163614f45654045801e2a3c56a8abf15c6110c0228893095203547be83f91fb229dc58c80db8eb62b9206ac55d15be32c41de83cf195901160078ad5151e2afc03284430bee03541188d3d008a03d457240d5801e2a3c56a84430012019455f855d01b6035409580f599b62b2a06dc3ab0df2036c011875c81ab2ebc5c98b211772014c5de40c59c022baa047c4e509710196047806500721ccc05c8449095e0a5c5638af115ba2bac02983bd15de2dd465340658012023c0328089077217dc083853b16e214546ca825501b22a2a032c065011e00e40fc8449095e02e40f04065811e1ccc59d82970752026c23a8735234e17fc72984430e121c4435386cb20be218c0f580650fb9023e00787ba80cb137c7dd404f827639ac1d680d9063608d42a384a0808304ec2c8403585f20192005c60309ca0a92004c009001630aa004c00900162a32004c009018a023c01a40098082002c01a804f1522179c00440c58bee01042ee800b006a03147be82310ab6144c1fc8e871f12251454a83a5150a136422081bc818b002c01a80c509ae136454283a9150d031600580410e6a00260048a950fda1ca4496408f89ae002c02782971c222a1a020c00b152d00d6024800b8016010456d400b811e01041df80d5011e01048d38f91006a013c374800b1d0e042c07a8ab7018a3d4207ac10b234e04ec6918e67032a0e3c062c5e715d1) (ReplayFast.packedGroup 6 0xe6a0acc00903b9055e00488d682ab0024861415180121bb20a7c009202904f60048ebc82771344321403b801200ea09bc009036504ce2d09138826300240c1412d86de346a095c0710a7d049628a8426823f162408f412380ba00e208fc4410af90476288863e8053017401441198b3e39f2089c0092109043e2fa890d0217446c20d4107828e0f92022c045124504161d48038820711245e540f996560ef45cc40f780122c2a07ad18701b901160228a3281e7052c06e40e1801245ba01ec03d01c206dc09040ef872606942514099818607c204bc24b0132025c19f81048133002404c40eb85220c947c540e780123dcc002831681b315b400b40998aaa27ca04bc98509ae262a02ecfa900ba37743bc80e101de01bc04c83ad074a009c138809681330ee415d805d0ef201bc6ee80e1140a0ea404c80ef031a061c87d8461098609647c58d69000a147425480091ab9026602e8ddd0ef2038403785d10b9e0eb47d483b9140a0aec1d28099030e03641f38c4f0ac22dac6ea89d881b33e2c3e484c481333ea402e877900de377407083ad074a009c13880ef012f066c04c80ad1e16036202ec09701d603bc08080e700b903be1d283ad221e195401340eb874a02240e081d31d8a025c8878515075a3aa41fb844f1bda03bc2ed8613017638ac1f48b1b00b9025e06e81f303ea03cc07583ad012e02240e084111f520ee43228c3d07ce1e445b881890fa9025e06e815b02d207d404480f301d610440808fa9075a1f54135829103e60ee43228429093a0f9c1ed800922de025c84281830142110c80e40f3821e3b12075c00901ba053421b81f503e607947d483b907520aec31e8421210a3dcc26b905f0d8a1a9c6828e79014235d40c140e7800a30f206ec24b00b903662268f8a81ab01f48818c5481a700241258ee6819b1394267871f185a1af40f286708193099c06e84bc818b178c1a640bd80123dca055c00907c10286004839b158d023e22b808e8137156c0d04095812a025e4c0800913de0cfc54b4095801200144398a9681170024069408780122762017c2db005e19141534061823a044402e405f8012000a02ec0090431016e0048ee680ab161c07b404f863e1612025cdb30bae450201dc03b068100a60148515234a09d41d682d50ebe2bd46d98887198e1882022c217042625e400288be80833f34342403b800a0862017c0ab01320b82015c26f054d007e2cf823c803b070c03081c0802b0914677400f8866191a004c24b005e0054004800f0f1e00ac00e8231202e186c7c3401d8012007c007878f221e01b400e911f0ee600ec3c687810ede1e948c18c2f021500ee3cf8008803f007c6d590451a0d0056004801500570e843cf40158012007c01585fb0462010400a402b8056002400a910f00761e343c282890f0100ae004801f001e00ac2fd82310f1e0106289855b1f1100ae0048789002a443c1d4802b0f46447c3b8907b1d6a1c9c01dc7c10f8a1ec43e387b900a61e8201ac7bf0f8d00be6b58da3001100ae15986290b061f0a00ac009001e1e3a004cd6b006a00240178015010e04ec1408532801300d402080150076021c6918009005e3b3406a8c2b011600ac01c81230b121ba402c900d066e4084064402b8a26022402783a5075a30f47d48f21038601542a283610a3d005601a80451cd600bc7668035008a30ac0458443010e052c004803b033a0a1c389804b0246112426c8589002a2fdc02f8bf9191a30940889091049e00ac1ca8f59068a38a2025c7130a2602241d483a5075a0ee461e8fa909522dac0df82bb1c8a11ac2618f52808b021c01a802f00823f2c02d8045009637cc61583bd1d9a30ac091843d089232a202dc5f700b5012e8148ac6807700ec17b80351f9600bc025834702621582025c009006a00ec17b8021002200bc02585fb046a0a0c8ca833104e2381404588e11d6a18042bf8a9308a2025402e89af0135025675a8c2b1d9a0ea422480391f7a025200ac0150951012e01d80351f9601060178560807700d40208087005e00ec09d8097009e2fc43e9804a812f00ec01a80410a26021c01784a71d9a30ac0458443017a048c22485890dd23e9c75a8ca5012e2ae443880a1051d025e31780968183138c15240bd807600d40208513075a0364231403b806a010428985fb010e00bc00480bd01820314066803a81ab025c55c40cd9722017a064cf2d15a503162fd8513075a0e94013813301c6012a060c0bd09510256563809509c613947418ad2812b022c22189a7012a18145f18249119d02f601a8e5900810256221867700cb177403240458d662baa020c087006a00bc020802f006a021c0228ecd185615842548df30116110c2fb809519ca32c204ac49700b61122045c3bf15e1016e1d280d9075a016a022c045075e0e9c0138af9026617dc1644087805e0d1a02fc4491cd600e4389805e807700d42a78449005e0ecc01c803b00bf02e46268c8d184a0c2c12788b680bb0f1c643405b804e04cc69e9047066501161d78550806b00bc00780c915c900be0048045006a00bc399803900b6017c044805d029e022a02fc009008a00bc01a803900b61ccc02e86e9006a0024022802f00721ccc02d805d0c0e017c5748d350e12195c55b814f16e201d40ba899310de292c0438ad080bf00d40048045005e)) (q (ReplayFast.packedGroup 6 0x17942ff87090d4e34140ad4015812e17cc2fa8099002a009411c806b15e2014c04685f5158e17cc06985110c020b9c2f284b2811b034c04b8bb517322cac07c80ca80a72bc400a8025047217cc06985f5155e014c5b34025804a01ae2fb8a02804b009456e402b81f63242012c3b1004a17cc069802b170a01ac029cb8300a62c1a035c02b16722e1422085f30bea12a40358b75016900ae012802b012e114c04c82e70be6034c2fb85f50bca02342e68df30952112405c8961194e0b2c29b8c9e811b17d4254844901722fe2015c02508a6026417385f30bea179406980970952112405c8df3194e2fe48cd80f8804b026400a809704963b542fa8b670bea2d0c2f980d3004a2e64300858317361654220802b14d636140a28890805718041b68418804b17d45cd85f516861744012846f214217144488d8514d60db41528e7f1c1d00962fa8b430d561a8437b83db0175005600a80950bea02642f980d304963b542fb85e5005640bc0e68097004a2e345178bb5077a0b9c3804025a05e07340468a2517320b9c012408d8886014c5c1808d175100ae5e18bb7146e2e6c5d5851105ce050a00ac5f301a617d400a80c709522dd45cd8bab152a2edc1de85cf09ca00ac1ed805f1955031e00a85f5013217cc069824b1daa17dc5db8a3717362efc5d582e70a1a050c54a40158bea02642f980d304963b542fb80c7155e2d9c50f8b6f05ce00545bd850d02862c1a00acaaf16ce2dbc27284a9160e01ac5ba84431956005465340c78bea092c050824b0226025c2f980d3025e025204cc24b1329007e2f9801e807f072415780990cca00fa049c24b017900fe01f8092817f00fc33a40b3807e19aa01dc16f007501d626a86810d6a05f40648d8a80cf090c027405f8c3e15d2027c24b010d013621283fc809711042c48e0f06a61062024c9ad108201dc489404781c6070201fc79d001200fc3b387550686001439f403f8f3a002419f87668057139465f84570bda0ef45dd40039b6609d417e8369070e041a000c5270496022c1218113001200c400180dd0002012401580bd1a4602840708443007e336c26c813102aa1e24027403f8bd217fc38886cb0e1e18c40048003033a03740a585871a76110c27685b70b5e142415881610186359433c402b8496002401884d70a0a18cc0aa80a120c604c473c86ab0d5a1b5438885ff0b7a054c0704001807a092c0158527001203cc06e808b0062000c12180e1007e05642f9859f0a36011c3d48d7902620f6c30184cf02e6028469180bd009238cc2218179029239943498fb707b20b3c169836f09d2139c03380010ca1011e004800301ba149c0aa8505088202f40888d230142336c0988da71a02036418a403f8496002400180dd007a149c01f81550a0a02f469180a102ce012201fc009000600f412582870a4e011c04b803f0179011e004803101ba092c69180a1009205341de8585090204c201fc5e70b1e43ba01ec24b022500ae0ce805e804b14446ad903e803b0e447264011815604f44e9400d80120044012804d007e348c023804b028200f400e800d01120a7c09290f71cce00aa01ec04b007e348c0088009004a0134125811b021200f47428192809700fc691801100120094026824b0d363a3c0258109032619540cd404b9a4617d41258074808f00fc69180111c420024012804d0bea092c023804b0d363a3c0d28027021201d60ea903103b2304c4a1810f0c4d012e01f8d230496012c01e82a88097011c01f801100120094125800d024a412407682ff04e60a8a023c3b9007f037422c85f50022009403a8623016600fc004804d094e451c023804a8167148c188404b809a092c17f804b017e3d3a03ac03f00120044012804d0bea167c72e8d790a36361c01380e301ba129c7a580ef01d100fe01f80dc809b092c08540258022020400c8024805f129c06e40258556004600480310022006669180dc80231e7c12580dd0032009425380111abe45fc026802f05b2021a017c011094e11640178d5100e900be25385f508b2127c27e84fb189e00ba03ac5f5027204d401380750f3602c41e0849a80eb0e14136813e809b0094154403f894e11646a8402580da03742538019002200fc2fa8025009a008c0598b5e809b01b4008803f074e009a012c06d01ba129c00c80111abe01341258f0122fe40bc7de807504963cfc05c8e2901ed004625384590022008401282fb08fa216460e90368033037425385f50496002422c819902c62c5c7f381a7018e004404f82a307522b7416680491e7e006475f8af0818f00240d382a700da129c6af81830bea092c161803f018e2f6c0b841a78bea092c22c80711c1a0b0c7a3413f8ebe04fc1b441a5804a066a0d1c0030155012e09a8f03004e2c4c02580628337148c139802a832f009c57a90ec832b253c0df40d580e617aa015c577181e15ea006c00d0106178406a802b09e1064e0138e210241062e3018860808f037c02380e28037006c6804187994e32cc29c8c9e82af00140ab401b8042006c6af864a830701b46af8d768303062416a85490ebe05fe30d85768253143409441798886161c7198e2e81b3116c39c8da9031a03641c989170d22243a06ccdc101b105de09983c882eb134c3d34099839202620b9c5e91e9902fe28d80be82d31374238415b8012) (ReplayFast.packedGroup 6 0x1b343548e6d061a05a201dc08b0022000c287824b0262177c00c804900730284018c13f028a0f7c22b812f007a0b9c2f884e50525003e8208003001e099c136827100720a7c018803b009a138c041807d011e063203ec00f00724104133826d053e09c4018803b009a020c2718003011e01f2041c4e30006092c098808b0022006408e818d00fb07140ca403b801e099c136827100720a7c018808b0022000c2c08565049604c42e985f30bea0d9c069818d007604dc09d404d801e099c136827100720a7c018804d0c4d00c6166904101160044001850f0b02092c018801500fa189c2c985690dca014c37885b080fb01f43bc81c303121f2407380d880fb034407540398772003c13690410006092c098808b009a020c055813b031a0d9c2ec8039038a071c058807d016a06fa09dc13b0c4e17cc0f180d282770044271811d8a1e177c09f812f028a009417383df0be205aa055c0191afe138c0cd808f82760512041c00f04ce022c00880030a1e160412581310ad21bac35e808f1afe138c041819a811f022c00880030b02143c00782670ad21b9c3008565049604c40978145004a3a94229803d0326024a041c12f028a159c0ba808e809b022c00880030b02143c00782670b2615a437586a30c3200ec1b385d9007200f402986b9028900ee04580110006160428785690dd61af40bd818d007a051434189c1011d003e15183650ba60da40c2847f033241040078d53057a094c62782411f520a9c2d480831cf606dc01d8626801f0b341b285d70ba60b941b4818d030a410404580110006143c2c0824b0bbe06946238c4f05b2003c31385ab085a2df40698f8b023a0512007c17b0496138c026842b001e1e6c7c580d3027e047405581488007000c07841378b2603c4288856900a600f43758145023a1a8c1ef82cd1eb635ea045cea919fa03c4098808b03c9023e0f380928117017409b811301c203dc39980d30a221654045808f017a079e00c802482770f7c029809302761aec01e86a10ded0796754805d031a075430e83670bb224640e941d5831a0594077803900e60e7c0ea411d83ca047437286f100a6101401e41e58b2a03820f1c59500a5075634d819682cb06340ea40ad815a0274051816483c336342bb41df87be03c20eecb8921b1076e2018152827f133c269813e8043073416381d3019e008486541d981da033a04ac3d50129075e1de80948073131c01c41d5899200e20e9c4cb007107462668038839f0f9c01c41cd87de00e20c7c18f007107261fa8038838f13e401c41c589ee00e20c8c191007106360c68038837b119c01c41bb88d200e20dcc461007106d62ef8776809b01bc02640cd8c06033206dc4cf01b501562ef8054810b02141d840b380ce02ca02bc5f300ad06ce88e846c8053443c014415182a203848a4898a8363110c04a41af8306025c267858500710106287821700823f720d6c55b009d069e2f180011791069616b804e834703ec18080bc83430dd47ad81b082330ba41738118833713cc01c403b9aaa00ea0a9c151042e054a0ccc2fd0c7104260338108832703c404a8831007206343fb40499d3a00e2000c001009100ee000803a808b00040224035800200d202cc00100b102e600080b880670004019418380023f020c0c0010fad05e600087be81530004054417380023bea0b8c0011e0105be0008e8882cf00043d6416380021d820b0c0010e75056e000879882b300043cf415780022e6a0aac0011499054e000895682a300044d6414980022d0a0a2c0011551050e0008b62827f00045aa413d8002228a098c001132904be0008a02824f00044b1412580022502091c0010e95046e0008bb6823300044f6410f800228da085c00110e1042600088ea820f000447241058002224207cc001111903c60008aee81df3aec01c40ed88b600e201fc0c3007d03a681580388003002400040319f5209c41d1803081cf04343ea40d98312049a067c4c50071032e74180388193075c465872c8157180c22b91250bda3452045c91f0129016e7478038808f32dc04a401184960042018c3ab01e100960ab80a0800300c40008105004900e612581308003000401c824b008e025c08980bd00b634d438486a70496038473c835f1a0a054407b906302b5011e012804384961ccc0434039849600240d140018072002401880ab0116010c00a814d000214542998733008d000601c80ab001200c400081190b9101ae17d86c0800300240188015008602ac01c814d008e3654045800100d61a6c1db87cf0c9609e473e80c7048214b2023cd8d0aba0eb41d281ab0c3636c4236840d008d02d658d80dc815702ac01cc039004902ae05a800104960eb405540b5808600240008031049602d405540c780fe03541208411217a033c12f40bb831201bc0c0827b06c61bfc01340b580de00e40c083a504f60d84591406b8062092c75480aa800709d4153806d00fa020c0018189030a041a021c24b000202ac03580090062025c00a812300721ea48318043144611442ff87090d4e02662378092811b038c50e408b8496022a035c06b02460092035c001049602ac0048031049602f40a8808d049605440d0806a811b092c043855b00d739dc02d4025800201aa00ac015004a039a035c24b0155014e12580e0804b005404b824b0bea))) (q (q (ReplayFast.packedGroup 6 0x1124000402198d609cc4db801b854e10342bd4001800203d406e800da28e129c00b801b08b235446918183002200342fa8e8b015243fc0788c651e9626dc5818e0d05f643dc01080d30c06331200ec2170261000606e802f002e014469184a7005e005c22c800d0aba17e400e849b0002066a00ec017003a451a000c8a902e2060c008860319ee180c4548171030600442ef8153036a38a43668001180e0492017c0dd094e32c200bc02f1b72005c01980dd094e045c85c876d010e0e9c39990448067005c06e84a71c46412200bc033002600cc0048035022a0e9c00b910f0a2a00e200bc009006600d408a83a901be03c401b851916d201bc00b4037801200cc01a83a7022a00dc037803995ea412201bc0f1001200cc01a81150752037c00b82fb2091005e30083a708b23d1c589807102ce05840e983df002e32740914017802e178c203403581be050438d8e95075e0482019c033075e002403180df16d24122019c45907520ebc004806301be0e9c01385d316d200d438c8d23013e00240318f5d075e0e9c06f8b69006a1c640ae8027040a00cc057809d010e0b7c12d40338752222423d800900c60ebc1d380df16d200d438c8d23012202e40ae8027040a174c6a184590066035c16d82610ab6034c673849b0c32061a019c00900c60ebc1d380df16d200d438c815d004e081410480b1006636540f085a320ba096c8c940338752222400480631eba0ebc1d380df16d200d438c8d23012202e40d380331d6a060c2e98e87006e138c33b8112806f11640af804319cd00d62e98459027200640ee40318d1e0382016c059000602a2011c0e10b1203da00bcdc502c5004e0018017002606340358023005a01cc34d8048805b06340b281d30c3a3d52011c1bd0392074a009c003002e004c01a8e8b0066008c30d861d1cd236c413d865b0099008e00b802d06ca09ec011402d85f6008e1d283ad1645004e0018031002a005c01183db008a00e42ec85d705f615d42bd8c7d00e20d8c01680130d362c8a016c04f000600c400b802307b600e42eb857b008a00f41b18071002a176463e8243005a0eb41d28af4805b180c1258ed5012e1a743628083033a112405c803b037e00dc6f88503096e3044634802d1e72024a01dc0970ca500e60018017008a008c1ed80310072025c01d83670c36180c069824b1b6200440928053011604c201dc603008a092c0188ed5012e1c7c35e8003002e015413d844720ce008c1ed8083002a05ec32d84bb09c6189c2d28147007601fc05d84110dfe0eb477f8084807700f40018009049600c476a80970072020c0228055002a005c13d865b0c061c7c35e817b0976138c313859300da00ec029405580460f6c00180170af2186c1b240458006092c05440238006092c0548023000600c40418603012e092c76a80170e3e1af425e817b06d20dac2eb817e8047000c12580a9000600c40418603012e092c76a80170f2a1c7c27186bd097a05ec026808f0a4215d42c980130e3a1a841d280b90832100c0a140138b26004c0118003002e09ec85880710062020c301803901a6025c1258ed500120044043806d018e051c22382e5188617bc0228055021d023e12580311daa000c04180970f2a138c301871f0d7a12f40bd804d216201c400b808f0bae2bd42ba85a5016a4232047c24b00623b540018083012e1e5427186030e3e1af425e817b009a1c5c01c80d30012005c1b3861b0aea142c0978f1b0261023608d81271316022e10b805480fb00f465f802480db180c38e86310e2e034c125801102a2091c097404d8062005401c8003002e09ec858807104963a4c2b98627070e0d742ed8e5100da029434d804c80db0fa4058807f037e070458d80e4809b023467d40398062025c1258ed5002a000c00b90f722ca02a41ed80391d160134041879509c601b44a1835d1ca101b60018031009a020c1258017015200e47458ed5012e180c38e86d50e3e1a8c8b283db18ee005403681330c061c7c35e84bd02f6167c28d807d15ea06cc0d584470bb62524071903103ea3322041c455012501f6301871f0d7a12f40bd869a80db3a2c00883db012e02e40ed852e809b000c00b803922ca00c40e683b0809306ac013861d01dd00e60018017035a3652018c0090006005c1258031007243dc2f9851b22ca167c0249119015a0e6409583ab0149012600180a91e7e04c40018e8b07b6005c018814f0c06133c38f86bd197e079a01cc003024a00240978003049602a400780090072004401e916b0006005c01884cf0bc6180c1d4803b8096051201cc0d30006005c018824b0152163c10b80190072133c0a740398a1a178c30180550e2e043c0c58156806341ec0c680ed03a601ac34d81c91629003e125813080070024007800300620d847d440318062000c3bc800f070a0564064403180061de404481c1001e185c0518f23020204340cb86ff06ba3ea2001c0490072000c69280dc8007012400c808b0022000c287824b0262177c0c68031004900e602480190076003c001824b0262022c008804d0a1e092c2ef80390389013683d838501690126007803b070e0e140458003049604c4024818d038a01340df80dd02b22c6a026c06d18e500ee001824b0262022c01d81d50093004407b86010bbe0f7c029803d0126115437b8e0f0d3e) (ReplayFast.packedGroup 6 0x14c0a781190362133c18785b70b5e055409782cf05a6165c020841319d60df400340138016001400080131bfe03c40078183002234ac09240138022004c2c3805280270044125800b00b2060c0988287001b177c0ad805302aa00f430280c50362019c36286f10a0616dc20c8df109da13ac061800c80170374125801302e2060c008800b0031005e1258015800a0004050400b800602041258003002605c40c180050022177c0008e8b002e17942f980d3002a002c30180a10e2e02340eb84570d5e3c72005c5cf039a017c0054017800a005c23b8005002e03b430185d51d16092c001801302e2060c00885df0002006c88e8d5f04f61c5c2bd86b507b601f200dc24b002605c40c18011003343fc07840178496000c0098171030600140088015029a0e8c1d58af50bb62c0c28d80d30062180c0e68020802b092c0098171030600440788125003a346a006c2b1017d002e0e681d8800b014c00a8183000a002c007817301260c040c087df0006180c00c81cd004a00f48b28d0f01a61aac34b81b1008d002e078800b04963b540028601002a060c0b886110cbe04c40c0810b012605640018017004a003400d845108aa016c0cd804f02f6063c06781a1039e313a00dc24b002a04c4002810b1bee024a00bc0f10c021dea005c24b1daa00143008015030605c438f86ad0302024c238824b0262024c00a845308aa002c01240158012004c007916d001e0c0405e8097001e000c0aa8605060200b400a812500ba0044002884e802b00140078155012e005407885e3060200b4302871d0daa1a743498287002e00446fd80d300ae00f40d883bb0129005e002800f0232055406e8097002a03c41438067020e026c069814b060200b42f1819d02b6001430287170d021a74378803d036216bc2db8df10cee166c01f81cb00d20d5200ac5e3060200b430287170db60054092806722b2041c0698017042e04b200ac003060200b402e90ff002100160298023005e161c008857f01e205e41d6801b000a07346d883a5004e06ec30c80ce800b161c008857f01e200bc014815502f2161c0088dd50262001434280150d52161c008802f00ba39e407c401581fe024a002c0930b0e00442bf80f1005e0eb40bc8005003600dc06a83ed006600d480e8dd50262017430584551852138c01c8267002a01d40154015820a119400a80dd21ee04d450384a480730ba430683551b160de40be810508ca005406e89431afe04d42b8823f094900de0bc8587002215fc078802f1baa04c402e85150af6099c6c5817d021500d601981790b0e00442bf80f1005e3754098805d000a145430583db0af6099c01a86871b1605f425b8a1501f100d601980050c161ab43658503096a0262019c1b1000900be2c58124800b161c00881790b12053c09880051baa042200dc51504e6006a00cc0190005002e2f1818304963ad400a8003033606e4005805b019e03c47438d73094a37440aa802f0d1218442bf8052805f066c00181b9019e0f6c02d817b001603c485183790c4e164c2a1839d1c9242fc008400b833603a2001c24b026200f402981450496000c1a880590c0a178c08f80230496000c1a88059007a18140a284d90bc61c5c3408ea10d4200bc0008053001202840058cd1054a03b427184ed09d6056c09780cf01960f6c0bd8d7b2146364c146837b016500be12581310006092c76a802306a2016401e809700a602e401780f101ee02f430287170d021c0c354871d0d42403466882a50fbe428470784091a0a386c0e580b709c603f41ed83dd09de114435f81d10c7605ec7ee8078805f092c07b824b1daa00f404b805300060d4402c860500960ec2001c24b0226014c019803502aa008c125800300263e040c180370e3e1ab4351865d028a003409280a1021601dc5a483db007203b40178f9b03a500e605e81811a1d00be0c1871f0d9600ba01ac0350216004c0aa40358496000c0b78155001a00cc011803d006e003c0298039024a135438f86bd0d460514012803501b61a0c008819f014d00e62208144806f092c03240358096077c5a4403382aa092c08980130216000c092814500ee004c0018c7900a61104081402f806e1eca001c02f02aa03c40198053049604c400181730bc6008c3008145007203b4089803b07b600d201dc6011c1d00e6001824b026205cc2f181830c021c7c35e800107be01f201bc1830e3e1a8c07680b91c52100c0d483db027a00d606080ce80670024001824b026205cc01180f10c0200cc0a2803d006a0f6c2f18e0f00a500d63008003007a092c09881730bc6060c38f86ad006a068c0854035849604c45b68d0f004a06e40cd80ce8067008c001824b026205cc80680bc805f055400982aa8047092c011400d80260032010c19103a500360298009025e049400782e7001a042a00cc6030c02066c07480f0801b0004049858b06023e040068603010637da006c3010b16044c0438001012603ec2f181830372066c02d80cf02f60f6c00680f701d203c430087170e061b6c33d8d9f061e034c10b80178e660042006c07705c62d22000c0f501ba000421b800d0171000607a8001005e006406e840f0816451c0c18017002205347a58033054e008413880f11d6a43fa019c14d1e96451c0c18017002202a487f80f1136e15ec1049048805f)) (q (ReplayFast.packedGroup 3 0x512001c3ff00050006008800b000e15740048005000600046f9828701a6092c02c806701e6037402980a10b0e075c0078183001a04c2007c28707fe02240888c390386117403d816d18450026005815504960384005800f000e034c008824b002a3a2c02c81250c0a17b400181d7042e08742ca80f1029e05340d78128800f005c2f98005000600040098007001203c40bb801f0ac609541dc40098496002c02c80050022177c2b285810012044c03080cc8013000c002800b01da1d12003c013033a002c002801100023a2c6ff800f01e20494125805900060ffc00e8d2b1cda1b3c36c86d10d021b6c33e86f10012) (ReplayFast.packedGroup 0 0x400280030752))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28191 : (runProg 6 (evenMask 217) (s28191,get4 s28191 0) p28191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h63 h64 h82 h94 h96 h98 h100 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s28191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1933,(R Z6699 u44 44),Z1933,Z1933⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z289,Z5013,Z289,Z289⟩,⟨Z1073,(R Z5582 u124 124),Z1073,Z1073⟩,⟨(R Z2210 u44 44),(R Z7486 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3589⟩,⟨⟨Z467,(R Z5185 u124 124),Z467,Z467⟩,⟨Z1288,(R Z5666 u100 100),Z1288,Z1288⟩,Z2463,Z3839⟩,⟨⟨Z620,(R (R (R Z5340 u32 32) u96 96) u100 100),Z620,Z620⟩,⟨(R Z1579 u63 63),(R Z5781 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u62 Z2777 62),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4899 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5474 u112 112),Z917,Z917⟩,⟨(R u71 Z2007 71),(R Z6852 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z325 71),(R (R Z5039 u112 112) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5602 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2239,(R (R Z7628 u44 44) u52 52),Z2239,Z2239⟩,Z3675⟩,⟨⟨Z487,(R Z5219 u120 120),Z487,Z487⟩,⟨(R u28 Z1349 28),(R (R Z5696 u100 100) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u121 Z2550 121),Z3878⟩,⟨⟨Z654,(R (R Z5361 u100 100) u124 124),Z654,Z654⟩,⟨(R u65 Z1704 65),(R (R Z5820 u112 112) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2863,(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4950 u124 124),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z969,(R (R Z5513 u32 32) u96 96),Z969,Z969⟩,⟨Z2044,Z7038,Z2044,Z2044⟩,Z3382⟩,⟨⟨(R u7 Z341 7),(R (R Z5102 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R Z5620 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,Z3756⟩,⟨⟨Z540,(R (R (R Z5245 u32 32) u96 96) u124 124),Z540,Z540⟩,⟨(R u28 Z1402 28),(R Z5722 u120 120),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R Z2637 u52 52),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5393,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1802,(R (R Z5866 u120 120) u124 124),Z1802,Z1802⟩,(R u57 Z2941 57),(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4981 u32 32) u96 96),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5547,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u121 Z2121 121),(R Z7290 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3469⟩,⟨⟨(R u65 Z418 65),(R (R Z5123 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5639 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u62 Z2368 62),Z3789⟩,⟨⟨Z577,(R Z5294 u112 112),Z577,Z577⟩,⟨Z1487,(R Z5748 u124 124),Z1487,Z1487⟩,(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z4308 u124 124)⟩,⟨⟨(R u71 Z748 71),Z5421,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1885,Z6405,Z1885,Z1885⟩,(R u62 (R u57 Z2971 57) 62),Z4795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4847 u100 100) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5454,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u34 34),Z6733,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u62 Z3182 62)⟩,⟨⟨Z293,Z5017,Z293,Z293⟩,⟨Z1077,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1077,Z1077⟩,⟨Z2217,(R (R Z7520 u52 52) u82 82),Z2217,Z2217⟩,Z3596⟩,⟨⟨Z473,(R (R Z5195 u32 32) u96 96),Z473,Z473⟩,⟨(R u28 Z1300 28),(R (R Z5673 u100 100) u112 112),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R Z2480 u44 44) u64 64),Z3859⟩,⟨⟨Z631,(R (R Z5344 u32 32) u96 96),Z631,Z631⟩,⟨(R u127 Z1597 127),(R Z5796 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u62 Z2786 62),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z4908 u32 32) u96 96),Z35,Z35⟩,⟨Z941,Z5484,Z941,Z941⟩,⟨(R u71 Z2016 71),(R Z6897 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319⟩,⟨⟨(R u71 Z329 71),(R (R Z5054 u120 120) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z5606 u32 32) u96 96) u124 124),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z7825 u52 52),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3710⟩,⟨⟨Z491,Z5227,Z491,Z491⟩,⟨Z1379,(R (R Z5702 u100 100) u120 120),Z1379,Z1379⟩,Z2567,Z3986⟩,⟨⟨Z663,Z5369,Z663,Z663⟩,⟨(R u98 Z1755 98),(R Z5833 u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u127 Z2868 127),Z4540⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z5517 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7124 u44 44),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3415⟩,⟨⟨(R u71 Z363 71),(R Z5108 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2345 u110 110) u125 125),Z3761⟩,⟨⟨Z545,(R (R Z5256 u100 100) u124 124),Z545,Z545⟩,⟨(R u28 Z1409 28),Z5728,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2651,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z5399 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u100 100),Z6081,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2946 57),Z4734⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4985 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5556 u120 120),Z1032,Z1032⟩,⟨(R u121 Z2128 121),Z7365,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3495⟩,⟨⟨(R u65 Z427 65),(R Z5145 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2405,Z3806⟩,⟨⟨Z585,(R Z5301 u124 124),Z585,Z585⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5761 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2741,(R (R Z4320 u32 32) u96 96)⟩,⟨⟨Z765,Z5425,Z765,Z765⟩,⟨Z1900,Z6513,Z1900,Z1900⟩,(R u57 Z3021 57),(R (R Z4813 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z5458,Z875,Z875⟩,⟨(R (R Z1974 u110 110) u118 118),Z6774,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z298,(R Z5027 u124 124),Z298,Z298⟩,⟨Z1082,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1082,Z1082⟩,⟨Z2226,(R (R Z7561 u44 44) u82 82),Z2226,Z2226⟩,Z3652⟩,⟨⟨Z479,(R Z5205 u120 120),Z479,Z479⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z5678 u100 100) u124 124),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,(R u57 Z2518 57),Z3863⟩,⟨⟨Z644,(R (R Z5348 u32 32) u96 96),Z644,Z644⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5804 u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u62 Z2792 62),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4921,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,Z5494,Z952,Z952⟩,⟨(R u71 Z2022 71),(R Z6980 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3335⟩,⟨⟨(R u71 Z333 71),(R Z5070 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R Z7844 u44 44) u52 52),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3719⟩,⟨⟨Z514,(R (R Z5237 u32 32) u96 96),Z514,Z514⟩,⟨(R Z1389 u92 92),(R Z5710 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u98 Z2589 98),(R (R Z4000 u32 32) u96 96)⟩,⟨⟨Z677,Z5377,Z677,Z677⟩,⟨(R (R u98 Z1759 98) u100 100),(R (R Z5845 u112 112) u124 124),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,(R (R Z2900 u52 52) u64 64),(R Z4616 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4960,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z987 28),Z5532,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2083,(R (R Z7168 u44 44) u52 52),Z2083,Z2083⟩,Z3443⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R (R (R Z5629 u32 32) u96 96) u120 120),Z1195,Z1195⟩,(R u62 Z2354 62),Z3776⟩,⟨⟨(R u28 Z554 28),Z5262,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1447,(R Z5733 u112 112),Z1447,Z1447⟩,Z2659,(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z5405 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1817,(R Z6155 u44 44),Z1817,Z1817⟩,(R u121 Z2956 121),Z4747⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z5564 u124 124),Z1054,Z1054⟩,⟨(R Z2159 u44 44),(R Z7388 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3531⟩,⟨⟨Z436,(R Z5155 u124 124),Z436,Z436⟩,⟨(R u121 Z1270 121),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2438,Z3827⟩,⟨⟨Z594,(R (R Z5310 u120 120) u124 124),Z594,Z594⟩,⟨(R u62 Z1510 62),(R Z5768 u112 112),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2761,Z4392⟩,⟨⟨(R Z779 u32 32),(R (R Z5432 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1909,(R Z6587 u44 44),Z1909,Z1909⟩,(R u57 Z3034 57),(R (R Z4828 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4881 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R Z5466 u112 112),Z883,Z883⟩,⟨(R u7 Z1993 7),(R (R Z6804 u52 52) u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u71 Z320 71),(R Z5034 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1100,(R (R Z5598 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2235,(R Z7586 u52 52),Z2235,Z2235⟩,Z3658⟩,⟨⟨Z483,Z5211,Z483,Z483⟩,⟨Z1341,(R (R Z5687 u100 100) u112 112),Z1341,Z1341⟩,(R u121 Z2542 121),Z3874⟩,⟨⟨Z650,(R Z5354 u100 100),Z650,Z650⟩,⟨(R u65 Z1698 65),(R Z5812 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2829,(R (R (R Z4461 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4942,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z964,(R (R (R Z5509 u32 32) u96 96) u100 100),Z964,Z964⟩,⟨Z2036,(R Z7020 u52 52),Z2036,Z2036⟩,Z3357⟩,⟨⟨(R u7 Z337 7),Z5088,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2316,Z3737⟩,⟨⟨Z526,(R (R Z5241 u32 32) u96 96),Z526,Z526⟩,⟨Z1393,(R Z5715 u124 124),Z1393,Z1393⟩,Z2632,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z689,(R Z5383 u112 112),Z689,Z689⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z5855 u124 124),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,(R u57 Z2933 57),(R (R Z4668 u112 112) u124 124)⟩⟩,⟨⟨⟨Z181,Z4975,Z181,Z181⟩,⟨Z1015,(R Z5539 u120 120),Z1015,Z1015⟩,⟨(R u121 Z2112 121),(R Z7225 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3454⟩,⟨⟨(R u1 Z389 1),(R (R Z5119 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1220,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1220,Z1220⟩,(R u62 Z2362 62),Z3783⟩,⟨⟨(R u28 Z563 28),(R Z5274 u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1471,(R Z5740 u120 120),Z1471,Z1471⟩,Z2665,Z4282⟩,⟨⟨(R u71 Z740 71),(R Z5412 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z6335 u44 44),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,(R u121 Z2963 121),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,Z5004,Z268,Z268⟩,⟨Z1064,(R Z5575 u124 124),Z1064,Z1064⟩,⟨(R u98 Z2171 98),(R Z7457 u44 44),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3548⟩,⟨⟨Z456,(R (R Z5176 u112 112) u124 124),Z456,Z456⟩,⟨(R u121 Z1277 121),(R Z5657 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u127 Z2443 127),Z3831⟩,⟨⟨(R Z598 u92 92),(R Z5325 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1553,(R (R Z5772 u112 112) u124 124),Z1553,Z1553⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4424 u32 32) u96 96) u100 100)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R (R Z5436 u32 32) u96 96) u112 112),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1920,(R Z6675 u44 44),Z1920,Z1920⟩,(R u121 Z3058 121),(R (R Z4832 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4838 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u34 34),(R Z6703 u52 52),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z290,(R Z5014 u112 112),Z290,Z290⟩,⟨Z1074,(R (R Z5584 u120 120) u124 124),Z1074,Z1074⟩,⟨(R Z2212 u44 44),(R (R Z7497 u44 44) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3591⟩,⟨⟨Z469,(R Z5187 u120 120),Z469,Z469⟩,⟨(R u28 Z1290 28),(R Z5667 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R Z2475 u44 44) u64 64),Z3840⟩,⟨⟨Z621,(R (R Z5341 u32 32) u96 96),Z621,Z621⟩,⟨(R u127 Z1592 127),(R Z5784 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u62 Z2780 62),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4901 u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z5476,Z926,Z926⟩,⟨(R u71 Z2010 71),(R Z6867 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z5040 u112 112) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5603 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2240,(R Z7641 u52 52),Z2240,Z2240⟩,Z3677⟩,⟨⟨Z488,(R Z5220 u124 124),Z488,Z488⟩,⟨Z1353,(R Z5698 u100 100),Z1353,Z1353⟩,(R u121 Z2551 121),Z3879⟩,⟨⟨Z655,Z5363,Z655,Z655⟩,⟨(R u98 Z1743 98),(R (R Z5821 u112 112) u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2864,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,(R (R (R Z5514 u32 32) u96 96) u112 112),Z970,Z970⟩,⟨Z2047,(R Z7064 u44 44),Z2047,Z2047⟩,Z3384⟩,⟨⟨(R u7 Z342 7),Z5105,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z5621 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2339,Z3758⟩,⟨⟨Z541,(R Z5252 u100 100),Z541,Z541⟩,⟨(R u28 Z1403 28),(R Z5723 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2645,Z4192⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5394 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1803,(R (R Z5869 u120 120) u124 124),Z1803,Z1803⟩,(R u57 Z2942 57),(R Z4712 u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z4982 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1021 u92 92),(R Z5548 u120 120),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2123 121),(R Z7303 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3471⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5124 u32 32) u96 96) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5640 u32 32) u96 96) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2401,Z3801⟩,⟨⟨Z579,(R (R Z5296 u112 112) u124 124),Z579,Z579⟩,⟨Z1490,(R (R Z5750 u120 120) u124 124),Z1490,Z1490⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),Z5422,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1888,Z6431,Z1888,Z1888⟩,(R u62 (R u57 Z2972 57) 62),(R Z4797 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4852 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5455,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1951 98),(R Z6746 u52 52),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u62 Z3191 62)⟩,⟨⟨Z294,(R Z5018 u120 120),Z294,Z294⟩,⟨Z1078,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1078,Z1078⟩,⟨Z2220,(R (R Z7548 u44 44) u82 82),Z2220,Z2220⟩,Z3610⟩,⟨⟨Z476,Z5197,Z476,Z476⟩,⟨(R u28 Z1302 28),(R Z5674 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2507,Z3860⟩,⟨⟨Z632,(R (R (R Z5345 u32 32) u96 96) u112 112),Z632,Z632⟩,⟨(R u127 Z1598 127),(R (R Z5799 u112 112) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u62 Z2787 62),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4911,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,(R Z5486 u124 124),Z945,Z945⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3320⟩,⟨⟨(R u71 Z330 71),Z5059,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7827 u44 44),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3712⟩,⟨⟨Z492,(R Z5232 u120 120),Z492,Z492⟩,⟨Z1381,(R (R Z5703 u100 100) u124 124),Z1381,Z1381⟩,(R (R Z2581 u34 34) u52 52),(R (R Z3997 u32 32) u96 96)⟩,⟨⟨Z664,(R Z5370 u120 120),Z664,Z664⟩,⟨(R u98 Z1756 98),(R (R Z5835 u120 120) u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u127 Z2869 127),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z978 28),(R (R (R Z5518 u32 32) u96 96) u120 120),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7156 u52 52),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3422⟩,⟨⟨(R u71 Z365 71),Z5109,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R (R Z5626 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2346 u110 110) u125 125),Z3762⟩,⟨⟨Z546,Z5258,Z546,Z546⟩,⟨(R u28 Z1410 28),(R Z5729 u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2655,(R Z4248 u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R Z5400 u112 112) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u100 100),Z6083,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2947 57),Z4735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4986 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1050,(R Z5557 u124 124),Z1050,Z1050⟩,⟨Z2131,(R Z7366 u44 44),Z2131,Z2131⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R Z5146 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2406,Z3808⟩,⟨⟨Z587,(R Z5305 u124 124),Z587,Z587⟩,⟨(R (R Z1498 u94 94) u125 125),Z5763,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2744,(R Z4344 u112 112)⟩,⟨⟨Z771,(R Z5428 u120 120),Z771,Z771⟩,⟨Z1902,Z6515,Z1902,Z1902⟩,(R u57 Z3022 57),Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,Z5459,Z877,Z877⟩,⟨(R u7 Z1987 7),(R Z6775 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u7 Z317 7),(R Z5029 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1087,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1087,Z1087⟩,⟨Z2228,(R (R (R Z7562 u44 44) u52 52) u82 82),Z2228,Z2228⟩,Z3653⟩,⟨⟨Z480,(R Z5206 u124 124),Z480,Z480⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5680 u100 100) u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u121 Z2535 121),Z3866⟩,⟨⟨Z646,(R (R (R Z5349 u32 32) u96 96) u120 120),Z646,Z646⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5805 u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2825,(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4924 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,(R Z5497 u124 124),Z954,Z954⟩,⟨(R u71 Z2023 71),(R Z6990 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3337⟩,⟨⟨Z334,(R Z5071 u124 124),Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,(R Z7845 u44 44),Z2295,Z2295⟩,Z3722⟩,⟨⟨Z522,(R (R Z5238 u32 32) u96 96),Z522,Z522⟩,⟨(R Z1390 u92 92),Z5712,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z4002 u100 100)⟩,⟨⟨Z679,Z5378,Z679,Z679⟩,⟨(R (R u98 Z1760 98) u100 100),(R (R Z5847 u112 112) u120 120),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,(R Z2902 u64 64),(R Z4624 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4963 u120 120),Z141,Z141⟩,⟨Z1002,Z5533,Z1002,Z1002⟩,⟨(R u57 Z2086 57),(R Z7170 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3445⟩,⟨⟨(R u71 Z369 71),(R (R Z5116 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1198,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1198,Z1198⟩,(R u62 Z2356 62),Z3778⟩,⟨⟨Z557,Z5264,Z557,Z557⟩,⟨Z1464,(R Z5734 u112 112),Z1464,Z1464⟩,Z2660,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),(R Z5406 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,(R Z6219 u44 44),Z1825,Z1825⟩,(R u121 Z2957 121),(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4995 u100 100) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,(R Z5567 u112 112),Z1056,Z1056⟩,⟨(R (R Z2160 u34 34) u44 44),(R Z7390 u52 52),(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,Z3534⟩,⟨⟨Z440,(R Z5163 u124 124),Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z5653 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u127 Z2439 127),Z3828⟩,⟨⟨(R Z595 u92 92),(R (R Z5314 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1518 62),(R Z5769 u112 112),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2764,Z4408⟩,⟨⟨Z785,(R (R Z5433 u32 32) u96 96),Z785,Z785⟩,⟨Z1911,(R Z6639 u44 44),Z1911,Z1911⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4829 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4886 u112 112) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,Z5467,Z885,Z885⟩,⟨(R u7 Z1995 7),(R Z6814 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u71 Z321 71),(R Z5036 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1101,(R (R Z5599 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2236,(R Z7603 u52 52),Z2236,Z2236⟩,Z3666⟩,⟨⟨Z484,Z5214,Z484,Z484⟩,⟨(R u28 Z1344 28),(R (R Z5689 u100 100) u112 112),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u121 Z2544 121),Z3875⟩,⟨⟨Z651,(R (R Z5356 u100 100) u112 112),Z651,Z651⟩,⟨(R u65 Z1700 65),(R (R Z5814 u120 120) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2831,(R (R (R Z4462 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4945 u112 112),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z966,(R (R Z5510 u32 32) u96 96),Z966,Z966⟩,⟨Z2038,(R Z7027 u44 44),Z2038,Z2038⟩,Z3373⟩,⟨⟨(R u7 Z338 7),(R (R Z5089 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z5617 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2318,Z3738⟩,⟨⟨Z529,(R (R Z5242 u32 32) u96 96),Z529,Z529⟩,⟨(R u28 Z1396 28),(R Z5718 u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2634 u52 52),(R Z4116 u124 124)⟩,⟨⟨(R Z699 u94 94),(R Z5387 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1765,(R Z5857 u120 120),Z1765,Z1765⟩,(R u57 Z2938 57),Z4680⟩⟩,⟨⟨⟨Z184,(R Z4977 u124 124),Z184,Z184⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z5540 u124 124),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u121 Z2115 121),(R Z7283 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3455⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u62 Z2364 62),Z3784⟩,⟨⟨Z573,(R Z5282 u120 120),Z573,Z573⟩,⟨Z1472,(R Z5741 u124 124),Z1472,Z1472⟩,Z2696,(R Z4286 u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z5413 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R Z6343 u52 52),Z1871,Z1871⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4774⟩⟩,⟨⟨⟨Z270,Z5006,Z270,Z270⟩,⟨Z1067,(R Z5578 u120 120),Z1067,Z1067⟩,⟨(R u98 Z2177 98),(R Z7479 u44 44),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3566⟩,⟨⟨Z459,Z5179,Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5659 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u127 Z2444 127),Z3833⟩,⟨⟨Z599,(R (R Z5327 u32 32) u96 96),Z599,Z599⟩,⟨Z1564,(R Z5777 u124 124),Z1564,Z1564⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5437 u32 32) u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1922,(R Z6683 u52 52),Z1922,Z1922⟩,(R u121 Z3059 121),(R (R Z4833 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4842 u100 100) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5445 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1948,(R Z6727 u44 44),Z1948,Z1948⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z291,Z5015,Z291,Z291⟩,⟨Z1075,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1075,Z1075⟩,⟨(R Z2213 u44 44),(R (R Z7499 u52 52) u82 82),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3593⟩,⟨⟨Z470,(R Z5188 u124 124),Z470,Z470⟩,⟨(R u28 Z1291 28),(R (R Z5669 u100 100) u120 120),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2477 u44 44) u64 64),Z3854⟩,⟨⟨Z628,(R (R Z5342 u32 32) u96 96),Z628,Z628⟩,⟨(R u127 Z1594 127),(R (R Z5786 u120 120) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u62 Z2781 62),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R Z5479 u124 124),Z938,Z938⟩,⟨(R u71 Z2012 71),(R Z6874 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z327 71),(R Z5045 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5604 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2241,(R Z7789 u52 52),Z2241,Z2241⟩,Z3707⟩,⟨⟨Z489,(R (R Z5222 u32 32) u96 96),Z489,Z489⟩,⟨Z1360,(R (R Z5699 u100 100) u120 120),Z1360,Z1360⟩,Z2556,Z3881⟩,⟨⟨Z657,Z5365,Z657,Z657⟩,⟨(R u98 Z1744 98),(R Z5829 u120 120),(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u127 Z2865 127),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4953 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5515 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2048,(R Z7078 u44 44),Z2048,Z2048⟩,Z3385⟩,⟨⟨(R u71 Z361 71),Z5106,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2342 u110 110) u125 125),Z3759⟩,⟨⟨Z543,(R Z5254 u100 100),Z543,Z543⟩,⟨(R u28 Z1404 28),(R Z5725 u112 112),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2646,Z4196⟩,⟨⟨Z705,(R Z5395 u124 124),Z705,Z705⟩,⟨Z1805,(R Z6015 u44 44),Z1805,Z1805⟩,(R u57 Z2943 57),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4983 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z5549 u124 124),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u121 Z2125 121),(R Z7328 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3472⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1235,Z1235⟩,Z2402,Z3803⟩,⟨⟨Z581,Z5299,Z581,Z581⟩,⟨(R (R Z1495 u94 94) u125 125),Z5756,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2719,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z758,Z5423,Z758,Z758⟩,⟨Z1893,(R Z6435 u44 44),Z1893,Z1893⟩,Z3018,(R (R Z4800 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4856 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z859 u82 82),Z5456,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u98 Z1957 98),Z6749,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u62 Z3192 62)⟩,⟨⟨Z295,(R Z5019 u124 124),Z295,Z295⟩,⟨Z1079,(R (R (R (R Z5591 u32 32) u96 96) u100 100) u112 112),Z1079,Z1079⟩,⟨Z2222,(R (R Z7557 u44 44) u82 82),Z2222,Z2222⟩,Z3620⟩,⟨⟨Z477,Z5198,Z477,Z477⟩,⟨Z1305,(R Z5676 u100 100),Z1305,Z1305⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨Z635,(R (R Z5346 u32 32) u96 96),Z635,Z635⟩,⟨(R Z1600 u96 96),(R (R Z5800 u112 112) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u62 Z2789 62),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4913,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z947,(R Z5488 u112 112),Z947,Z947⟩,⟨(R u71 Z2019 71),(R Z6928 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3321⟩,⟨⟨(R u71 Z331 71),(R (R Z5060 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5609 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7828 u44 44) u52 52),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3713⟩,⟨⟨Z493,(R (R (R Z5235 u32 32) u96 96) u100 100),Z493,Z493⟩,⟨Z1387,(R (R (R Z5705 u100 100) u120 120) u124 124),Z1387,Z1387⟩,(R Z2582 u52 52),(R (R Z3998 u32 32) u96 96)⟩,⟨⟨Z666,(R Z5371 u124 124),Z666,Z666⟩,⟨(R u98 Z1757 98),(R (R Z5840 u112 112) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R Z2874 u120 120),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z981 28),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7163 u44 44),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3425⟩,⟨⟨(R u71 Z366 71),(R Z5112 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5627 u32 32) u96 96),Z1182,Z1182⟩,(R Z2347 u125 125),Z3763⟩,⟨⟨(R u28 Z549 28),Z5259,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1414 28),(R Z5730 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2656,Z4256⟩,⟨⟨(R u7 Z716 7),(R (R Z5401 u112 112) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u100 100),(R Z6087 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2948 57),(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4987 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5559 u112 112),Z1051,Z1051⟩,⟨Z2136,(R Z7379 u44 44),Z2136,Z2136⟩,Z3500⟩,⟨⟨(R u65 Z430 65),Z5149,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2408,Z3823⟩,⟨⟨Z590,(R Z5307 u120 120),Z590,Z590⟩,⟨(R u62 Z1507 62),Z5764,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2757,(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z773,(R Z5429 u124 124),Z773,Z773⟩,⟨Z1903,(R Z6517 u44 44),Z1903,Z1903⟩,(R u57 Z3032 57),(R (R (R Z4826 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4866 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,Z5460,Z879,Z879⟩,⟨(R u7 Z1990 7),(R Z6789 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u71 Z318 71),Z5032,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R (R (R (R Z5595 u32 32) u96 96) u100 100) u120 120),Z1088,Z1088⟩,⟨Z2230,(R (R Z7564 u52 52) u82 82),Z2230,Z2230⟩,Z3654⟩,⟨⟨Z481,(R (R Z5209 u32 32) u96 96),Z481,Z481⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5682 u100 100),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R u121 Z2538 121),Z3868⟩,⟨⟨Z647,(R (R (R Z5350 u32 32) u96 96) u124 124),Z647,Z647⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5809 u124 124),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2826,(R (R (R Z4458 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4927,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z5501 u124 124),Z958,Z958⟩,⟨Z2024,(R Z7005 u44 44),Z2024,Z2024⟩,Z3351⟩,⟨⟨(R u7 Z335 7),(R (R Z5075 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R (R Z5613 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2306,(R Z7846 u52 52),Z2306,Z2306⟩,Z3733⟩,⟨⟨Z523,(R (R Z5239 u32 32) u96 96),Z523,Z523⟩,⟨(R Z1391 u92 92),Z5713,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2613,Z4064⟩,⟨⟨Z680,(R Z5379 u120 120),Z680,Z680⟩,⟨(R (R u98 Z1761 98) u100 100),(R (R Z5848 u112 112) u124 124),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,(R (R Z2903 u52 52) u64 64),(R Z4642 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z4964 u124 124),Z162,Z162⟩,⟨Z1003,Z5534,Z1003,Z1003⟩,⟨(R u57 Z2089 57),(R Z7198 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446⟩,⟨⟨(R u71 Z370 71),(R (R Z5117 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u32 32),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u62 Z2358 62),Z3780⟩,⟨⟨(R u28 Z558 28),(R Z5265 u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1469,(R (R Z5736 u112 112) u124 124),Z1469,Z1469⟩,Z2661,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z5409 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z6279 u44 44),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,(R u121 Z2961 121),(R (R Z4755 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5000 u100 100) u124 124),Z247,Z247⟩,⟨Z1058,(R (R Z5570 u112 112) u124 124),Z1058,Z1058⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z7393 u44 44) u52 52),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,Z3545⟩,⟨⟨Z452,(R Z5165 u112 112),Z452,Z452⟩,⟨(R u121 Z1274 121),(R Z5654 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2440,Z3829⟩,⟨⟨(R Z596 u92 92),(R Z5315 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1519 62),(R Z5770 u112 112),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2766 u118 118) u125 125),(R Z4416 u124 124)⟩,⟨⟨Z795,(R (R Z5434 u32 32) u96 96),Z795,Z795⟩,⟨Z1914,(R Z6647 u52 52),Z1914,Z1914⟩,(R u127 (R u121 Z3056 121) 127),(R (R Z4830 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4887 u112 112) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z886,Z5468,Z886,Z886⟩,⟨(R u7 Z1996 7),(R Z6816 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u71 Z322 71),(R Z5037 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1102,(R (R Z5600 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2237,(R Z7614 u44 44),Z2237,Z2237⟩,Z3672⟩,⟨⟨Z485,(R Z5215 u112 112),Z485,Z485⟩,⟨(R u28 Z1346 28),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨Z652,(R Z5358 u100 100),Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z5818 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2832,(R (R (R Z4463 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4947,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,(R (R Z5511 u32 32) u96 96),Z967,Z967⟩,⟨Z2041,(R Z7029 u52 52),Z2041,Z2041⟩,Z3375⟩,⟨⟨(R u7 Z339 7),Z5097,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2320,Z3739⟩,⟨⟨Z535,(R (R Z5243 u32 32) u96 96),Z535,Z535⟩,⟨(R u28 Z1397 28),Z5719,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R Z2635 u52 52),(R (R Z4137 u32 32) u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5388 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1773,(R Z5858 u124 124),Z1773,Z1773⟩,(R u57 Z2939 57),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z4979 u32 32) u96 96) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1018 u82 82) u92 92),Z5543,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u121 Z2117 121),(R Z7285 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3456⟩,⟨⟨(R u1 Z398 1),(R (R Z5121 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1231 u120 120),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u62 Z2365 62),Z3786⟩,⟨⟨Z574,(R Z5283 u124 124),Z574,Z574⟩,⟨Z1484,(R Z5745 u124 124),Z1484,Z1484⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4288 u112 112)⟩,⟨⟨(R u71 Z745 71),(R (R Z5415 u120 120) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1874,(R (R Z6387 u44 44) u82 82),Z1874,Z1874⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,Z5008,Z287,Z287⟩,⟨Z1070,(R Z5579 u124 124),Z1070,Z1070⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7481 u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3570⟩,⟨⟨Z460,(R Z5180 u120 120),Z460,Z460⟩,⟨(R u121 Z1280 121),(R (R Z5661 u100 100) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u127 Z2446 127),Z3835⟩,⟨⟨Z609,Z5332,Z609,Z609⟩,⟨Z1565,Z5779,Z1565,Z1565⟩,(R Z2771 u125 125),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5438 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1923,(R Z6691 u44 44),Z1923,Z1923⟩,(R u121 Z3060 121),(R (R Z4834 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4846 u100 100) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R Z5452 u100 100) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1949 u34 34),Z6731,(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u62 Z3181 62)⟩,⟨⟨Z292,Z5016,Z292,Z292⟩,⟨Z1076,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1076,Z1076⟩,⟨Z2216,(R (R Z7510 u52 52) u82 82),Z2216,Z2216⟩,Z3595⟩,⟨⟨Z472,(R (R Z5190 u120 120) u124 124),Z472,Z472⟩,⟨(R u28 Z1299 28),(R (R Z5670 u100 100) u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2478 u64 64),Z3858⟩,⟨⟨Z629,(R (R Z5343 u32 32) u96 96),Z629,Z629⟩,⟨(R u127 Z1595 127),(R Z5794 u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u62 Z2783 62),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4907,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R Z5481 u112 112),Z940,Z940⟩,⟨(R u71 Z2013 71),(R (R Z6879 u44 44) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z328 71),(R Z5049 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z5605 u32 32) u96 96) u120 120),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2272,(R Z7823 u44 44),Z2272,Z2272⟩,Z3708⟩,⟨⟨Z490,Z5224,Z490,Z490⟩,⟨Z1378,(R (R Z5700 u100 100) u124 124),Z1378,Z1378⟩,Z2560,(R (R Z3922 u32 32) u96 96)⟩,⟨⟨Z658,(R Z5366 u112 112),Z658,Z658⟩,⟨(R u98 Z1746 98),(R Z5830 u124 124),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u127 Z2866 127),Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z5516 u32 32) u96 96),Z973,Z973⟩,⟨Z2050,Z7106,Z2050,Z2050⟩,Z3386⟩,⟨⟨(R u71 Z362 71),Z5107,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2344 u110 110) u125 125),Z3760⟩,⟨⟨Z544,(R (R Z5255 u100 100) u120 120),Z544,Z544⟩,⟨(R u28 Z1408 28),Z5726,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2649,Z4200⟩,⟨⟨(R u7 Z710 7),(R Z5398 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1808,(R Z6047 u82 82),Z1808,Z1808⟩,(R u57 Z2945 57),(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5552 u112 112),Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R Z7339 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489⟩,⟨⟨(R u65 Z424 65),Z5140,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5643 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2403,Z3805⟩,⟨⟨Z583,(R Z5300 u120 120),Z583,Z583⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5759 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2740,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z762,(R Z5424 u112 112),Z762,Z762⟩,⟨Z1899,(R Z6443 u52 52),Z1899,Z1899⟩,(R u57 Z3020 57),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4857 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,(R Z5457 u112 112),Z871,Z871⟩,⟨(R u98 Z1963 98),(R Z6760 u44 44),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u62 Z3193 62)⟩,⟨⟨Z296,Z5023,Z296,Z296⟩,⟨Z1081,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1081,Z1081⟩,⟨Z2224,(R (R Z7559 u52 52) u82 82),Z2224,Z2224⟩,Z3645⟩,⟨⟨Z478,Z5204,Z478,Z478⟩,⟨Z1313,(R (R Z5677 u100 100) u120 120),Z1313,Z1313⟩,(R u57 Z2512 57),Z3862⟩,⟨⟨Z641,(R (R Z5347 u32 32) u96 96),Z641,Z641⟩,⟨Z1659,Z5803,Z1659,Z1659⟩,(R u62 Z2790 62),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4914 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,(R (R Z5492 u112 112) u124 124),Z948,Z948⟩,⟨(R u71 Z2021 71),(R (R Z6957 u52 52) u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3324⟩,⟨⟨(R u71 Z332 71),Z5062,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7833 u44 44),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3716⟩,⟨⟨Z503,(R (R Z5236 u32 32) u96 96),Z503,Z503⟩,⟨(R Z1388 u92 92),Z5709,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2586 u34 34) u52 52),(R (R Z3999 u32 32) u96 96)⟩,⟨⟨Z675,(R Z5375 u112 112),Z675,Z675⟩,⟨(R u98 Z1758 98),(R (R Z5841 u112 112) u124 124),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R (R Z2899 u52 52) u64 64),(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4959 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z5529 u100 100) u120 120),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7165 u52 52),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3428⟩,⟨⟨(R u71 Z367 71),(R Z5113 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1186,(R (R Z5628 u32 32) u96 96),Z1186,Z1186⟩,(R u62 Z2351 62),Z3775⟩,⟨⟨(R u28 Z552 28),(R Z5261 u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5732 u112 112),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2658,Z4260⟩,⟨⟨(R u7 Z719 7),Z5404,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u100 100),Z6151,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2955 121),Z4746⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,Z5560,Z1053,Z1053⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z7384 u44 44),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R Z5150 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2427 u63 63),Z3826⟩,⟨⟨(R Z593 u92 92),(R Z5308 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1509 62),(R Z5766 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2758,(R (R Z4372 u32 32) u96 96)⟩,⟨⟨Z776,(R (R (R Z5431 u32 32) u96 96) u100 100),Z776,Z776⟩,⟨Z1905,(R Z6519 u44 44),Z1905,Z1905⟩,(R u57 Z3033 57),(R (R Z4827 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4874 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z5465,Z882,Z882⟩,⟨(R u7 Z1992 7),(R (R Z6802 u44 44) u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u71 Z319 71),(R Z5033 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1090,(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),Z1090,Z1090⟩,⟨Z2233,(R Z7584 u44 44),Z2233,Z2233⟩,Z3656⟩,⟨⟨Z482,(R Z5210 u100 100),Z482,Z482⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5684 u100 100) u120 120),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,(R u121 Z2541 121),Z3873⟩,⟨⟨Z649,(R Z5352 u100 100),Z649,Z649⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5811 u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2828,(R (R (R Z4460 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4939 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R (R Z5506 u120 120) u124 124),Z961,Z961⟩,⟨Z2030,(R Z7018 u44 44),Z2030,Z2030⟩,Z3353⟩,⟨⟨(R u7 Z336 7),(R Z5086 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2310,Z3735⟩,⟨⟨Z525,(R (R (R Z5240 u32 32) u96 96) u112 112),Z525,Z525⟩,⟨(R Z1392 u92 92),(R Z5714 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2629,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨Z683,(R Z5380 u124 124),Z683,Z683⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R (R Z5850 u112 112) u120 120) u124 124),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,(R (R Z2904 u52 52) u64 64),(R Z4644 u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z4966 u32 32) u96 96),Z164,Z164⟩,⟨Z1006,(R Z5535 u112 112),Z1006,Z1006⟩,⟨(R u57 Z2095 57),(R (R Z7211 u44 44) u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3452⟩,⟨⟨Z386,(R (R Z5118 u32 32) u96 96),Z386,Z386⟩,⟨Z1209,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1209,Z1209⟩,(R u62 Z2360 62),Z3782⟩,⟨⟨(R u28 Z560 28),(R Z5266 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1470,Z5739,Z1470,Z1470⟩,Z2663,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5410 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R Z6333 u44 44),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,(R u121 Z2962 121),Z4768⟩⟩,⟨⟨⟨Z267,Z5002,Z267,Z267⟩,⟨Z1060,Z5573,Z1060,Z1060⟩,⟨(R u98 Z2164 98),(R Z7394 u44 44),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3546⟩,⟨⟨Z453,(R Z5170 u124 124),Z453,Z453⟩,⟨(R u121 Z1276 121),(R Z5655 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u127 Z2441 127),Z3830⟩,⟨⟨(R Z597 u92 92),Z5318,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1520 62),(R (R Z5771 u112 112) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4422 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z805 u96 96),(R (R Z5435 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1919,(R Z6673 u44 44),Z1919,Z1919⟩,(R u127 (R u121 Z3057 121) 127),(R (R (R Z4831 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4896 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z890,(R Z5471 u124 124),Z890,Z890⟩,⟨(R u7 Z1997 7),(R Z6835 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z324 71),(R Z5038 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1105,Z1105⟩,⟨Z2238,(R Z7623 u44 44),Z2238,Z2238⟩,Z3674⟩,⟨⟨Z486,Z5218,Z486,Z486⟩,⟨(R u28 Z1347 28),(R (R Z5695 u100 100) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 Z2548 121),Z3877⟩,⟨⟨Z653,(R (R Z5360 u100 100) u120 120),Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5819 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 Z2862 127),(R (R (R Z4464 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4948,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z968,(R (R Z5512 u32 32) u96 96),Z968,Z968⟩,⟨Z2042,(R (R Z7032 u44 44) u52 52),Z2042,Z2042⟩,Z3376⟩,⟨⟨(R u7 Z340 7),(R Z5100 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z5619 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2332,Z3752⟩,⟨⟨Z538,(R (R (R Z5244 u32 32) u96 96) u120 120),Z538,Z538⟩,⟨(R u28 Z1398 28),Z5721,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2636 u52 52),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5390 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1788,(R (R Z5860 u120 120) u124 124),Z1788,Z1788⟩,(R u57 Z2940 57),(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4980 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1019 u82 82),(R Z5544 u112 112),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u121 Z2119 121),(R (R Z7288 u44 44) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3458⟩,⟨⟨(R u65 Z415 65),(R (R Z5122 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5638 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u62 Z2367 62),Z3787⟩,⟨⟨Z576,(R Z5290 u124 124),Z576,Z576⟩,⟨Z1485,(R Z5747 u120 120),Z1485,Z1485⟩,(R (R Z2714 u120 120) u124 124),(R Z4306 u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5418 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R (R Z6395 u52 52) u82 82),Z1879,Z1879⟩,(R u62 (R u57 Z2970 57) 62),Z4794⟩⟩,⟨⟨⟨Z288,(R Z5010 u124 124),Z288,Z288⟩,⟨Z1072,(R Z5581 u120 120),Z1072,Z1072⟩,⟨Z2207,(R (R Z7484 u44 44) u52 52),Z2207,Z2207⟩,Z3581⟩,⟨⟨Z462,(R Z5181 u124 124),Z462,Z462⟩,⟨Z1282,(R (R Z5665 u100 100) u112 112),Z1282,Z1282⟩,(R Z2449 u112 112),Z3837⟩,⟨⟨Z615,(R Z5338 u124 124),Z615,Z615⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5780 u120 120),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R u62 Z2774 62),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R (R Z5439 u32 32) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1924,(R (R Z6695 u44 44) u52 52),Z1924,Z1924⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z4835 u32 32) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28191 ok28191)
