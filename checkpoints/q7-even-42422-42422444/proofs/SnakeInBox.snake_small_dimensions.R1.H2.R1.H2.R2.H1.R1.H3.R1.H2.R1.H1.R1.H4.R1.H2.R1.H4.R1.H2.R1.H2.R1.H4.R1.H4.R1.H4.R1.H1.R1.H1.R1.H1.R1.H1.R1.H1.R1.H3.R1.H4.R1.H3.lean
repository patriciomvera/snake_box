import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s23673 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1035922479140667420) (lf 548869) (lf 548869)) (node (lf 96768634470564) (lf 737366) (lf 96768634470564) (lf 96768634470564)) (node (lf 66526426882121) (lf 7969885242734605287460) (lf 66526426882121) (lf 66526426882121)) (lf 3490077)) (node (node (lf 81605370723245044590002182) (lf 109956800512040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32439015923739) (lf 7453151215494289850380) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474179749) (lf 972891881070067792) (lf 128108474179749) (lf 128108474179749)) (lf 3195211)) (node (node (lf 1777825) (lf 1035933474257109046) (lf 1777825) (lf 1777825)) (node (lf 8338874188302428700867) (lf 7969732111551181389844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1071985919098699946) (lf 3391869)) (node (node (lf 15235113123) (lf 9371981919621785370682) (lf 15235113123) (lf 15235113123)) (node (lf 14027415693) (lf 7674737329858134196246) (lf 14027415693) (lf 14027415693)) (lf 136905708339384) (lf 1026922976333217803))) (node (node (node (lf 1335443) (lf 1035933474257109020) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 16643981398) (lf 11879702699) (lf 11879702699)) (node (lf 53332690034775) (lf 7305766428382346068006) (lf 53332690034775) (lf 53332690034775)) (lf 3457321)) (node (node (lf 3288604689) (lf 125351037239336) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956063) (lf 7674539165976971395084) (lf 69823350956063) (lf 69823350956063)) (node (lf 108203214782563847118569510) (lf 8560181067388035842110) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408215)) (node (node (lf 18143888187405) (lf 6443155510) (lf 18143888187405) (lf 18143888187405)) (node (lf 47833655337027) (lf 1071957876316946452) (lf 47833655337027) (lf 47833655337027)) (lf 140203773485231) (lf 9328574492)) (node (node (lf 125355399856260) (lf 126456722931776) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 828755800259641370) (lf 7449862223) (lf 7449862223)) (lf 140204310388927) (lf 128652189450324))) (node (node (node (lf 13221666949) (lf 15435874332) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 15435874400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1585320401457315920) (lf 7969930282029413957674) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031)) (node (node (lf 5570224147) (lf 1116987273641377836) (lf 5570224147) (lf 5570224147)) (node (lf 1144019871287689390) (lf 7674638245168773726220) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1908841) (lf 8560226107782356140102) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 10805829783) (lf 1035953265466703926) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 5903651740395191353366) (lf 1646665) (lf 1646665)) (lf 679987) (lf 229387)) (node (node (lf 57727112241189) (lf 125357748158536) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513262256791027728) (lf 7674638256163890004000) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3514795) (lf 139647305891930))) (node (node (node (lf 1400971) (lf 6442893352) (lf 1400971) (lf 1400971)) (node (lf 12550824083) (lf 136355146301546) (lf 12550824083) (lf 12550824083)) (node (lf 15772442819) (lf 972881985465417790) (lf 15772442819) (lf 15772442819)) (lf 3440961)) (node (node (lf 10256777031044682629126) (lf 126455380754476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115221553312) (lf 6051207677487115059220) (lf 106115221553312) (lf 106115221553312)) (lf 136355080093924) (lf 3482023)) (node (node (lf 12953329809) (lf 9371846811632964010042) (lf 12953329809) (lf 12953329809)) (node (lf 14564270279) (lf 7969786155846221561878) (lf 14564270279) (lf 14564270279)) (lf 8523800631) (lf 1116987274916986924)) (node (node (lf 6862972516324592599178) (lf 126450683084884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106587207) (lf 8560262115688654241824) (lf 48934106587207) (lf 48934106587207)) (lf 3227925) (lf 16644137080)))) (node (node (node (node (lf 548875) (lf 105557411676188) (lf 548875) (lf 548875)) (node (lf 96768634421388) (lf 786518) (lf 96768634421388) (lf 96768634421388)) (node (lf 66526963769417) (lf 7969759143044550311974) (lf 66526963769417) (lf 66526963769417)) (lf 3244321)) (node (node (lf 1695889) (lf 6443139112) (lf 1695889) (lf 1695889)) (node (lf 105015911276715) (lf 8559955859918876213260) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909249589412) (lf 999917876880851032) (lf 125909249589412) (lf 125909249589412)) (lf 3178833)) (node (node (lf 50031738724379) (lf 1035937872303685686) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868501719538221060) (lf 7969741118750436147220) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1639370194860933164) (lf 3506557)) (node (node (lf 6778298403) (lf 9371846814931498893376) (lf 6778298403) (lf 6778298403)) (node (lf 1712269) (lf 7969930271034297679894) (lf 1712269) (lf 1712269)) (lf 1040507) (lf 105558753935371))) (node (node (node (lf 1089541) (lf 13422362652) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 15301640282) (lf 11745452199) (lf 11745452199)) (node (lf 69825364418591) (lf 7969885243834116915238) (lf 69825364418591) (lf 69825364418591)) (lf 3309867)) (node (node (lf 11879456909) (lf 1035953265466703912) (lf 11879456909) (lf 11879456909)) (node (lf 69823216672815) (lf 7305631306099873546252) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 8191327250706466537534) (lf 131407277777095) (lf 131407277777095)) (lf 3277145)) (node (node (lf 1302559) (lf 704566) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 7305793440084505690132) (lf 56630687948871) (lf 56630687948871)) (lf 1076488969238724782) (lf 9328820252)) (node (node (lf 56628540153895) (lf 139650862661696) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040730831) (lf 999900282681540634) (lf 16040730831) (lf 16040730831)) (lf 140204243271870) (lf 6040502283))) (node (node (node (lf 581639) (lf 16643981340) (lf 581639) (lf 581639)) (node (lf 864788446912544912) (lf 1117021358502264928) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1859683) (lf 972878686393663536) (lf 1859683) (lf 1859683)) (lf 3522871)) (node (node (lf 12013723795) (lf 94563772039212) (lf 12013723795) (lf 12013723795)) (node (lf 1144019321196232862) (lf 1044936278015803404) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500755017) (lf 8560289158177139441734) (lf 66527500755017) (lf 66527500755017)) (lf 3457381)) (node (node (lf 12819095707) (lf 1144040757645852726) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 7969714098252183502870) (lf 48933703852103) (lf 48933703852103)) (lf 2023603) (lf 5771689991)) (node (node (lf 1333122667058085924) (lf 9150639012831959007304) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6107603027) (lf 999900283084193824) (lf 6107603027) (lf 6107603027)) (lf 3195149) (lf 139647305891936))) (node (node (node (lf 80999653353768227677749252) (lf 442408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 169328146415636) (lf 101166210834470) (lf 169328146415636) (lf 169328146415636)) (node (lf 59930162520101) (lf 909834889216999492) (lf 59930162520101) (lf 59930162520101)) (lf 3178821)) (node (node (lf 1237141) (lf 900822184887795766) (lf 1237141) (lf 1237141)) (node (lf 5570601027) (lf 6125012668180596998164) (lf 5570601027) (lf 5570601027)) (lf 1925227) (lf 3506547)) (node (node (lf 2885984291) (lf 1144016568389894202) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 909828289865531414) (lf 15638012101) (lf 15638012101)) (lf 17114800375) (lf 9328869430)) (node (node (lf 1417261) (lf 1035953265466703956) (lf 1417261) (lf 1417261)) (node (lf 52232641470487) (lf 7969741127546529169444) (lf 52232641470487) (lf 52232641470487)) (lf 3227927) (lf 6442778652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 442396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 15301640278) (lf 4228259887) (lf 4228259887)) (node (lf 16711885001) (lf 882806693175001126) (lf 16711885001) (lf 16711885001)) (lf 3227941)) (node (node (lf 1433759) (lf 136347495596072) (lf 1433759) (lf 1433759)) (node (lf 104466155454618) (lf 7674521151578461880332) (lf 104466155454618) (lf 104466155454618)) (node (lf 61029942616103) (lf 1071978769453793374) (lf 61029942616103) (lf 61029942616103)) (lf 3293521)) (node (node (lf 102815008776339) (lf 5772050486) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907571876035) (lf 7305703368091958116372) (lf 125907571876035) (lf 125907571876035)) (lf 69826438291535) (lf 3408255)) (node (node (lf 6778363941) (lf 12885639232) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 6125039693076896153626) (lf 5436465223) (lf 5436465223)) (lf 1007725) (lf 13422362631))) (node (node (node (lf 2483200005) (lf 139646433132572) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 15704342618) (lf 16040452263) (lf 16040452263)) (node (lf 14966964382) (lf 8560289140584953397286) (lf 14966964382) (lf 14966964382)) (lf 3309873)) (node (node (lf 11879587985) (lf 15704342568) (lf 11879587985) (lf 11879587985)) (node (lf 106115691405487) (lf 7305649320498383061004) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805726941351) (lf 7969885260326791331908) (lf 135805726941351) (lf 135805726941351)) (lf 3440987)) (node (node (lf 6375612447) (lf 126450683035702) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 7969885233938512265236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1007735) (lf 9328869404)) (node (node (lf 88859811120685952419553286) (lf 13422461000) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972615) (lf 7305649331493499338784) (lf 14966972615) (lf 14966972615)) (lf 3187075) (lf 128652189450326))) (node (node (node (lf 13422952580) (lf 94564442800168) (lf 13422952580) (lf 13422952580)) (node (lf 105564995944592) (lf 9371981942711529554020) (lf 105564995944592) (lf 105564995944592)) (node (lf 7181492323) (lf 7969849220534656024624) (lf 7181492323) (lf 7181492323)) (lf 3506491)) (node (node (lf 7748434236364146507923) (lf 1035922479141011500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028256) (lf 7674728317161321299980) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500738601) (lf 8781695136252470034526) (lf 66527500738601) (lf 66527500738601)) (lf 3228009)) (node (node (lf 14966841503) (lf 7379562422871689527354) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 7674584207470803320854) (lf 57729796874309) (lf 57729796874309)) (lf 135255098540210) (lf 1138728)) (node (node (lf 90067113590792198824411146) (lf 125351037157460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14161559698) (lf 7969849211738563002400) (lf 14161559698) (lf 14161559698)) (lf 3326221) (lf 15436177510))) (node (node (node (lf 11610988677) (lf 102260353220648) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578662) (lf 6051198665889813790732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 57731139018789) (lf 1044942878038360132) (lf 57731139018789) (lf 57731139018789)) (lf 3342661)) (node (node (lf 1777815) (lf 1026922976333217846) (lf 1777815) (lf 1777815)) (node (lf 13624713411) (lf 7305604288900155785236) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 3424633)) (node (node (lf 11208532131) (lf 12482986042) (lf 11208532131) (lf 11208532131)) (node (lf 8560262142083443769540) (lf 1044936278686892054) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2039929) (lf 442379)) (node (node (lf 59926403964965) (lf 1053968763756265556) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215151174) (lf 7969786163542802956324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162395) (lf 327708)))) (node (node (node (node (lf 1597573) (lf 102260621656092) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 15435874390) (lf 7449468971) (lf 7449468971)) (node (lf 12765696389844703002698) (lf 972878685722574886) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260711)) (node (node (lf 1187857) (lf 6443188264) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 6272586616372495335436) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7969876249829001691198) (lf 61029808136231) (lf 61029808136231)) (lf 3424597)) (node (node (lf 837756402512576650) (lf 128649974677558) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369543813) (lf 936849887495585812) (lf 15369543813) (lf 15369543813)) (lf 110621361574202983892762670) (lf 9328361479)) (node (node (lf 125905692565637) (lf 1144019866924875840) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 6272631660065350516762) (lf 6375989323) (lf 6375989323)) (lf 14093884496544902529118) (lf 9328836692))) (node (node (node (lf 1220741) (lf 786460) (lf 1220741) (lf 1220741)) (node (lf 35737416622125) (lf 15301640288) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332690018385) (lf 909828291207708714) (lf 53332690018385) (lf 53332690018385)) (lf 3424565)) (node (node (lf 1543675923) (lf 94563637575724) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117023) (lf 7969741114352389636108) (lf 140200686117023) (lf 140200686117023)) (node (lf 8781695141208057757862) (lf 8191327254005001420868) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 4228112407) (lf 126450683084854) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278210) (lf 8560226080294565445652) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1007699) (lf 125353654517788)) (node (node (lf 15436406946) (lf 1117002666804428872) (lf 15436406946) (lf 15436406946)) (node (lf 12396644407632502259728) (lf 7305658338692754096160) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3285391) (lf 9328918618))) (node (node (node (lf 352267) (lf 1144008871808172072) (lf 352267) (lf 352267)) (node (lf 417827) (lf 139653278580836) (lf 417827) (lf 417827)) (node (lf 15369789635) (lf 882809992917844030) (lf 15369789635) (lf 15369789635)) (lf 3309887)) (node (node (lf 10182981046450943836164) (lf 1035922479141093420) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115624272048) (lf 7969930265536739541004) (lf 106115624272048) (lf 106115624272048)) (lf 136904835916005) (lf 3244399)) (node (node (lf 10625612834976808796176) (lf 8486367067296275890234) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128106595147973) (lf 828755799991205910) (lf 128106595147973) (lf 128106595147973)) (lf 8121147479) (lf 94567328825388)) (node (node (lf 102815948431523) (lf 139646433149012) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522516036) (lf 7969876233336327274528) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260687) (lf 15704612970))) (node (node (node (lf 647179) (lf 1026926274868150312) (lf 647179) (lf 647179)) (node (lf 16711688377) (lf 828743704692031500) (lf 16711688377) (lf 16711688377)) (node (lf 13134550210374361710628) (lf 999907981276201030) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3260743)) (node (node (lf 1515669) (lf 900825483422728246) (lf 1515669) (lf 1515669)) (node (lf 14161600707) (lf 7674566191972782178324) (lf 14161600707) (lf 14161600707)) (lf 130857656139978) (lf 3539321)) (node (node (lf 11476983971) (lf 1144016568389992506) (lf 11476983971) (lf 11476983971)) (node (lf 15772278987) (lf 8191210135125922136086) (lf 15772278987) (lf 15772278987)) (lf 206716307046488) (lf 900822184887795723)) (node (node (lf 59926403915789) (lf 1117021358502264916) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106603593) (lf 972878685588357156) (lf 48934106603593) (lf 48934106603593)) (lf 3326235) (lf 837764092583575580))))) (node (node (node (node (node (lf 155655) (lf 1053936877918584860) (lf 155655) (lf 155655)) (node (lf 792728653582860428) (lf 136347495645270) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332425) (lf 7969930278730879074340) (lf 53332287332425) (lf 53332287332425)) (lf 3522845)) (node (node (lf 1187979) (lf 109956934729768) (lf 1187979) (lf 1187979)) (node (lf 11585104751532957909034) (lf 7674512144379207122956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 127558718603460) (lf 999913478834339920) (lf 127558718603460) (lf 127558718603460)) (lf 3244363)) (node (node (lf 1777849) (lf 12885426230) (lf 1777849) (lf 1777849)) (node (lf 1613893) (lf 828753600833699860) (lf 1613893) (lf 1613893)) (lf 7315742821) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 128655343566906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713357) (lf 7969885235038023893014) (lf 13624713357) (lf 13624713357)) (lf 136905708208312) (lf 1035930178205564986))) (node (node (node (lf 1597587) (lf 12885426204) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 17046683734) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701915) (lf 8191210143922015158310) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 5436088337) (lf 126450683084840) (lf 5436088337) (lf 5436088337)) (node (lf 34638576148527) (lf 6272613637970259607564) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777123) (lf 8781541996272953114686) (lf 131407277777123) (lf 131407277777123)) (lf 3424599)) (node (node (lf 1279039888305635340) (lf 125351037157430) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 47834058006599) (lf 7305766418486741418004) (lf 47834058006599) (lf 47834058006599)) (lf 140203773452463) (lf 109955994845195)) (node (node (lf 125355869642884) (lf 9371981922920320254016) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448523) (lf 7969786158045244817434) (lf 14027448523) (lf 14027448523)) (lf 140204310257855) (lf 688139))) (node (node (node (lf 13221798021) (lf 1144040757645852700) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681310224) (lf 1117019159478976608) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1585320401457315872) (lf 855785096081817648) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408183)) (node (node (lf 10134659219) (lf 8412580083304722071596) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287689374) (lf 7969786150348663422988) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 66527500755045) (lf 8191327255104513048646) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 12819112095) (lf 15301640246) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 8191048005539336503318) (lf 44535120453701) (lf 44535120453701)) (lf 13651140118577370775602) (lf 1138716)) (node (node (lf 57727649128487) (lf 126457259802696) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912791167120) (lf 7969786161343779700768) (lf 114912791167120) (lf 114912791167120)) (lf 3547567) (lf 125353654517856))) (node (node (node (lf 1663115) (lf 125351036895272) (lf 1663115) (lf 1663115)) (node (lf 102266595197074) (lf 139653681234026) (lf 102266595197074) (lf 102266595197074)) (node (lf 15772442787) (lf 999903583229689918) (lf 15772442787) (lf 15772442787)) (lf 3506497)) (node (node (lf 10256777044239291965446) (lf 128654404042796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1597507) (lf 7305586274501646270484) (lf 1597507) (lf 1597507)) (lf 128108541542600) (lf 3359091)) (node (node (lf 105563922088080) (lf 102260621869114) (lf 105563922088080) (lf 105563922088080)) (node (lf 15638012103) (lf 8191147084731138834454) (lf 15638012103) (lf 15638012103)) (lf 7986798679) (lf 1144008872681259052)) (node (node (lf 8633859947400709554314) (lf 786516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232775721031) (lf 8781623044573571514400) (lf 52232775721031) (lf 52232775721031)) (lf 3277077) (lf 17046790270)))) (node (node (node (node (lf 286739) (lf 5637586972) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 136347495694422) (lf 1433647) (lf 1433647)) (node (lf 12691792317210438565960) (lf 828759099599880230) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277089)) (node (node (lf 1302667) (lf 126450682986536) (lf 1302667) (lf 1302667)) (node (lf 105015911211163) (lf 8781316788803793485836) (lf 105015911211163) (lf 105015911211163)) (node (lf 127558718357668) (lf 1044953873154637912) (lf 127558718357668) (lf 127558718357668)) (lf 3211601)) (node (node (lf 85231410240267290920763402) (lf 13422362678) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940559313576148996) (lf 8781397857995132813332) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 3539325)) (node (node (lf 3020234789) (lf 12885590080) (lf 3020234789) (lf 3020234789)) (node (lf 114362766885004) (lf 8781587010278994346006) (lf 114362766885004) (lf 114362766885004)) (lf 1007723) (lf 12886040640))) (node (node (node (lf 1409392645) (lf 125351037141020) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 15435874394) (lf 12819226795) (lf 12819226795)) (node (lf 105785658228184424664121374) (lf 8191246172719034187814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326251)) (node (node (lf 1319057) (lf 15301640232) (lf 1319057) (lf 1319057)) (node (lf 96111964126363120197550110) (lf 7674566187574735667212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777063) (lf 8781650082664010203198) (lf 131407277777063) (lf 131407277777063)) (lf 3342681)) (node (node (lf 2214846491) (lf 136347495612470) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 7674728321559367811092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1144045712696787118) (lf 5771591691)) (node (node (lf 56628540203047) (lf 109956934828104) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 1044936278955327514) (lf 13893198023) (lf 13893198023)) (lf 140204243140798) (lf 9328869462))) (node (node (node (lf 1187973) (lf 17046683676) (lf 1187973) (lf 1187973)) (node (lf 105564995961004) (lf 16643981408) (lf 105564995961004) (lf 105564995961004)) (node (lf 6913040483) (lf 999900284157935664) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 14161207443) (lf 1035922479140995116) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 7305766414088694906892) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 8781650087062056714310) (lf 66527500754985) (lf 66527500754985)) (lf 3506533)) (node (node (lf 14966579355) (lf 15704342582) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 8560009908611962896406) (lf 57729796874311) (lf 57729796874311)) (lf 1859795) (lf 125353654517800)) (node (node (lf 1333122667527872548) (lf 136352864600136) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 5704933443) (lf 1044936279357980704) (lf 5704933443) (lf 5704933443)) (lf 3244301) (lf 15301640199))) (node (node (node (lf 9887580933094851559428) (lf 136347495350312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 20669825044) (lf 5534689831825006821388) (lf 20669825044) (lf 20669825044)) (node (lf 55531981545509) (lf 936856486981271620) (lf 55531981545509) (lf 55531981545509)) (lf 3195205)) (node (node (lf 1319063) (lf 102260219002934) (lf 1319063) (lf 1319063)) (node (lf 5033746499) (lf 6272586620770541846548) (lf 5033746499) (lf 5033746499)) (lf 61030211084387) (lf 3252619)) (node (node (lf 3422855203) (lf 1035930175722405946) (lf 3422855203) (lf 3422855203)) (node (lf 14564335817) (lf 936849887629803542) (lf 14564335817) (lf 14564335817)) (lf 16712130791) (lf 125353654517814)) (node (node (lf 26941055131685) (lf 15301640276) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 8781397866791225835556) (lf 47834326425623) (lf 47834326425623)) (lf 3277079) (lf 125351036780572)))) (node (node (node (node (lf 1138821) (lf 136347495350300) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 1117018059967332438) (lf 7449485359) (lf 7449485359)) (node (lf 16644776136) (lf 891813892429758502) (lf 16644776136) (lf 16644776136)) (lf 3162407)) (node (node (lf 1695903) (lf 6443155496) (lf 1695903) (lf 1695903)) (node (lf 104466155389082) (lf 7969669056758351577100) (lf 104466155389082) (lf 104466155389082)) (node (lf 57731273252903) (lf 1071984267011932264) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 86871821664394) (lf 6040485942) (lf 86871821664394) (lf 86871821664394)) (node (lf 15369543875) (lf 7674638249566820237332) (lf 15369543875) (lf 15369543875)) (lf 69826438291503) (lf 3441023)) (node (node (lf 6778298373) (lf 1026926274868412480) (lf 6778298373) (lf 6778298373)) (node (lf 6376005711) (lf 6272613645666841002010) (lf 6376005711) (lf 6376005711)) (lf 25502367852) (lf 13422362635))) (node (node (node (lf 4630683653) (lf 704540) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 16643981402) (lf 16040583343) (lf 16040583343)) (node (lf 17047478430) (lf 8781650069469870669862) (lf 17047478430) (lf 17047478430)) (lf 3326257)) (node (node (lf 14027071633) (lf 1117021358502264872) (lf 14027071633) (lf 14027071633)) (node (lf 106115691405471) (lf 7969732107153134878732) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143297191) (lf 8560181070686570725444) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 2080595991) (lf 737334) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 7674755343157132083220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974947) (lf 6442680331)) (node (node (lf 88859811120685952352403462) (lf 1117002666804412488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 7674584212968361459744) (lf 16040714439) (lf 16040714439)) (lf 3195139) (lf 704523))) (node (node (node (lf 1138699) (lf 1026915279751708712) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (node (lf 7181459491) (lf 7969876242132420296752) (lf 7181459491) (lf 7181459491)) (lf 3522875)) (node (node (lf 1220629) (lf 11543429164) (lf 1220629) (lf 1220629)) (node (lf 175926222913568) (lf 7969876222341210996748) (lf 175926222913568) (lf 175926222913568)) (lf 57731139051561) (lf 3391851)) (node (node (lf 8191210140627843104918) (lf 864793388674187322) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333745221) (lf 828753600967917590) (lf 57730333745221) (lf 57730333745221)) (lf 2023543) (lf 136348770959400)) (node (node (lf 90068884478223274941366282) (lf 126450683002964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369429) (lf 8191210140623480274976) (lf 48933972369429) (lf 48933972369429)) (lf 3162383) (lf 1117019160754192486))) (node (node (node (lf 774698310208405636) (lf 12482723880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503578646) (lf 6124985642184786214924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 59930162274341) (lf 1071964475802632260) (lf 59930162274341) (lf 59930162274341)) (lf 3162439)) (node (node (lf 1319061) (lf 1035930175722176566) (lf 1319061) (lf 1319061)) (node (lf 14161584323) (lf 6272613642368306118676) (lf 14161584323) (lf 14161584323)) (lf 109412288176132714901618730) (lf 3449251)) (node (node (lf 11476967587) (lf 1144016568389943354) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1071957876451164182) (lf 1663051) (lf 1663051)) (lf 1693419988264484952) (lf 1138742)) (node (node (lf 26941055082509) (lf 15435874388) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 855785095276511268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163) (lf 136347495235612)))) (node (node (node (node (lf 1204363) (lf 1053944574500093980) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 1144040757645852758) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844703002650) (lf 999900283486847014) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309863)) (node (node (lf 2214731789) (lf 126450683035688) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244535) (lf 6493947545257412608012) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 7674737351848366751806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133)) (node (node (lf 18143888236565) (lf 688182) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026930679425286276) (lf 972878684514615316) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 140203773485287) (lf 9328459804)) (node (node (lf 94569074278532) (lf 8486529200181396406336) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 6493992588950267789338) (lf 7449731147) (lf 7449731147)) (lf 14093884496544902529086) (lf 6040485899))) (node (node (node (lf 1351813) (lf 1035953265466703900) (lf 1351813) (lf 1351813)) (node (lf 35737416605737) (lf 1117018059967332448) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690018337) (lf 936849888971980842) (lf 53332690018337) (lf 53332690018337)) (lf 3473717)) (node (node (lf 1812111379) (lf 94564040228908) (lf 1812111379) (lf 1812111379)) (node (lf 140200551866543) (lf 828755799320117260) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076843046387410583718) (lf 8560262135479863541828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342687)) (node (node (lf 6375596055) (lf 786486) (lf 6375596055) (lf 6375596055)) (node (lf 126457260597442) (lf 8781587009179482718228) (lf 126457260597442) (lf 126457260597442)) (lf 1007667) (lf 126453166161948)) (node (node (lf 15436464295) (lf 13422510152) (lf 15436464295) (lf 15436464295)) (node (lf 1513254010252492816) (lf 7674593220167616217120) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3318163) (lf 128652189450330))) (node (node (node (lf 614411) (lf 102258474139688) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 128658296356966) (lf 3959873587) (lf 3959873587)) (node (lf 15369789603) (lf 891817192172601406) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 10000416900) (lf 11543511084) (lf 10000416900) (lf 10000416900)) (node (lf 106115624272032) (lf 8560262104693537964044) (lf 106115624272032) (lf 106115624272032)) (lf 128108608659657) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 105565599039546) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490512069) (lf 8191120063133374562326) (lf 13490512069) (lf 13490512069)) (lf 8121147447) (lf 94567328858156)) (node (node (lf 129204227498147) (lf 737364) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531272257522515988) (lf 7674737335355692335136) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293455) (lf 1117021359777448042))) (node (node (node (lf 385055) (lf 1035933474257109032) (lf 385055) (lf 385055)) (node (lf 16644571321) (lf 7010429357724455305228) (lf 16644571321) (lf 16644571321)) (node (lf 13134568226422339960868) (lf 1044943977549987910) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3293511)) (node (node (lf 1777813) (lf 105558753935414) (lf 1777813) (lf 1777813)) (node (lf 15235342531) (lf 7969714097152671875092) (lf 15235342531) (lf 15235342531)) (lf 130857656139946) (lf 3187075)) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (node (lf 15772246211) (lf 7305793441184017317910) (lf 15772246211) (lf 15772246211)) (lf 136905775456441) (lf 102260219002891)) (node (node (lf 97318390292645) (lf 16643981396) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882133) (lf 999900283352629284) (lf 66526426882133) (lf 66526426882133)) (lf 3375389) (lf 94563637493788))))) (node (node (node (node (node (lf 155659) (lf 11543085084) (lf 155659) (lf 155659)) (node (lf 96768634470540) (lf 125351037239382) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526963769429) (lf 8781623046772594769956) (lf 66526963769429) (lf 66526963769429)) (lf 3178785)) (node (node (lf 1302673) (lf 13422362664) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957909018) (lf 7969660049559096819724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 127558718603428) (lf 1044949475108126800) (lf 127558718603428) (lf 127558718603428)) (lf 3293515)) (node (node (lf 972878685320429716) (lf 109956800512054) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 46734143692867) (lf 7305658332095684329492) (lf 46734143692867) (lf 46734143692867)) (lf 7315742765) (lf 3441021)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (node (lf 1663117) (lf 8560181045397803286550) (lf 1663117) (lf 1663117)) (lf 1121531562716496056) (lf 12483387450))) (node (node (node (lf 1597603) (lf 1144019866924613660) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 126450683084890) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701911) (lf 8560145025396877279270) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 5436219409) (lf 786472) (lf 5436219409) (lf 5436219409)) (node (lf 34638576148511) (lf 828750301761896460) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608643239) (lf 7969930293024530235454) (lf 128108608643239) (lf 128108608643239)) (lf 3490135)) (node (node (lf 1279038238836817932) (lf 126450683002934) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630151028807) (lf 7674701299961603538964) (lf 56630151028807) (lf 56630151028807)) (lf 1144045712696983758) (lf 5637373959)) (node (node (lf 1368103) (lf 128655746220096) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 882806692369694746) (lf 14027448519) (lf 14027448519)) (lf 140203773386943) (lf 1138772))) (node (node (node (lf 188423) (lf 15704342556) (lf 188423) (lf 188423)) (node (lf 106114751783085) (lf 1144040757645852768) (lf 106114751783085) (lf 106114751783085)) (node (lf 1585320401457250336) (lf 891813893100847152) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424567)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (node (lf 9371810785588751483038) (lf 936849886958714892) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273498697) (lf 8560262136579375169606) (lf 57731273498697) (lf 57731273498697)) (lf 3391845)) (node (node (lf 14966595743) (lf 1144039658134208566) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964805) (lf 7305631311597431685142) (lf 48933166964805) (lf 48933166964805)) (lf 2023651) (lf 139647305891868)) (node (node (lf 57727649128485) (lf 9371981927318366765128) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 891813892027105312) (lf 1728595) (lf 1728595)) (lf 3383707) (lf 128652189450336))) (node (node (node (lf 1155085) (lf 126450682740776) (lf 1155085) (lf 1155085)) (node (lf 20669939748) (lf 101166076616740) (lf 20669939748) (lf 20669939748)) (node (lf 1876069) (lf 1044939579503476798) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 84023517546408279781031942) (lf 136350985551916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 7674521155976508391444) (lf 4765294659) (lf 4765294659)) (lf 136355080093896) (lf 3391859)) (node (node (lf 1335331) (lf 1053944574500307002) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 855785094336987158) (lf 14027399365) (lf 14027399365)) (lf 7986798647) (lf 9328820278)) (node (node (lf 8633913991695816810634) (lf 136347495694420) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 52232775720983) (lf 828753601907441700) (lf 52232775720983) (lf 52232775720983)) (lf 3162391) (lf 1144050654123114616)))) (node (node (node (node (lf 548883) (lf 6442893340) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 139646433230934) (lf 3288719403) (lf 3288719403)) (node (lf 12691900403601495457864) (lf 7969786164642314584102) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3326241)) (node (node (lf 1433739) (lf 128649974677544) (lf 1433739) (lf 1433739)) (node (lf 102816351084699) (lf 5682272791614206427148) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 1071975470918910040) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 85232590831888008332066826) (lf 1117002666804314166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115941660810297348) (lf 7674611227969055965204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826438324327) (lf 3359103)) (node (node (lf 55528357437477) (lf 1144019866924777536) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 8560262110191096102934) (lf 1695823) (lf 1695823)) (lf 1007707) (lf 1116998270033264704))) (node (node (node (lf 2483134469) (lf 126450682986524) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 1117019159478976602) (lf 16040452267) (lf 16040452267)) (node (lf 105785658228184424395685918) (lf 7969930279830390702118) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178801)) (node (node (lf 1450129) (lf 1144039658134208552) (lf 1450129) (lf 1450129)) (node (lf 96114251527134608856825886) (lf 7969714092754625363980) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108608413863) (lf 8781695118660283990078) (lf 128108608413863) (lf 128108608413863)) (lf 3359067)) (node (node (lf 2214846487) (lf 6443188278) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 7969876226739257507860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1144045712428351662) (lf 9328836636)) (node (node (lf 88858040197222780681601030) (lf 109957605916744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972619) (lf 7969930273233320935450) (lf 14966972619) (lf 14966972619)) (lf 140203706269886) (lf 9328918614))) (node (node (node (lf 1646725) (lf 94561624227880) (lf 1646725) (lf 1646725)) (node (lf 97318457409680) (lf 17046683744) (lf 97318457409680) (lf 97318457409680)) (node (lf 7181475939) (lf 1044936280431722544) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 12013756563) (lf 1053936877918912556) (lf 12013756563) (lf 12013756563)) (node (lf 35738356162593) (lf 7674701295563557027852) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273269289) (lf 8560262142076933308496) (lf 57731273269289) (lf 57731273269289)) (lf 3424615)) (node (node (lf 12819095703) (lf 16643981366) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 7010501420816051503126) (lf 57730333745223) (lf 57730333745223)) (lf 1859763) (lf 327687)) (node (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (node (lf 5704933395) (lf 7305766425083811184672) (lf 5704933395) (lf 5704933395)) (lf 3260685) (lf 15301959780))) (node (node (node (lf 9887652990688889487364) (lf 139646432886824) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 5682263784414951669772) (lf 34638307581975) (lf 34638307581975)) (node (lf 59930430971973) (lf 972885284000301124) (lf 59930430971973) (lf 59930430971973)) (lf 3227973)) (node (node (lf 14563942551) (lf 102260353220662) (lf 14563942551) (lf 14563942551)) (node (lf 5570617411) (lf 828747003763834900) (lf 5570617411) (lf 5570617411)) (lf 61030211084363) (lf 3375481)) (node (node (lf 2886000675) (lf 12482953274) (lf 2886000675) (lf 2886000675)) (node (lf 15638077641) (lf 972878684648833046) (lf 15638077641) (lf 15638077641)) (lf 17114783975) (lf 126453166161974)) (node (node (lf 26941055131661) (lf 1117018059967332436) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 828759099465662500) (lf 52232641372183) (lf 52232641372183)) (lf 3293463) (lf 126450682626076)))) (node (node (node (node (lf 1204357) (lf 139646432886812) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 1144039658134208598) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 909828290939273254) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 1695919) (lf 704552) (lf 1695919) (lf 1695919)) (node (lf 102816283967642) (lf 6051225687487578062860) (lf 102816283967642) (lf 102816283967642)) (node (lf 56631493189671) (lf 7305793463174249873470) (lf 56631493189671) (lf 56631493189671)) (lf 3375445)) (node (node (lf 102265185853578) (lf 6443139126) (lf 102265185853578) (lf 102265185853578)) (node (lf 15369576645) (lf 7969786154746709934100) (lf 15369576645) (lf 15369576645)) (lf 13503516619794991923246) (lf 3506559)) (node (node (lf 88255274378863047984037892) (lf 1035933474257371200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 828750302701420570) (lf 7449747535) (lf 7449747535)) (lf 2089087) (lf 13422911560))) (node (node (node (lf 4630814725) (lf 737308) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 17046683738) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 139652943691934) (lf 7010555475006696325162) (lf 139652943691934) (lf 139652943691934)) (lf 3375413)) (node (node (lf 14027202705) (lf 16643981352) (lf 14027202705) (lf 14027202705)) (node (lf 140200686117051) (lf 828753600296828940) (lf 140200686117051) (lf 140200686117051)) (node (lf 9076870068535266394310) (lf 7969930296323065118788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539291)) (node (node (lf 4228112411) (lf 136347495645238) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 7969930269934786052116) (lf 127007486189767) (lf 127007486189767)) (lf 974931) (lf 9328918556)) (node (node (lf 11678310562) (lf 109957605933128) (lf 11678310562) (lf 11678310562)) (node (lf 16040845519) (lf 7969732118148251156512) (lf 16040845519) (lf 16040845519)) (lf 3227907) (lf 1138774))) (node (node (node (lf 106507) (lf 1035922479140667432) (lf 106507) (lf 106507)) (node (lf 450611) (lf 9150639028225121796196) (lf 450611) (lf 450611)) (node (lf 15504023779) (lf 7969885249331675054128) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 5704425491) (lf 1035922479141044268) (lf 5704425491) (lf 5704425491)) (node (lf 106115691389105) (lf 7674737324360576057356) (lf 106115691389105) (lf 106115691389105)) (lf 66527500509225) (lf 3195245)) (node (node (lf 1318945) (lf 864793389479493690) (lf 1318945) (lf 1318945)) (node (lf 57730333810761) (lf 7305658333195195957270) (lf 57730333810761) (lf 57730333810761)) (lf 8523817079) (lf 139647305891880)) (node (node (lf 102816082665643) (lf 704596) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734814781461) (lf 7305793446681575456800) (lf 46734814781461) (lf 46734814781461)) (lf 3211535) (lf 1144040758518464614))) (node (node (node (lf 253969) (lf 1144016568389681192) (lf 253969) (lf 253969)) (node (lf 11437512780695877238806) (lf 6272559594774731063308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13134568226422340206660) (lf 936857586492899398) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3211591)) (node (node (lf 12416458901) (lf 12482723894) (lf 12416458901) (lf 12416458901)) (node (lf 15235326147) (lf 828750302298767380) (lf 15235326147) (lf 15235326147)) (lf 131407411962059) (lf 3473785)) (node (node (lf 12013838499) (lf 1026922976333529146) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 7305766419586253045782) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 206716307161192) (lf 136348770959414)) (node (node (lf 59926672416805) (lf 1144040757645852756) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777753) (lf 891813892295540772) (lf 1777753) (lf 1777753)) (lf 3244315) (lf 139646432772124)))) (node (node (node (node (lf 1335435) (lf 12482723868) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 15704342614) (lf 7449468967) (lf 7449468967)) (node (lf 12765696388194831515674) (lf 1044936279760633894) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326247)) (node (node (lf 3288473613) (lf 737320) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 828747003226963980) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798886) (lf 7969885257028256448574) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539285)) (node (node (lf 18143888236557) (lf 136347495596086) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 999900282278887444) (lf 1630279) (lf 1630279)) (lf 131407411994799) (lf 94567328481308)) (node (node (lf 125355869642914) (lf 125357211287616) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 828753601236353050) (lf 6375989319) (lf 6375989319)) (lf 14093884496544902398014) (lf 9328869460))) (node (node (node (lf 1613957) (lf 15301640220) (lf 1613957) (lf 1613957)) (node (lf 35737416572945) (lf 1144039658134208608) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332689952801) (lf 999900283755282474) (lf 53332689952801) (lf 53332689952801)) (lf 3506485)) (node (node (lf 5570207763) (lf 1026915279751790636) (lf 5570207763) (lf 5570207763)) (node (lf 140200551866527) (lf 828759097855049740) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266164902) (lf 8781623064364780814404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)) (node (node (lf 6375858207) (lf 136347495694390) (lf 6375858207) (lf 6375858207)) (node (lf 126457663258823) (lf 8560262109091584475156) (lf 126457663258823) (lf 126457663258823)) (lf 811091) (lf 128652189450268)) (node (node (lf 126455515504802) (lf 13422559304) (lf 126455515504802) (lf 126455515504802)) (node (lf 1513262256791076880) (lf 7969741125347505913888) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3326211) (lf 1138778))) (node (node (node (lf 1155211) (lf 105557411676200) (lf 1155211) (lf 1155211)) (node (lf 3691405331) (lf 136354877866086) (lf 3691405331) (lf 3691405331)) (node (lf 15772475619) (lf 909831590682116158) (lf 15772475619) (lf 15772475619)) (lf 3375425)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 106115624206496) (lf 8781623033578455236620) (lf 106115624206496) (lf 106115624206496)) (lf 136904835915977) (lf 3309935)) (node (node (lf 10625756967207516225552) (lf 8486403096093294919738) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119311039013063) (lf 828759098526138390) (lf 119311039013063) (lf 119311039013063)) (lf 8523800679) (lf 94567328907308)) (node (node (lf 129205167038635) (lf 136347495645268) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531270608053633044) (lf 7969885240535582031904) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326223) (lf 1144042957541720170))) (node (node (node (lf 647199) (lf 12885426216) (lf 647199) (lf 647199)) (node (lf 1531963) (lf 7231790286609372577804) (lf 1531963) (lf 1531963)) (node (lf 128108474425509) (lf 1071965575314260038) (lf 128108474425509) (lf 128108474425509)) (lf 3342663)) (node (node (lf 14564139157) (lf 105559559241782) (lf 14564139157) (lf 14564139157)) (node (lf 14161633475) (lf 7305649324896429572116) (lf 14161633475) (lf 14161633475)) (lf 130857655943338) (lf 3219847)) (node (node (lf 15235080355) (lf 9371972912422530613306) (lf 15235080355) (lf 15235080355)) (node (lf 1053955576127045770) (lf 7674728322658879438870) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 136904835801273) (lf 102260353220619)) (node (node (lf 97318390292621) (lf 17046683732) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348809) (lf 1044936279626416164) (lf 53332287348809) (lf 53332287348809)) (lf 3391773) (lf 94563771711516))))) (node (node (node (node (node (lf 286731) (lf 102258474139676) (lf 286731) (lf 286731)) (node (lf 95119165653132) (lf 126450683084886) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426865737) (lf 828755801064947750) (lf 66526426865737) (lf 66526426865737)) (lf 3211553)) (node (node (lf 1433745) (lf 5772050472) (lf 1433745) (lf 1433745)) (node (lf 11585104749883086422042) (lf 8191020978444014092300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1044961022799544484) (lf 1071971072872398928) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342667)) (node (node (lf 1269787) (lf 109957605818422) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 7674593213570546450452) (lf 55531042054213) (lf 55531042054213)) (lf 7315693613) (lf 3473789)) (node (node (lf 2751766563) (lf 109964048269376) (lf 2751766563) (lf 2751766563)) (node (lf 14027366541) (lf 8781541974282720559126) (lf 14027366541) (lf 14027366541)) (lf 136904768684216) (lf 1116994971498381370))) (node (node (node (lf 873787397950750852) (lf 109956800512028) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16040468655) (lf 786522) (lf 16040468655) (lf 16040468655)) (node (lf 69825364451415) (lf 8781505954281794551846) (lf 69825364451415) (lf 69825364451415)) (lf 3244331)) (node (node (lf 1187981) (lf 136347495694376) (lf 1187981) (lf 1187981)) (node (lf 69823216705591) (lf 7010483400919983849484) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726957799) (lf 8191291221909447508030) (lf 135805726957799) (lf 135805726957799)) (lf 3178841)) (node (node (lf 1279039888305586188) (lf 128649974693942) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56630687899719) (lf 7969849205141493235732) (lf 56630687899719) (lf 56630687899719)) (lf 1144045712696983726) (lf 5637373963)) (node (node (lf 30239321546787) (lf 136352327729216) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966989007) (lf 936849887898239002) (lf 14966989007) (lf 14966989007)) (lf 140204243271902) (lf 139646433132555))) (node (node (node (lf 319495) (lf 1117021358502264860) (lf 319495) (lf 319495)) (node (lf 106114751766673) (lf 15704342624) (lf 106114751766673) (lf 106114751766673)) (node (lf 1585320401054597152) (lf 936849889374634032) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473719)) (node (node (lf 10403111059) (lf 109962706092076) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287591070) (lf 999900281742016524) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 57731273498665) (lf 8781623065464292442182) (lf 57731273498665) (lf 57731273498665)) (lf 3424613)) (node (node (lf 10671579287) (lf 15435874358) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 7674566193072293806102) (lf 57729259987013) (lf 57729259987013)) (lf 2023635) (lf 9328574504)) (node (node (lf 10920940892388331929636) (lf 128656283091016) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5839167571) (lf 936849888300892192) (lf 5839167571) (lf 5839167571)) (lf 3178765) (lf 786443))) (node (node (node (lf 24740957921293) (lf 128649974431784) (lf 24740957921293) (lf 24740957921293)) (node (lf 20669939732) (lf 1044925281758674980) (lf 20669939732) (lf 20669939732)) (node (lf 57731139264581) (lf 1071961177267748926) (lf 57731139264581) (lf 57731139264581)) (lf 3547567)) (node (node (lf 10604437650) (lf 139649520484396) (lf 10604437650) (lf 10604437650)) (node (lf 5033730115) (lf 7969669061156398088212) (lf 5033730115) (lf 5033730115)) (lf 136355080077512) (lf 3424627)) (node (node (lf 2617548835) (lf 12482936890) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 891813891356016662) (lf 14564270277) (lf 14564270277)) (lf 7986667575) (lf 6040240139)) (node (node (lf 8633913991695749628042) (lf 139646433230932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106488855) (lf 7674593222366639472676) (lf 48934106488855) (lf 48934106488855)) (lf 3211543) (lf 94560953106460)))) (node (node (node (node (lf 548899) (lf 128649974431772) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 1035953265466703958) (lf 3288719399) (lf 3288719399)) (node (lf 12691900407449987481672) (lf 855785095410728998) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3178789)) (node (node (lf 1695883) (lf 688168) (lf 1695883) (lf 1695883)) (node (lf 104466155454634) (lf 7305586270103599759372) (lf 104466155454634) (lf 104466155454634)) (node (lf 61029942616135) (lf 1044957171689521246) (lf 61029942616135) (lf 61029942616135)) (lf 3260753)) (node (node (lf 85232590957989897410068490) (lf 1144024264971190326) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940565910645915652) (lf 8191120062033862934548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 61030076833839) (lf 3383707)) (node (node (lf 6778331173) (lf 12885606464) (lf 6778331173) (lf 6778331173)) (node (lf 5436465227) (lf 8781623039076013375510) (lf 5436465227) (lf 5436465227)) (lf 1007675) (lf 109957203165195))) (node (node (node (lf 4630618117) (lf 688156) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 1144040757645852762) (lf 12819226791) (lf 12819226791)) (node (lf 17047478478) (lf 8781623047872106397734) (lf 17047478478) (lf 17047478478)) (lf 3244337)) (node (node (lf 1712273) (lf 15435874344) (lf 1712273) (lf 1712273)) (node (lf 96114251522628260181950494) (lf 6272631652368769122316) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143526567) (lf 7674737355146901635140) (lf 131407143526567) (lf 131407143526567)) (lf 3391835)) (node (node (lf 4228128799) (lf 125351037190198) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 7674737328758622568468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9372022478413690945710) (lf 6040027147)) (node (node (lf 88859811084653856798556166) (lf 1035937872303784008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 6272631663363885400096) (lf 16040714443) (lf 16040714443)) (lf 3162371) (lf 125353654517846))) (node (node (node (lf 1646737) (lf 864785690750451752) (lf 1646737) (lf 1646737)) (node (lf 105564995960976) (lf 126459138850916) (lf 105564995960976) (lf 105564995960976)) (node (lf 6778806307) (lf 1071957878195994672) (lf 6778806307) (lf 6778806307)) (lf 3440955)) (node (node (lf 14161240211) (lf 11543412780) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 7969849200743446724620) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500738633) (lf 8781623070961850581072) (lf 66527500738633) (lf 66527500738633)) (lf 3457383)) (node (node (lf 14966579351) (lf 17046683702) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 7305649325995941199894) (lf 48933703852101) (lf 48933703852101)) (lf 1728691) (lf 327691)) (node (node (lf 58827831877675) (lf 6443155540) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 7674701306558673305632) (lf 6107619411) (lf 6107619411)) (lf 3293453) (lf 15435874315))) (node (node (node (lf 11611021453) (lf 864793387331960872) (lf 11611021453) (lf 11611021453)) (node (lf 11437260579116744491030) (lf 5903624713299868942348) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 59930430971941) (lf 999906881764573252) (lf 59930430971941) (lf 59930430971941)) (lf 3260741)) (node (node (lf 1515671) (lf 102261024309302) (lf 1515671) (lf 1515671)) (node (lf 13356277955) (lf 7010456383720266088468) (lf 13356277955) (lf 13356277955)) (lf 61030076801099) (lf 3408249)) (node (node (lf 3422871587) (lf 102261024571450) (lf 3422871587) (lf 3422871587)) (node (lf 15638143177) (lf 999900282413105174) (lf 15638143177) (lf 15638143177)) (lf 139654621749478) (lf 128652189450294)) (node (node (lf 24741897609229) (lf 1144039658134208596) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426780905495) (lf 7674638258362913259556) (lf 65426780905495) (lf 65426780905495)) (lf 3326231) (lf 128649974317084)))) (node (node (node (node (lf 1335429) (lf 864793387331960860) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 1053968763756265558) (lf 4228243499) (lf 4228243499)) (node (lf 50033349713947) (lf 936849888703545382) (lf 50033349713947) (lf 50033349713947)) (lf 3227943)) (node (node (lf 927837191354318986) (lf 136347495612456) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 855786745484361882) (lf 6125012663782550487052) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 65428391780423) (lf 7674728344649111994430) (lf 65428391780423) (lf 65428391780423)) (lf 3391829)) (node (node (lf 102264984453258) (lf 126450682986550) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907571875973) (lf 855785094202769428) (lf 125907571875973) (lf 125907571875973)) (lf 13503584176538181550126) (lf 3539327)) (node (node (lf 125905692565667) (lf 12885688384) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 7010483408616565243930) (lf 5302214727) (lf 5302214727)) (lf 69826438225983) (lf 5772050443))) (node (node (node (lf 1155205) (lf 126450683084828) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 1035953265466703968) (lf 1450033) (lf 1450033)) (node (lf 139652943691934) (lf 855785095679164458) (lf 139652943691934) (lf 139652943691934)) (lf 3391797)) (node (node (lf 1204243) (lf 17046683688) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 7674593209172499939340) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076870068535266394278) (lf 8560226106682844512324) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277151)) (node (node (lf 6375596059) (lf 125351037239350) (lf 6375596059) (lf 6375596059)) (node (lf 113263121064130) (lf 8191291198819703324692) (lf 113263121064130) (lf 113263121064130)) (lf 974899) (lf 125351036682251)) (node (node (lf 126455515504802) (lf 13422477384) (lf 126455515504802) (lf 126455515504802)) (node (lf 1712209) (lf 828753601639006240) (lf 1712209) (lf 1712209)) (lf 3260675) (lf 139647305891926))) (node (node (node (lf 221195) (lf 11543085096) (lf 221195) (lf 221195)) (node (lf 483379) (lf 136354743648356) (lf 483379) (lf 483379)) (node (lf 15772459235) (lf 7969930285327948841008) (lf 15772459235) (lf 15772459235)) (lf 3277119)) (node (node (lf 5704491029) (lf 1026915279752134700) (lf 5704491029) (lf 5704491029)) (node (lf 106115288670369) (lf 7969885229540465754124) (lf 106115288670369) (lf 106115288670369)) (lf 13282128667113555558440) (lf 3162479)) (node (node (lf 53330676293661) (lf 8412580091001303466042) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125765) (lf 7674593214670058078230) (lf 119310502125765) (lf 119310502125765)) (lf 8121147495) (lf 94567328563244)) (node (node (lf 129204361732267) (lf 136347495612500) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 7674728328156437577760) (lf 48933972254741) (lf 48933972254741)) (lf 3244303) (lf 15704342535))) (node (node (node (lf 385035) (lf 105559559241768) (lf 385035) (lf 385035)) (node (lf 11437512784544503480342) (lf 6493920523659648335884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 13134568226422340206628) (lf 972886383511928902) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3227975)) (node (node (lf 14563942549) (lf 1116994970222805046) (lf 14563942549) (lf 14563942549)) (node (lf 13624729795) (lf 7010483405318030360596) (lf 13624729795) (lf 13624729795)) (lf 131407411765419) (lf 3506553)) (node (node (lf 15235063971) (lf 12483035194) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 7969849206241004863510) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 206716307161176) (lf 139647305891894)) (node (node (lf 59926672416781) (lf 15704342612) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287348821) (lf 936849888569327652) (lf 53332287348821) (lf 53332287348821)) (lf 3277083) (lf 94561624227868)))) (node (node (node (node (lf 1597579) (lf 1144016568389681180) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 1117021358502264918) (lf 7449600047) (lf 7449600047)) (node (lf 1826911) (lf 1071957877524906022) (lf 1826911) (lf 1826911)) (lf 3408169)) (node (node (lf 5435957261) (lf 136347495645224) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 7010456379322219577356) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214755541699262988326) (lf 8191246185913173721150) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359063)) (node (node (lf 15944730714125) (lf 139646433132598) (lf 15944730714125) (lf 15944730714125)) (node (lf 43435608825923) (lf 1044936278552674324) (lf 43435608825923) (lf 43435608825923)) (lf 140203773485263) (lf 3624108043)) (node (node (lf 1026915284114751620) (lf 9371972915721065496640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 8560036932408750424090) (lf 7449731143) (lf 7449731143)) (lf 140204310388959) (lf 9328918612))) (node (node (node (lf 11074117765) (lf 1144039658134208540) (lf 11074117765) (lf 11074117765)) (node (lf 11215841098488869093392) (lf 1053968763756265568) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287299617) (lf 1044936280029069354) (lf 53332287299617) (lf 53332287299617)) (lf 3522869)) (node (node (lf 1812127763) (lf 11543167020) (lf 1812127763) (lf 1812127763)) (node (lf 864796144299262110) (lf 7305703363693911605260) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870067985174806694) (lf 7969930297422576746566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993)) (node (node (lf 10805829787) (lf 139646433230902) (lf 10805829787) (lf 10805829787)) (node (lf 126457663250626) (lf 8781623037976501747732) (lf 126457663250626) (lf 126457663250626)) (lf 811059) (lf 229383)) (node (node (lf 26940786663461) (lf 1117002666804510792) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502259728) (lf 7305703374689027883040) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3449251) (lf 139646433181707))) (node (node (node (lf 1269899) (lf 5637586984) (lf 1269899) (lf 1269899)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 15504007331) (lf 936853188446388286) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 10256632915856606773254) (lf 9371972904725949218860) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 869299194036617376) (lf 5682272796012252938260) (lf 869299194036617376) (lf 869299194036617376)) (lf 136904835899593) (lf 3342703)) (node (node (lf 12953329823) (lf 109963645616186) (lf 12953329823) (lf 12953329823)) (node (lf 14027399367) (lf 7674638250666331865110) (lf 14027399367) (lf 14027399367)) (lf 8523800663) (lf 11543863340)) (node (node (lf 129205167022243) (lf 125351037239380) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531272257522401300) (lf 7969930276531855818784) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195157) (lf 16643981323))) (node (node (node (lf 647215) (lf 1144019866924613672) (lf 647215) (lf 647215)) (node (lf 34638576050203) (lf 7305577262904345001996) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 1044946176573243466) (lf 125909316706469) (lf 125909316706469)) (lf 3162443)) (node (node (lf 1515681) (lf 1026926274868150326) (lf 1515681) (lf 1515681)) (node (lf 15235375299) (lf 7674584206371291693076) (lf 15235375299) (lf 15235375299)) (lf 129207784521898) (lf 3375485)) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 14027415749) (lf 7969876227838769135638) (lf 14027415749) (lf 14027415749)) (lf 136905708339416) (lf 102260621656075)) (node (node (lf 97318390243469) (lf 126450683035734) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 1071957877390688292) (lf 66526963769431) (lf 66526963769431)) (lf 3440925) (lf 1026915279751708700))))))
set_option maxRecDepth 524288 in
private def p23673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ae37e866a8b271c2c2c947018e12164a374c7010b251b8e38385928dab1c142c945438dd2150a2dec6e30a85142636a8508802316f400845b78b6e00422dac5b5002116ce2d980108b5f16bc0084def808e37ba6b7c0bf008a35ba6ecc12b1bb137162c68dc48b3b16242ce4d2780c2349a694c0611a5133b60578cec816702cc67f41e780c2079a0f0c06103c1078e03081e283cb01840f24ce980c233a266fc05f19bd044e02f8112822f017c08b4d0d85ee343267dc03b19f535de0578d769bb3015c05d811b0215371e23080269abb06fc11f45e98c4e1bac2f48135008e09b46e346559ae2195232cc6b90cb1185e10d8047026a376430b8d5c9c3b086c09a827f1aba0abc30bc6170dd619525b4cc1504da2da2343c65b0d0d386e2e385f18df617c270cc0210369385e05c80de9c2b10fc1dc4e1382e208c40da4e1184460932707c141012d38360b8819e9c17021404484369c1300ec0284417882e33aa2ecc35f00a102062ec80809c0f0bbc1ad83389b07026c6c14e05815a005c701c36300a1380605a8dff874e025a6fec02101cd37ee6c0806c902f201c14f88168bc71b6c2f14df9859a05626fbc0591b2137d60108dac9be717cc33a4df19b7a05726f7c2151ab937b605a8dea8d031bf43404deb80c2088404b4631810218c4070437d80c60df26f4c8af1bcf22c428688b68ba7088c04b45b1810216c42e94de58112093a6f1c2330a5517762ee80809bc30214048824c9bbf0a6c0ac4ddd8ba602020d1c1a3035d1b9638186e50a85216e14e885a9bb70d741e14dd984fe0aaa6ebc2cd0485375621e83be9ba70b2c12746578db6195a6b3c0110102359c2d94dd1887a0e4c67b4dcf8d120efa336c6eb0cd937360b982048cfb196c33e4dcb85aa093a6c0cd81010137260b9819a8bab17540404d6984fe02046b4810a99ef02041df8cf70ba5371e05f80de83a309fc0e84dc5879e108420d42c5844a0b126ddc0911b75370e02c81d09b8308ec1694dbf853a0b3a326c7030c9936f66b886089b7702141274db98162093a6dbc6930cb617426dac2ef066d18a631486b90b9d36ce111824e80e7017405481ff00e536c637886609b5f07fc1264dad844606d26d5c5751b53164c37787030e01369e0e38da58c76188637086208b83170434d4da38446355a35fc6bf088536862aa85749b3f1c44357c7030d5d1bc637986f08bb7176c04046978e061a5a6cec25704cd16762af84250b39366e12b82649b3305241644d9784b60a9c142470d8e1e1c346a74d958752025a6bfc0a71afd363e12b8d8e8c4b074c0408d670c49188e37d86228dff00dc37f4d938dd6185a6c8c045010218c40724d8f84ca34ec142464b8e1e192a6c6c2651b1735342ba45c98dfa17226c4cd5b047d33ae2a1859319d61b8a2e2c5c50b3901ce01f80729b0f18546c2c6fd0c4935f60238d7c9b0704ac08e808100d636062e986fb0b8d35fe02e803700e5175e2eb80808cef1bac33b461b8c361ae433d4d7d82da06ba6bdc2eb07da0cca6bcc0bf0b7135de01d8d029aeb018c1d180969ae718c404045b98b7202026b8c6eb0bd118c62f486eb0bad16e62dc85d88b7716ec31845e58df617922fbc22f036917ae36d85f68b7316e42f580de9adf04cc06f4d6d89b606822f9c6fd0be535ae1d684368ce71bec3394d698be6359e37e85d49acb18140ad411580be04526b1c5eb0db618626b0c6070bbf1bf42ef4d5f8b76186a369c7030da5068e30d80810b76176a0cec19d002e068a6aec16d0359356e040862d0df6174a6acc22f1aaf05c40da4d5582e206da6a9c2ef067533ce00c80250335339601e8cf28dff029c02845c58e1a1714324c6ff0b25046602f81188587155467242c18586024416045c38b86192269dcd3b0c9535460bd817d0aa117062e086f69a9f155469f4d2f9a5e192a6a6c6ef0c6f1c0c31b45bf8de216fc33082ce8b6316c46a5c689077535262b1832707e1351e04a84349a8b343c0134d438ac216726a0c65d0c831c3c3204d3f8b12167231cc63905a216fc3304d3d8e1a34ee38786349a73099c688c5931a2218e2373c255035209c2356c6e70a851a6637986988bf71ab438785fa9a6f15a42d44d358d661b0c3284d338d2a34c638786ac9a5f1c3c3764d2d8b7e1914139469f8e1e1a7a695c6f30c7134a611581e09a4f08a40f146bf8de21bcc35f4d258ac20a7c1384d2387f234861e383d882eb05d40b982949a3f0ec46834d1d856a0a4268dc06307560bdc1be4613847e184c37d862c9a33021404484309a2f19e468ac6db0bd5344e04780268d8f164c3638d118de61c12687c17502ee1542686c3ab066d342e2b4842e9a130ed404b4d07828a10c2682c56b0b090ef61c783bc9a070db40284d018ad2160a67fc3a7078533f62b5858299f702b40284cf986d2014267bc6fb0d1133d6113852c88670bbc19c442f8866024c2174ced874a33b2679c0af06ca0142678c3a506be0ce2677c3a506be0cda676c35f078533ae38786fe99d305e40f04ce78aea11dc37786c58e061b12672c5750b36338e3768ce18e1e1c3266fc0cf0225337666e89e307f6282266ec3ff080a275266dc55b0aed336629b826499af14144584cab8b1e096c14d8282984732ac64f8499184506f60bc8229037933562c68421079e1062669c1a9038d) (q (ReplayFast.packedGroup 6 0x1eec3a14a9b8dde18dc6cd41ef80ba017c0f781eb15351d2e0c581910e952a8e22684769533018454c8aa3023a047c5794aa3953201740308a7502362a8a3ddc05d00c22abc08e8bae8e7b1eec39e4b9187920f6a5a0c3db15d7099c56fc63f0d392a5602e806100be2a545cc81ed17352a5e009801d03352a3654b826d15be2d040908a8c95d3022c00d80e68947128c2a84a9780ba017c5c88ae902422a5a54cc05d00c2017c54c8b9302422baa3b4c7c1054e1da2777c013003a06823ddc1090f752bde2c78eee954f017402f8a9f953e3bdc57b811f154d34b63268642972f34b43894a9f953e2e5a780c55b04b6163c39a87290792101466d86ef0c6e1a5c37286d71b360f642248469030a0c0c24487389dff170c37c4efd8036004c06d476b80c6018428285070ede38ec3b54efb8f3a10143dc4ef98b820f6a74cc6ad0e252bbe74c86d4953f2bbc0908a9e9def046c08e8a7a9deb088c6aa4ef38a6614f41f84ef18c6e1b5c0fc826a9ddf14140e786490c960a0a0bfc17f03021542776c059041a176a775c04702ce16ba774c39b05d612641994ee789320cc2772c0bf0c613b8e21c842c9dc315742cd4edf81623b760a280969db70ecc19e4ed982e607826cfcac900562c7a386c70d0dd92e1e769809700be0a525c2cd9f08350046343801084ef2e145c3849116a909be137853704ed18a60f680690c52370a76bc4f106ed3b5636087009c2f00cc70b4ed380c208ac04b4ed189f6346a767c0b9017e29b2318c0450c613b36123806f04093b2e106816903d6074a764c39f091e0cb2763c095011206dc00b80509d8b051c06380e69d670eac7594d73825a35cc0714251851634a2125c251010e092a761cd2b0cc13a1e14c8e869d833aec1fb84251d7a0a6434b82db0d7a05542214ebf889611da75ec3c707ee0f6a75dc3c707ee16741ed86990e253ae611582c69d6f0ed42964eb584f2160a759c2f706713ac612a863f04c93abe21184429d5b1a5c36284750a7a0f62755c255053e09ca754c69907b13a9e3278d2b1b393a960ee82949d3b0fec74e83da9d47115c27c4ea18d7a110274fc45b004d3a7634d8e9b8dee15da74cc69907b53a5e2aa85769d2b1bbc2bb4e9388b611640134db19b620b42092c0d702493a461fd85769d1f077427d4e8d83ba0a3a143c257050d3a2e0b981e29d1336a42bb412380ae01540ab81229d0b371474286b09d0f055416d4e858de215da20ec3c908393666115828b1b313a0e023867b0cee357c2eb8007035d3a0602d839b0d8539fe00a819a86af0bbc1ab83369c87056472180689cfb172433a4e7b808a0fb43748d1701c939e60158045013639d43708e778bca171a73ac12100d139ce10882cd055539c622e84f88dfb027401786fc9cdf123c28a4e6d80d2390c0ad4e6b815a33e601e8cf89cd3027c017806c9b8f118c6e34e678b2a10da6b4c2fb05f2154262ec059042e35a25b4cb6918b9399611282d51cb9398e246833a9cc30e9419c4e5f879210622f5c5eb0b9a01aa72ec0b5049d396e0a680969cb30b541244e578d260efa6b2c5e51ac9395622b84829ca7089c1244e51844e0932727c151057d393615980969c0308940a88e009c9705446844e498a5a14ac22e84fe8187030c0734e47891a0ce2722c15b00d6390e2e486069c8306bc007832c9c7f0ec419f4d098466342271ec3b1067938ee22b84fe9c7317842e54e378bbe036271ac2ef1c670ec419b4e3184ae0a0a717c6930781340e0578d029c5b00940d04e2b874a0cda714c2650c6e197c1674e27887e056a712c0e11ac606ca2dbc0e11a2a16da711c20f0922184c0d74e2187da039270fc6c31ac93876119852c9c2f0f5c06c4dfb82a210c26cbcd97057d377613e82be9baf123419f4433876610ca6eac5bd0c69365e11985a69b1f124c6bdc2e50659350e04a82be8e1f169421a470b8b4a08cc16342f5817e04ac2e385cd0be2182c085815904fa0b2c15f42f385ea0bcc2a84709872a0eea383c2710e0b190431a47038e021b04220461b8c360cb237ec0551bf5068e02381a28b8b16242e246fb808e38720e8c05903a11bce1c98dd48dd708446eb46e9873235ea161c58905851b860968e168dbf163c6c746dd8b1e365a36dc5891a8513ce2c584f28833163420c410b80ae042a0d6c047035901b602a806c83a701640e9410d80ae0432087c057021d0cbe024832e865b0124196406980aa01a21bbc05b06ed0cae024832a86670124199433180920cc20d9c047036506be02381ae8363011c0d840e5808a0392070c04501c1038e02280e281bf011406f437580b60dd2035c05500d516662c485988507163c141441d8b1a107220dc58d08350a1e2c78286850b163c142459b8b12166a356c6f30d591b3637986cc8d471bcc35146458de6191236bc7030dd117f638185fc8b6b1bac2da46d18dd61b42308c6eb0c21178637585e08d871bec6ee45af8df616ba33fc6fb0dad199e37d867e8ccb199c33246538cce194a31fc6670c7d180e33386028d831b0c36046b38d861aca352c6c30d491a6e361869a8c031b0c30046cf8dc21b3a364c6e10d9116f638785bc8cb7196c36f46bb8cb61aea355c65b0d551a4e32d86928ce3196c33846b98d721b7235bc6db0d6d1aa636d86a88c171b6c30545098dfa14222d9c6fd0b65) (ReplayFast.packedGroup 6 0x8b404b4f2787620d5a792c549051d3c8e15a85a89e43088c0dd4f1f804200540d04f1d82e206e278dc54d09753c6622b8484865f0b94197476982da1da278bcc7f192613c461f4f15815a093a789c0d71d753c4606781189a13029c6844f0f9ac6038a786c173033d349e17383748fff0a5416447a189521e823f5c1791a4d1f9e01a835108e20c2a293c5270316063c3ff45278fce06443f545258a4a02542934f0b83ba0802784c5450a96354411181b68f5b12643d64ef782423bda308c5cb0c220652781cf030af13c1e1e483d89e071bbc1e48f0299c7166467185769c8b00ac72247b582ce1ed2782c12d014218c2721c1210136390a781c69707b13c061e88550888f0b4c22386c10cc53bf609d8efb87da038277bc1f300d13a6e2ac83f10d4a3a6a772c121013601aa76ac02b023e0362754c5e10be91e76019879c9c8b04847224b5b8056026c5ad4e9183e601b273ec455090539ce37c85789ca318fc1354e398ab215da714c5751a9a099a70dc16d034535f610a8d7c8e1b1c346d04da783e636223dac1bf0f69360e2b4857e9ae704b40ae4d119b161eea668c53704cd332e37786370f7517062e08572999319e433b8d150bae001407041c98c7618840e44c39889a140c23b4c3788aa1212619c4e709ca11542444c3180ae360a25ec63704d512e625e8545097130ae0968a6a96b704845ad4baf8aaa16625d0c26d043635ca5cdc2eb06e92e660998ee496d32e4c3774b63831e366a23dc1910a0e11ea5adc06b1c7203625acc6970d7a110a5a1c5690b012d061e38d4895ef39f40354aed84aa38a2570ca9504c92aee3358308954f2a9c6188c2b091e30ca553caa7199212446654aa78926126466847cd98f2126464847c9853e1b6c3e2c2cf0f87199438b47c1856a0b723decadf1b391ee622a84ba8f6f04bc73947b5841e068a3cec09f026e047c20a806b1c361e723d8c2e5068a0caa3d7c1670f5b08740d747ab8cda1a0a3d0c3b306711e7e04480870b4a14ba3cec0bb023e0432342c3770a2a1ae4342410f882a043a314c20d0c511e6609980bf01c91dae022813b0bb51da610a81b28ecb0f6c34c86608ebb15642ad892888cf18d431f85bd0df2119c2b9475995fa2c041f38ae08e8b06dc00e80968e7b15b42d347358a7e09a223ac44d08e914d629a85371681140622a85008e53108c20c431786220c5c0134721853e0b420f7c1ef0f0a019c3b987510fa206a402e8061040a081c11b81851b4e366a38ecc07182a13c460f41ef8e3a13040f787510fa2132c26687e10f2a10442c3471d8f0a07bc574808d01161c742b5856d0592023400e81b5011e018c03087e10ee61d443f18b6909a20a9c3e68c371c761f6429584f118cd1c76260878500ce07bc02e80610b021f843b9855b040e06146cd863f0f4a1ed437c8e908c9f15ac2c041ed987e2b240f68c4c80cf019c3c242a5811e023403180610a8a15ac2b482a48a03136c241406780ce1f84280872d0e3a14040f7808f0116017c3d584310c9d1c7628081ef0e3a1ca4031806100ba007c00987b10e4238ec18d873d07151ca63d5875900c2017c0e7872d02122e8238ec5690f561eb421187b68a031dcc0f7808f011a022c02f84310a0215a4164871d1752318c153876902121d1238ec71d0f7210943e0471d8842109c3e4450183de023c045843100be1404394879f0eca1e72327c109175114060f787730e3a1c843ae858307ea023c045843104b6018c02e83c70a021dac39a87b90212109c3e485ab05321cf4142838b0c9e0c0c754476b88421ef239ec08f01060f0a280c56704b62ba402e8ac70a021dac60d4501878e163c041806300c2017c1f98b4316b61a840e781ed0dca1cf45b184491ca214023b5c08d0116020c030826d187a318c0f682c9189639442d3475d811a1d6e00e81b48e3b023c045843100be1d7438e875b0ecb04242108ba88e4310442c141f99daa110a033c7730ebe019c0fc87a50a0a163c36b86ef0ab63a443d641f98ebe019c2c7806300c21f1471d87c30a0e164c31f81f88def150c0f8c69b07b1019e3af806703e107e60c88d9a83e307bc390855b0b1e01740308729080a15dc37786370dae366c0fc81f1157511163778cda80cf1bdc3b286f70ebe163c0f78ae900ce141c36b86ef19b60ffc3cc42a58a5a1402151c4310b59019e2ad858f00c60174029806100be1dac38086d70d821bbc2bb83ff00ce1ec471d87ae80cf096c0e78af717422d6455d8c39054a0a8c033811d1dca0e3c1cc84448ed7018c03085050f9a38ec3d046f78ebe07bc37b47438a16166a37bc4050dee1a6c2c7805d0036004c06b80db07b614d42bb8a791de21bba37bc58f0dee1c0466d876a85af2bd4576811d14f107be57481ef0f0a1d7c579808d003a06d416b82d50ee63bf43a1828195322a9c13f828095e701740308204955f11dc54ac6c90c751eee12a826683df1e140f787bb0e3603fc77e8a988f7700740f480130336062c030805f173203fc3dd4a8d854e0b0a3a5c75109a21f320f7c08d03d2020c12681ee8503017402f8a8d154d07be0e782790fc200740f480630026018414081ef15e62a52140c1cf00c60184140873d1c761d2c5c986ef155e156c2bb8efb02123c025c9c63704c92bce0cf8e3b0fb12abe2c787470ed6062c6888d9a8f77))) (q (ReplayFast.packedGroup 6 0x2772382cfa50e0a3aaa437c905120e1014486486d853a23a242ec86d10ea0a6c43f485b90de216c42e41c78316071a671c18b1b35032e065855090df0a7c153886e9373155467149539372247247dc953054e23ea80dc6450e254066208857e9f0b366c14e8f84a02f2a6c6d04d3d9a7a3e2280ac1a91a49290e4a7829b1309229e45381a914853f062ba8da11f8139362d0855085630ac4726501389a2215a808c5550ab6253a807c087010a0b1a806c4cf09a222127c3c3c91f0d402e11282c690fb134443e4b8589ba15fa2ccc55f084e0f3c5c285988d970f243654fdd85763f7414745378a6e11da233c55b08cd23261ff840511913a161ff8e84a013134445b46ad84aa15843565007814a0eea802c6670b8d400e05282131b11119e12a85bd0dee119c376826508e215ca74ac55b1d29400656f83dc9fff157c1e78427170a34fa7fec5670da93d967b28a4c90b3064442c456784aa159c3564ffb9e5634f669e8fa49ff314344704aa3831e2a8a7fbc1911feb063c42b4aa39f4a2a545514ae195c22a8a518c58d0b1628c27f9c1a909393fc669b83b51e7d3fbe1d684309fdb35a419f4feb8822137c6c14e858ab23a12151c095045a0a8a7f4c3b508613e0620882790b0d100e20183f7136d3ae67e588c69a470984505c2951d720a424f2c6d70e2216622e0c5590b82348a4ebc5af0cd20c2a445c455090d220644584c9099622024e7c9f70a0a233a445c9af09aa222a4dcc93d080624324d9c2550ab609c24d6c23b059d245648a8407120d26ae4d689b9135626ca4dfc261051d26b64d68f81137d26b64e789e5080226b24dfc9bf07f2282a4d9c9d707fa26ca7f3c5551f813f96148829300c209827f1c05f00c20a4a653c3b51a0d2f4e7f18ca7087e2f4a7f1c43b08722f3a7f0cbd1194a10f4654426184be09840134fdf856a0b6a7eec22d0b513f6e04a84309fb30ad42d54fd784be116c2a84ea188423a8466a4d79808a35e27eac505117d1f163e2859a9fa7062c1324fd1897612dc1d983369f9f3e2414f87c49a1f343c0cd4fcd882234127e5c18b1f4914ee32f82d2824f055c29d812694770fdc51d4ce783e609aa5c9cce70dde14fc5c945378a6e2b8229dc5ff0c0634ac2c9853b04cd3afe54a8ebe9f93141c7e24419879e10627e3c29f0b3921460c8818f10a11cd669587349f8b06447584fc3852a0a4411581e29f83155c2ac8a1a995f0d541a9834d195d3efe2a6828e9f7b1afc2bb4fbb831622827dcc0a10f693ede0ab87208b7f16fc2ba4fb5853e2bb2365c3cf13ad11d628386d683e311d40f886ca94070f1c501484f8322063c4274fb38d7219ea66cc63f19b13ec6201830707b13ebe286855d0b313a5612a86e51d2928361fd8a0c97d706a45f54fad95d60f7a42cc18f10b136b600b8dac9f5710942cc4dd5889615946ea4e9f84aa15942de49df8916121418c8e9e93a327444ef44418d821a9434d855f078e10942204f4d9e9a3af27d4c3c71ef73dec3dd4b6996d2336a2d3c5690b4d3e662ab8f989f4f06447d2c25504c9394672885929f470fec2028a04947b3e8451e4eb19d62164a7d0c4051f3f035c7bec5351ef935363dd8d4d0ae53e762ab84cb1a213e6e32082709f33130c2ba4f4b81ae3d2a79bc0d716b33cdc1ee4a3b884a2d6475e4a13942628ea0fcc42503f13e5e79285aa9f2b0a3c0a481129f27162c22685030d8f1b1c23b4b6984aa2da27c8c07104093e3e04982c6986730cc2454f8d8442079a750c6af1d413e2e12a826893a30ffc4e84a1387ee284a7c4c561053e166a7bac58b08a2155c3728f749f0f0f1c5004f859a7638c217fc2ff05e2120a0c0c18102e612127c1c3fb080e26da7c0c4071379375612a8dd50f753dfe18a85009efb15dc79cc6ef0c6e1a5c79c4f7b95be0f6a7bcc185060612227bbcb690af13d162c48f449eeb1bbc2ba4cd18dae1b543778d2b19a215d27b7c4d908aa3dba7b9c157024d3dc606b88409cfb136473e4f6f8ad612d27b6c84501ae27da7b5c63504c93da628689c29ecf10441b84f658a1a29027b1c50d13e526ae1ff840913553d8625e86ee9eb7035c7ad444187b20fc41a184409a670f2420e8d3307b13d7e2138a069ebb063c4594f5b82ae1eec76182d29d3b0f1c74e4f599a561ac27abc01903413d5609f82dc9ea70a744b64f518d460fc274ec0d71d393d3e18a84889d3b156474e4ccb9996336a7a6c69d1e9718fc3dd4b21863206642444b17962e2c842cb8b1c9e93212406b89fa9e8f04fc04b4f458dae1bbc6d04f43853a1b7a4e4c403080a27227a0c0d707be2b7c1354f3f8ad216aa79ec0c501b526e6201840507ee26e279dc8450a0620f279cc3db1e6f15041334f358b1215547444da99b5215e2342c39b0d0939b604d8e6c98bb04d462e4ef781423bda722c09b1c8918a604e86289e6702941214ee387263b8a73dc13b1cf539be1cf8e6e9c47070c7114d0980ba342276ac0bb1da93a460168e90821f04dc0874ee7873e3b9a798c09f00d539d60158e7483a3085c0e846f381461bca375c0a10dd51ba602486e89e5f05ec0dc4d27871e349a6b5c14b1ad53cb60a581129dcb00ac7724e11815a3842795c29f0db51c2e0a8870a8dc301143704e03815a380a788c14b1e213c262528f0899d308a4674428780ae01641434f29876a) (q (ReplayFast.packedGroup 6 0x73c1408af3011a00740db8fbb0116020c0098051033612ec1638feb0ea609ec84d44bb803a004c0cd808d036e023c15a8f810a5e1dd43ed87610fca1f4c3a9818b0a1a2faa140c08d011607bc15f41cf80ce0a94046801d098206d4046808b00c2017c3dc873b0ada1ffa033c2a5098212ec86384c11fc6019c2958fbb0eaa0a7439682811f7601843b781cf186a08ec3a3472d80ce1304295805d00c21cb410287568e5b3f8c3aa829d1f760a06574808f011a022c041801300a21d6c208857f0b0e430c862856b01fe03e414087390e5a1cc42138c228eab017403087770eaa08143b1475585363eec3ee8061039e30d411d87548a573f8c3c2406780ce1e2a25dc06709761e32033c05d00c23f8c102806689771dd47f1878705360b2c045808f010602343ad84c109761f4c13d89588977020c045808f011a1d6c7dd8455097212ec2b6852a854b0a943f0473b8a923c6a39cc05d00be1cec3ea8783153e1db2152c4c1218e0a9238dca7108e229f2152c08d0116020c0098061003a017c260805108223e04163824f219615242b582a521920a5c07f80f903421d7c54c873b0e72131c38d50cb8982020c009901900a143262608586a18f360c0818b429be704740ad47d98cee0cb2374c6e91be6043a3afc05d00c2080c3af87d9039e1e12853c56d08ba429a862c08f011610da861c08f011a360c29541c9839209a2131c0250046098a856c45521592a8e2818aa2a18307f411282950292025a852c4d121493eee03080631c753c260de8f0909f535fe0fe8d7e9c5b0ebc70e416f82ce05bc13248d78ab6362c7d24043808638b418d485190a23eec46b50bf8a7e099285ecef1025a35c406b86091c4d1a9e33986a6a157141c85550bb82ce42e610781aea16f172477250b580de082257bc09f15ee4172859c13913b942c64f584c313e541662688a10a06b00cc82c4d5b814a356a80bc18f202d3fce2b28ff29b4b30745b8826d18c9071e6d281c69fbf0ad47f88f3f1a6e40d47ef50af88ba146c27d50ada0ea12fa17ec2fd06f942ae0c88536a153076414a50a78a3612d2852c18f0a6d3b7e1da8ede9dff0a9c2ad84cb1bc63bfc6d050a3876a0eb4738502582964092820c56d0a3612da6f1c1a920812ebe2118bae8f570b9c1bb87ab06150a0e153825b05052e560ee8293051e03347964a9d876a378a4d1c9a3172a2a72309c1f3013a184a4d1c1211539256662d8493181d24064d18959054e2402850c12f0146177284fc5250a520ed42d5509d845a079a84dd09b17fa31340df8c1ca137426c0e281c11815426e5f681c317c940ce81985aa8f871f0c3904f53931e3d4c51150999c56425e00c8050954b0e7c552509594fa29cc53f839f02ce2a9617283450c352a76552811b1539424e01180e6904f0d141eb8826972b047c5ca508fa126423c45a5093a126425445548bd831e062c45e5095898622ba54fc2a7153d424e26584d1149d424601d8d0ea11f295c2638a5c8c23134c52b402d805a07cc3088e908eb71d6c04b508d817e0382845c4d10fe107860bf81e0a11305e425581b6a10f02dc08950858ae2139a841c26d01c5420610d86c28187053c061507f84b60a1283ec5bb0dd5356e1098d5b1e6541ee09088409be304b46f880de8ce319c42e84fe18076120c0d04e278146389a406cbd31fc11fa640687e9035220da83cc45520ef1364242507582f208a40da4db3815a36ca839c3ab05ee0cfa2ecc0b50bb141c6741832d20df002400781a2a0db089c6f28cf49c2b0d2470a4fb39f661452835c3a10a3109d6022804704e92e4e11881ba8a6f2e4c299853697272e4c2ba5069871e0eea74cce991a7d34d669a841a8e0b158438250678932124463d4d519aa206e2832c33f004a06e2831c13b07ca2772830c39d0f61417e1c883e70f6137fe05781511bfd41761cb82eb0655416e05d812b0219031e0638f2c9c4304ec710505985ca0d1482bc3d7061139de7728e770dc1415622b84faa0a7104468050519b3a413e56f8ebca09b11747474b978abe2e5c2ce41ab83561272825cc670932316a824c37309f1411e0848dc4a08b035c3dd504384ae0a12820c25b04e13ef62028fbc9df33be42b9503f84b60a6c138503d8d2e348281dce8f03ba3efa77bc02b1ded3cce1098f329a1305446844e91813a3a4273ac09b1ce925ce2c489729743011c5d045b9808a16e2664c0451991186e24c861b0f593bc609689dc9a8b00ec6a24ce799ce07de2c881f71de214ea673c6d70daa197c6958ce705a5091e1238245012d148e2b685230b5140e637f8202a06f035c6ce4db19b6215d281ac2d91dbf089c76f503385720adc04b444382ae110a818c209040e09140f3502f88461b6a816c4fb19d212fa810d021049940ae12b829d0c71254e2a3854901a121be4378952a053116c0cb8484a04f0a7c2df4703884a1c0a811c257204525ce2c6858f12e531ce2cb8bf298b33164637859718e54076031901ca04b05441485023853a0a12810c221044e13ea80fc04309053cc60178f309cff008473f501d85e2009a755c88903522782501c0e1000a1b0a4eec0b901c1245611581e6921b13c40e9486f922a102443746398c720992483c22f036d14be119852e920b158475548e987da2e6243fc29d05a121d66308c890b2e3232365c6cb1406) (ReplayFast.packedGroup 6 0xcb453583e3091a2a1c0de814f14ea01640b485b5016e039a678c35f212e33c26f6c26d1bde187433e83e7065d374e17387e6845312341148a75044629dc1188a8b008a082c77686b90a2e02540488dd29bbf08a453a8059044629dc1188a8b008a082c04a8091014a0e542ee865b0a2e374e2ca8597086e2a1a6d6c139008a09b400285d71b22364c00581b2800b00140038e249a5f08bc26b8a728f3306cc6b18798819707ac11f40c981ce03240654d2985aa1c2a61ac3ed0c1d308e0578a8297d70e545414ae999ca29f405780511c122ba45388a7f037e1f6c53c8a770cf2399468a908314f52ba601d8a71037e29dc53c80ad01fe29bc0e08a8900322ba4579ccef15052ba657487ea94071a343448d7114052ba61c7805b01460d8c67c805114fa00643d08a8b15d229cc023821d14f2040c0778a8514d610fc1a7812d19ed2ba61b184ad1d8e0ce2041c01300c6020c00f8a81151201441b68a8306c6094453f4a9f815a025a54cc12f04221b0a4d6c059042e175a4d1c20f042a29dc6f68a74931b0bdc677425184a2263453b425184a202b447880a300920e3c02d843f1c2a1a2434786c30c16082c6e9815c931b09444c6499f8fba29aa4c6c9810092016c1c780a30d861a242d880a30eea2a124c0c20b041a083c1098a7514e64224545497d869223c24acc0f11509188e19684931511183e0738a6a8bb3005c0bc8171040602b40288a75004a251470285d9150a2a0c53c80ff01de29bc535843f008a04b43078a6f01462a241658f8102ba181416a8a6f0146016453d8217211e12cc36183951515183e0bc81711b66080a0cac01d02e229c44ab8179002e01441b18a8902fa0d6c243871b10a6174c53e803506be00944a28a7502ca25640f481950c1e188c4be8143027e29ec0e88a6c92fb2a0c5428a6f087e22824acc17102f2005c538895700a20d8c544817d06b6121c38d8e1110a729d45388a77040607ac429495782fa05e453a8185011202b453b820303d625541b1835b1512121c38d8853838a214a4aac025066d25161b0891f866e02240284901837e1f6c24c867b1abe1eba47fc0a5077d23ce24681b88fcb36b402846d99aae29c217ec3ad05f9186e1ad87388543016470d4251825a04ac3f28a6a801f02bc00783411c11003e0078243814208d6537813781fe29e2007cd77151208741cf84990da2003c36c851509d2145c31780af046e41c41218129054229ec1288137150e186c1d382eb1da608d454046d1838606fc5448a7109ae35dc54144d789320e7c0528a79020603fc5428a6f0eea0d243468677065a0cc426b83e30da22a1a007c499073e19dc6c9832d001e1eb2478ca850b63040c53c4235874629dc53a821502da12640d78d930c5e187432d839f0a16069403180af1aee2a2428b85b114f608d43758597012e29bc0a28a868b6319f424c839f0b622a1c4778a6f02022a141f1834d066123be050813103c916c6106816d0926070c0d7861d0cb60544120839f15060e9c2d8486d90da29d46be861d0cb6145427484f11a362a02436c3b102a23b4c0558a6f025a3b145354251874207940d1c13b026229ac0758a6e826f12440e1801f041e011c0b28007001e05b453a822b03c6079c0f4828b047e29b431786771d9229fc1288a87074204dc0d1425184560ec40a88dff1da62a0c0558395200604ac53741e58922070c10781a300b2015c0038a7514da388c0d7828b045607a430e81e50cb613a428a41a3841e011c0d185db1b1205940b686b903d229d428a82511a5213a41448fc28fff2a0c1c787eb9a1a2a02368c12d025629ac063c0c714d916c624c8e670a2d135e0048213014a0e4402485b08483084c052839100920d2c3ff84d71e66070c0e28a7914e629c407f8d5914de29ec09782411d9200242d842418ffe135c79981c514e229e407f8a6f038629cc6ac8a7b025e0294109824103d20e44024867b0cee1ae42eb8e6f00b213a43f58a7489af135c0e181c514f229cc53880ff1ab229bc1668a7a89af123c1a5839109ae0cb433b86d089af0d2c1c884d70da31a3480344d785ca29f40078213014a1ffc11f81e9091e0d2c1c88d930da206bc26b8a7308ca00f47068a7103d629d43f584e91cde19fc34490068fff0d2c1c886330d26401a3f2cec514d91f760778a788fb71264172839f0665129e75390428947129c25147d5935a3b0c7e942d793460b5a3e9c90113020a6c4a447d1928a267c14d897c8f871f0c47f82a712ad1f0e14f829d11e11e56480829f053a23ca3c6ccdb12891e1e47e82a712a91e0e1728ec88eef04b41f380e28eeb0e4470a476f80320ce23b6c0b90b711d8e83484f10ec31a2c34083768ebf0ecc19f475b9b6e0eea3abc63119921d56006832a8ea70a540a4828e8ea30a7414f88ee8e970a7c4364747923e25a414d898c8be3213c43c410b817e172c2e385cd1ae217c43058d6f1bbe042a39dc0ad0e7300f4028473186a232fa25dc017004a0c6a00fc01f0e9612ec7bf801f0ea2132c3e844bb8f2a12ec00f472d878e0fec1ed452b99b634bc65544bb89aa1d42033c7c31e55007e3f08067011e007c19f808f003e019c19b84c1082215ac2bf42a58a92153425a41cf9c9213f2033c067011a020c0098051039e093a140c6371f49073e2608f810fc1019e15284c100ce)))) (q (q (ReplayFast.packedGroup 6 0xe945418777016e01ec1d58a8100b616e206fc023066e037c2f78693026e0d7c1b08a6f15060f0454240df8fba29ac06f86bb825a08d206fc7dd14d602dc06f46239ac61da22fcc24309321ed453884d7001e2a0a215c98d150105e600581c302f10b26611809680ff006c00580990eee025c1d48a8280f7082c01081b50416006c0058a73041e29dc54f8a73043629ec105800b00f60b2410e8a8b075e2a041d98a7f05d60ed454389a31506085453a820f14ee086c53d807f016e09f41458a6d082a043c2fa85f90cee1a1c6938a7d1cd625f4311407b843a2a2c1d78a81076a2a1c4d18a83042a29d410d8a7b00fe01ec10580b70042165428f81e704fa0a2c5368415021e17e435d842b087a08d24d1c21d1516002c1d489a28ec30e545408b9909e20b9c3b04799843a0fb424c87989bdf0e5410f85d68de729fc1a08e49091a123c24c8a8914e60dbc77a8a8514e237bc3794e4994fe0b941c88341065a19dc34686f29c6729f453f82e50722012403183410eee002c1d68e33151604dc53780ad153e174c6f5822514e629d453d8499025e1f644d64e3380160eb46e5c227153d0f061a0843f0eee0f025ccc77715020e3c1dc40138766002c1138a9f0026007c7018a8895d30f9402d813107261ddc005820f173218c48438a6c8fcf083c0508167035e18546af866b0fce2a1c1c9876b00b61faa3f3c3b31c7a3c9c19b84a914fa0b8c3f38a88954b02b46e547ad826e29bc1b680b50016020c6ca8a8b00a200647358a7d1aee29c47198a7302ce1eb47158a7e8f5b04dc5378e05150e04c43d687dd14d60fb457447ad954a1eb4542861d01e219f453583ed0fb538ce05a836d0fc936561138d949c4b06fc0e18a711aee2a22711ca7d06fe2a02486c219121938160578cfe9be33324195445f85ee0bbc1c542979c660bdc177838b1c6602bc84b417d8016082c1098179953e29da0a1c1c1038629c467d8a7680ef357c3b4400b80160d0422f8a83010a29e40818a850e720d3c53e400b88be2a0c005838f150205f453f8077150a05061b08d0c80ef05e4539845f1506002c1c98a8702a229ec0a78a6b04da0514537814b1d9e1ddc21f8e051be1002e22f8a8302520504537800b14f605340a4815114d63b3c54385b1150a0f9407081430bdd002e22f8a830eee0a5c03b814114de05e453980470252086c040860b001629ac0a78a87087a0574702c08501220b2c166824f14ed002e0bc8a73008e117c541877700ee04a410d85d71b2609b40d9800b0b7101de22f8a830eee05f453f817914e6024c02d805700ee2a0453682f7028e05240a58a6b14f62a1c6d683e5066e363e1b08a8482871a4c379414188be2a0c3bb817914e604a40a0813f0286363c5354777814608d214bc48d02fa29fc22f8a83026e29bc3bb836306b60d845448a7d150a10fc14b817d14fe41cc22f8a8302f229cc023812901222a0417383b90d1a1a2c344866d0d021b0c3f38377042a083c53884e914ea29dc0b981fb03c51dde0be8a7f01260cf214bc05b052d05f60be8a6b0eee03c422f8a8302fa29ac0a08a6f029e2a1c21e8a8506920f8c4da477788be2a0c1c8817d14d6051c5368057025205e45398047028229bc051814d14f6086c04086b70bae19dc0a78a87012602441a08777150a0f8c77183311dce1654246852d1515363e53d8a6d1d9e086c1368e228eef0d041b783671512363c53e417d91e208d422f8a83014638140be445f82f229cc042813714de3924544845f038229e453881031c1203bc542835f1c4a29ac53f86791a2a05f222fc13714de16c45428e5b0bde1f74535817d14fe0d7c72c417d82f229cc3bb817d08bd396e33e8e591c4b3924544817914e60d041b5835f06ca2a1453f8a7d09260cbc1f183e71c4a2a1a72cc08500a2006400a8e091c922a24672871b0116277c4554e4986da024c04283c29c4b053c5354e1582062a12708c17f03cd251622e84f7096d117e1368a7a852f41cc540417d825205340a4815114d63b3c77d8a8682f305e483a8091036a05ec049819514fe05f45358a7902062a141f3889482fb29d40a68147029e03c453d8a6d052e2a1c542827f07c621c20bcc99f20ea29d402c8091036a009400b81bb008a021409b805114de0d040bc84b3128a0d7c22f8a8b150a2a0c53d8219072a028c21f8e57214105e604881b502e229c40dd817909562a240e28a77012206d483a8171040e38420bcca7f012206d400b808500a20d0409b8a6f20ea29d402c817102fa06ec2468129151605e41cf821914f6389454484b50ada29e40818a8507ce1d5c19880a30cf22a0c68a8ce501c21c6c4458ecf1c2a2852712c341026e29bc1b7836d150a2a0c1f380a30ead38562cb8e149c47015c2dc4e1582962a1a2ecc1fb0499117e259817982f205c4117845f004a007400b813700a2385453f84ad128a0cd41ad8a891cb6121c38d81050bb239644294e15802e01441a0817914ea2a2c10c8021091a0e7c71183311c4a38545354e25826e29bc11780dd025a332405080a314ee2a0c1b58e5d05aa0412711c0211c2a29ac1f388f09c3705e453a8025003a08645458e1b1c962a1c1f68a7f09661d7a70dc20d015a29da70ac14d01cd38361d68a869c0b1dd434985ee9bff0e3c17383769bdf00d4172839100921a3433b905f0f62) (q (ReplayFast.packedGroup 6 0x4b40228395046a29fc2d88a850eea0f9c50140df8692037a11ac363046a29e41288a7306c61fac0418a7700ee2a0c3ee8a6b026e29bc5748e1484a30d8c25682299d8e0cf2041c13714de020c1288a8b045229e2128c077150604dc537800b0026068c53f8251150108a61148e6b14fa01dc541813714de0d8c53f86f304a22a1c7198a80845339ac53e87dd14d6040c542822907ce0f9453f8235852e2a1a114c07715062a141a7813714de10fc4da407780ee1eb453b407780ee0db4057909880ef260412184c100ee2a2c1b687dd14d604dc5378e05150e0e840968a7f1a060fb400b803d199229f43ed82e514e623cc19941a3875e372a063ca6f026204ac0638a8681cb04dc537843f12b1037e09683e71be103461c883431af5033e09b8a6f07220ed4543897d087a23fa066ca7f14e6083c0248777071a001400584d715160ebc1da8a81150e016c175897d0346175c33b8c35065501fe1cf834505ca37c203dc457091101de0578a8914f201dc53b807b1a06040c1b68cf900322a140778a7d0f4229ac53f834507ce220a03dc3a9001601ec7128a7280f708c4255874480ef1eb45444075816a3652002c02301be29fc0688a6d019a033c002838d073e0e741cb8a8b150e2a041be84f50aa2167c6b54005846a01d403b8a8b086e0014543807f0caa1f74535807b016e04b43184077800a2a1c03a807f0caa1f74535807b016e006c005807714ee0394537812d153e0eb4540805b0c61039603a8005150e01dc53b86550fba29ac1148a7300fe01ec06f8a7f093217e203bc0df14fe08a45398499000a2a1c03a807f0caa1f74535807b0da21aec16440758caa08a453980df14fe1f74535807b00ea1ba454584991b5a29ec112822b14ee29d43688d2f1afa2a0c30e867d1dd21f6c7114075812a19541148a73000a2a1c06f8a7f0fba29ac05b80750eee090c5418a771732089c11080e5151629d42f6849900ed1ba632a822914e61f74535807b016e08cc1168a7b14ea04e41368df68cab1f745358a7901be29fc1f38e148c47370c0f4824a8453386448f822314ee090c3ee8a6b045e29ec09c82288a330eb4683407f8036002c04c8777012e0e9c54140058042001453985f714f600145398df514ee090c3ee8a6b027600840dc8229036900163ee8a6b000a09b432a8a7a800b146453b80df14fe01fc54584990c461f74535813b07da01ec05b8953000a364232ac51914ee037c53f807f151612643118aa514f1188e06f8a7f0fba29ac05b8221044a29d453d826d0c4638822fccdad14f629e416a8db880ff146453b87dd14d604ec06f8a7f07da01ec05b822700fe18c421bc02300b2016c53a8437150114663ee8a6b0276037c53f83ed00f602dc121813714de17e454586310042016402d8a751502146427b909c8bf3090c3ee8a6b0276037c53f83ed00f6126436882c88a33034453680df14fe1f7453580b704fa0a2c53d826d1c4219543db4437875e13dc1be42c99d0641bc19940d181be29fc3ee8a6b00f6015c2fc8a770486034454382a5873a23a2068c5191516034453d85a5003617e453b84370016090c1648e0b012d03462fc8a7701a229cc3ee8a6b04da0a922fcc5191516034453987dd14d604cc02b80df14fe01ec05b801b0016089c03f82c9012e02d4541839114f223a42dc8a8704da34a453d42c98a322a2c3ee8a6b0266015c06f8a7f008a01ec1c683af076a0ea42ee8a81150e2a0c33e82eb07da25f419542a5886e090c15280df14fe006c005838d07220b2221bc2430a322a2c0688a730fba29ac06f8a7f0046002c04a823314f609b4152839d072e2a1c540837d0a4210da28cc0d114e61f74535813300ae037c53f839f0bf2146404a80df14fe034453987dd14d6002c110822514ea29ec0b6826d0f3210c4543451981be29fc0688a7309321f7453580b70036002c28c80990eee090c4a98097150629dc13683a7074629ec53c8a8715020b546ee86e88a33037c53f839f01a229cc3ee8a6b0266015c28c85f98bf229da28cc7dd14d60344539851914f209b45528a7a8a33037c28c8a7e92a7037c53f87dd14d602dc00d800b01321ddc04b8a83074e0e8c5438e7b15010346068891f804206e2252c3a70861034601085f701a1043e165870a81a3123453d80d115121294255810e8a330e7c152c7dd14d6015c09980b700f616e2087c0df14fe2a2c1cf87dd14d604cc02b804500f602dc0118021001637d453b8243036a41d42ea85db012a29d42f986b904fe13ec1be8a8109e2043c28c8e67150d03463ee80df020e130406882311c3103464a982a5096a152c06840df9346123406f87dd14d6008409b8a6f025a2bcc53d826d14e6247c0da835f1bbe2a0a579c91f0fba29ac09b8a6f025a2bcc4d1801b00160cd41af8363009e2a0c54480970eee08cc112822f151629dc0f28a72923f008c00a891e97d7022419b4af395e62fac53d4af380fa268c24680df0fba29ac011802104da29cc0da8ddf15e52fae1c680230036002c3ff809704662a2c6778bea8fff013c05787fe97331f74535801b00162e624d1c02313460cfa5ccce01016a29ec2e9826d14e5268e3ee8a6b00f602dc1c683b107560e945438a81150604ec02d87770c621f7453583b1150e008c1f28d8f0675037e06f83b1150e1f74535838d0276) (ReplayFast.packedGroup 6 0x3c54580af150602b453b8099011212340038a7f00ee2a2409b8a6f001610f4543807904221c3c53d4079825a0d2c1c8804900f219cc3618009065901e61a583911a95013e0038a7f00ee2a240578a8306960e440568a77013202240438013091a007c09b8a6f02f2083c06680788027001c53f80771512007c09b8a6f002629cc249804f010e022404c80ad015e05e453b8a8300f2083c1c8834b019b03946159070809f001c53f80771512004c5398493001e2a2c00f813714de002c063804f14ed031e5398007001e2a2c03b8a89003e002c06380970752033454140c780ee2a240e1800714fe124c0078a8b026e29bc116823314ea29ec0638d7c8107001c53f800f151601dc544801f026e29bc005804f80ea089c0d1824f1506025c54082cb0eee0e441a583b505d62a1c1968131087a19e4305815c8027003c5c98a8a800f001c0078a8b01060ecc027833c800f01dc544800f1516004c53b8083015e2a0c121801f000a12342598a73041e070c003862f0c66364c34981af02ca059c538803b004e0bbc17b8a7d1502032e1a89068800f032c53a800f1516004c53b8077151212cc53981c3041e123404180af1506090c09b8a6f0fba08fc53581e9009e046453887e7150a10fc003411980763722065c00f1516004c53b8077151212cc53981c3041e12340418243026e29bc3ee8a6b025a1ffc1504083801e2a2c0098a77076601dc544801f026e29bc0058097041608c4116823314e629d453d81c302da020c24681af018f364c31786ea810704dc537800f151608cc53d812f045a29d402c801314ee01dc544823114e6070c023820b0486020c54186eb0c5a1b0c1c78a8105ee1d7a007c0771512007c002800f091a12442478a7314fe06f453a808315061ddc1ca80cb14e200ec0b88d55004e021c17182f7018e2a041a08762819701dc544800f091e29fc2488a73091a032c0438957036d032e03b8a89001e12342478a7f01062a0c1ca8777092229cc0de8a750432007c09b8a6f0016031c1a0835b06c229f4542843f077e1d8434883ab0b76174c53b81c50195031e0288ec70edd020e0578cf0801f01dc5448083018e2a0c67285b1150a0464539800f14e2070484a400f818e2a0c0418a7f073e01dc5448ce514fa0d1c172832d0cf6357c08c8a73043a05f40078a770fba29e4535826d14f60894552417d815e01dc54481b10ed2070c0e08a7514ee29c40a1c2210bb1046608c81bd14ea01dc5448f211e3a29dc1018a71038a07ac42a4119810629fc1cf80771512031c5418ce514fa0d1c172832d0cee0124285813714de001400584b90232039c5358da320ea35640968a7714ea29ec12189ac8233142c03b80830972031c5418ce5111641d408c41418426175a08cc0771512031c5418ce50e3629c40418a7f073e29f41a382e5065a19d46c280af003e002c53a885302d2174c11183a3150209340f4890c818f23c408c87cf010629fc03b8a8906961ddc1cf8049003e04dc53787750d1a1a4c33b832d06620bac1f183e715022a1c53580c7075a05f42ee4119810629fc03b8a89048229dc056834b0eee0e7c285801f026e29bc00584b90ba604640a08a7d06ce2a143ba868d0cee0cb419882eb07c638345404141810629fc285807709720464544801f0016090453b80ad0ba60d2c3bb813714de03443798677150e1a341d690691501046603b8a89048229dc05687e48107020c04483a50756046404183a5150604dc53783b1150e10f45204119866a1ce41c5408380ee2a2400f80050106046453b81c3038a29cc538803b02e2009c17782fb1fc1046604180771512007c0be813714de002c0568deb153e174c53a822514e601640b687dd14f6011c0a18a6b025e0d7c1368a8303661ddc6c98dee810701dc544801f0016020c539811914ee02b42e94119810629cc0ca813714de046454385f714f604bc166814115060e54541874f0e9a356a08cc0771512007c0be813714de04642fb8a7a82330e842cb86eb0a2e19fc316408380ee2a2400f817d026e29bc0418a870262079453d823514ee090c08c86ea846b020c54381e514f6165c09b8a6f02620e8403b8a89003e05f400580ad1bd629d46be82a10c3a1ddc32d8a8320d613c421541e5874201dc544801f026e29bc00588ef14ee089454f408380ee2a2400f817d026e29bc041807d025e04ac53d886d14d9020e03b8a89003e05f409b8a6f010629dc12181190dd629ec0f28395150605061af82968233011c03b8a89003e0014317862d1b263a040d787af1502059453882f70076009a041c0771512007c0be800b015a37ac54f8a75044a29ec041826d133d020e6be86190cae0014005811902821bec04182ae82830b2c6be86151b0a05b414e86228233001400586170556020e536827d023101e610783910696124c47f868d0cee364c7204007800e04dc537812d041e011c03b8a890486007c1aa8dd1150e0a5c0278079072a2a2c72583c114f641f43484079841e011c67b4007841e01dc544805b00f2001c54082f70756020c542835511fe1a346c98dd7035d020e02d8141150101de03b82351516020c53f836308be1e82041c08314ee26043ee8a6b00ee2a0c09b8a6f0eee23c406fc391025a0d241f380df00121d5a11ac08314ee260403b8a830eee04dc53787dd14d6))) (q (ReplayFast.packedGroup 6 0x112c12a8e9f1ed52a160f3909d045616a238dc45d205911ae4d88a8508d615a44dd895f1d6a0fd438d4a89839a13ea542ca8513612a1e06b8828950b257c4dd89871052035c08487af121511ae4d8861108d51c6e38d882888d7272c4e0895f1376242c1e48a7b0ab62a14233857310121bbc234846b1d592a161fd89b6950707747df8082950334348564a7f8a36413253eceb9110929ee2c689ba94f3146c39e4a778516045229cc5310a723be253ac3c715dd29ce63b8c1909323232538c0d71e9929be1c8832a94db32b461384931945222e4458b7894d70ffc299479984aa1e6251ecbf517ca12645ff49ff87da2e3a4f7c88b16ed277e0ef829488170ad47f1840a936b08ac34249ad97da15f45f849a7862a120a243c4df0afe151424349a388b605c4242499f807201424c4c05f1e8d26064c08ac5014a2af24c0c09d013e311a4becac902422f2a308c61112c340344e084d5115518464e58611116925661ad8d5292af00f41ad80510e630bbc1ad8bea868f0d1c3984953997633141a18ccc923f26444cb8421131d21860b8803b10c2003a486c12d02722f3a479c0571af123c6473823b135101b61c783b91b6e01b2436c57110d923be153895a854b015c152488b91160fb41f28c9c9117327c1f38ca890c33c74430888b1e390c361eb80330619222e01d888a91d30f8c5b3486190c205c401d81a108aa3f82445c1711ad9220e1fd8405112521f662283e716b921b64ce887d134d21860b8803b062a068242fc395077d215601d81a090a7020c1d78e8e807f00fc0d0483f99ba292c51083f713f5209651c8a11084a29620e9cfa113f905b60b6821503a5076e23181db09f5205e06b8e5081970294065400b827209b4787800a902b0184794474d87ca184a37dc74d0df6207a404ca9b0ae51ffe15a828e8fd704c409d8b4a801f003c02847e79a460b023f2c86110d6101442f47dd83ba41523edc3e307ca2dd23ecc18f16c6131c75f4243848612fa3e8c1db08c6060a3e1cf19062a13923dec09d0c6110b621682d088372b7c5c842858c9a1abc142854108351ede0a581148f5f1eec69d870e8f5b014405680af18ad1e662ad8e288f070c5472a47778e9625823bac41f08851dbe2ab84cb0ae91d8626d8c368ebf11447f94757862a01ea3a1c7430c111d3e69a907e8e37035c38d474d8df6205a3a1cd710c251bee37d874310491d160b4816718111d0e15388088e371ef45c8470f853641fa37dc29d0536205230bc18f0c2d1bce4b380d710390d66244835909091bae40d80d712c91ba6531850314b11b8e4a1850312951b664ce850313491b4610d8217180d1b1608d887e8d7f2b7c13446bb907a27ac7cf8a568d5b27bc51e883e8d4f1f0c3e846858a92153c708467f879e109c1f8467d854e167230ac12b0c2912b62ae84ac88830fe4220400b8436002a06fc0a301bd19ee05187748ce3157c7d5465789a2405a32ac5890d590a8e04882a287870e5c5cd40b5816a0f0a319c0b51ca518be2d28a9c8c5b1174820462587c64182311c11b20b518762c48eb08c3316247e246178a062b820f8c50303e10a8e15b82a28c2b026c6f94613826642322edc0450272176a307c09d1b4d17e61a387828bd708bc0dd444782ae111a2f4c64504e1135e21284d68bb306a424f45d388ca13822d8c5651bc50a361468f9104c114ce35f8e388a2f15ac7b787b91c2630da27ac2a704b62e5a26bc15700cd12e60d48c1e896713747e643df81ae0f7a258ca350212212a1e1c3a9078512be0df8612895b1144286849c8957146c738447989fe13e4116c22d0a5911de02c86248083010418d426384c635a222fc1df030510de603827f181d0a5e14b85aa885b3504138442b8ab636aa205c2b5052e3f621e0c18f06590eee3668ff286fb0e441dd4355805e0c24338806a865b1b8c2c986c90c7e0cb2198c50703221b1431b832da17e11da171c4490a660b263a184fa855f12ac5c942ab862a122a150c4c30aae363214bc2db05b23b7c2d44077873601da121cd69066d0906010802513be0c6a11fc39d08760f8c19586a7081508d66cb85aa843b0a6c153898883d7389c6b08e1683cb05b42f481d0836f031408941b589fe0e0c10341b3831e065413541b1805e026c08e85eb021906be1458f10833f008400a819e834707741034195952a11e20bec063075a3b720bcc423141105064ff8425144904de520842314bd03960a58fee819f0bac34240cd95363a5a064c27307ca1b6a063c1510869020e0ee84fe80f302840a0407785ce3b5a027c5250a5a0ebc27f40139afe0012007c0870369002e13681ac801310f4216400786823432002c013091a0024002808314ed00160048013091a001c53f800f151601dc544801f000a002c0278a830752339404b8a7d046208b4119834714e629d453d85b103862a146f6860e809f0024009848d000e29fc0078a8b00ee2a2400f800b07220d2c0638231012e0ebc0678a810d1a0bac3ec400980ee2a2404380ad14ee013c5398009038a1b62004c013001e2a2c0278a73096212bc0058009019229aa004c04f14e601dc54480ad14ee02bc541800714fe0d2c1c8809900261234024813714de0014096807911fe1a3434886890cee16ec19680d106621bac00482eb14fa29ec3618a81007a386c80e40798026) (q (ReplayFast.packedGroup 6 0x6d210ecf53043a0c9c3ca4cc98dfe39ac1014cc187be201265dc9f313aa0c9c4d84ca99faa252a610c4c11e32119a542cca91842232420289ea9427146c82a49459f7612d239ecd8702d9148e1d483a70b5912fe22b856d0a36251425f451f913a225474288a486270c4c619401185d600441e144b58a42147c04b44ab8ada146c53c85a9142637ea19ac56d0e7a16a425a8151066905fe0bf8a84856f0adc29142b98ada146c2558a790b520eb415c8430928b415475184db20ea25120c6c18d0d8d284e1d684aa93db284c4f647c38f8601ea613c1570a65268e0dc8c9f1345067e0cf8c26996f130472a846685470a8c76c4c21984228e249fca610a06295a48bc4ff09f2148476c42f385e63c02174cf8305d111e61da84789193308428388c88aaf155c2ad89168f0f2314283899c8ea324fc3a8878699671c5c7704caf853a0a7c47a4cad9d160b1e1478753058d10ce759843309f132a665488e49843141c46d49e5812a3e3a4ccc9fd1ec627da4bcc491091e308249fc97913320a6c49f45e9810e0224296459b8ac2166c2f4871292a716244f24141828232b21a3c347195e32ec65b834919650d1e4a98347196a0d2c6584cbb869e0d146604a2fa16227ea1bdc37b09fd05060a08a2f0842286a656c141148932a62838a56994f0dec71d4ca396d6317c1368c16993f41d4157905497332e644e34c5798ae12442498c7c98af304c2478c1e988b006419d4c279e1a309a61ac04f09f530ae0589020984f13ec27e80631b8d308e2d0856e9813318c5b7826d18352fc66d18d5905b12fae71e8edb0b4d2f3e26c864e97333da44e64b6d878e288a466c2270a51187e63e8c1f0926324a0e5c61f039522be228850d1f5e0f8c24d46c5a0461b146ce48838a1a251a0b7c16f10bf204448d8e9d12511f9685287e490072de46d445d99006035c46645bf8fde035c446416f82de156c23382551eda38a2200c9b30fdd0f7629e83dc840f018402e820687a742d404b416f82de217c2ad84670aea1bbc31b825511ae1eec0c283d305d24114203882887a7156c2ba86ed0dea1b3c2c58f7f062a122422485bd07a6275444189f307c21762174c9d5080226c20b7c85f1732119c46b855b0aea1bbc31b87bb0062061437686410bfa162c2b8827b115e16fc14c829b0de605bc2098c3306260c647f289bf1d8a41d45b6826d183105be2ad825504ea3dfc18a82ab06de1eec2328489179e31b42a584490a8a3a546a880bd05d23064187816f1d5619a42d781230e4d2f3e2448c6d08920f5474a4b9b8dfe39ac1044b97879e3a7a42fc46710be2e5c43d485f90be03f25ccc4670ab615d43778637104641144c54b978b16140c21549b3831e3e922dfc55b1f4a16fc0df89b2970f08ec4694ae1840e3e34104485f8a06162c2ad8e8883570f1c7ba411188a2143c0d5401b80360442052c0a510bd19fe2af867e848300741204009872600224dac14914ed116622c8ae085130a244da40c98abe0322257c20f095d1d8e1c7876296cf162474c461d8a061872501c04514052d7602e90c0821704d408546198a0e186228bc4d90a2d090600b82409533028454c4009826200224dfcfe3137d183e2ad8d4c8487151c12142bd80aa183a15dc2bd05762e1a4f3c87309a225ea07ec0fd13d51cb682c889488cf119c4f38b6711f6035c4448cca88cf243c7bf8b5d0e5a1344458888f0b16113423388948e5b27ac41e80d7208a18f434d872d1421119e1fd83c708cd2e3e690883296f324ec202891a96eb2104261883c96cf1fc4265884091f723ec4344b5d92862836268886893b309545ae48fb8996251a3a3c9670e8e0a7447d49d184aa23d2492d04512751f4e4ec8405141904460118015137e3f940ea8111012d1e563ca87d290f73e8c4e845598aae15620a0c14108463d7a43cc8790986134443d49179272101448b4335866a10c22acc5590ab62492487c90f09912d7606b8fac92c327cc5208fa110811d3e2b8874e921f258422a890f1362258422a84c1121e1154242818512163e0c5b4490f898212140c284d5121e2da44344b4b83162da2579c9c70a0a231a577c6350c82349207ecf9f107903de07b80fd05b52ba60488fda95c30c4c24149e7911e132c4f949e18b12162c531490f880e223a126c2db01620932457c8af111d215e66b8856915f22947d087f08993132444284cb1385132626a84c9115d220e441890e911327844f383ff1111278620283fb140e132c449488993c2132c44449e793a6132c44347b986b621843dc49d993ce0ffc4ec4adf8112024c0b14a9b81ae2bba43cc99b099621e24a8d03d0e21243e44383ff111100fe100803f040923e60a880968eef366c7618dbe8d7f0f1c06b86bf07b51d3e308890b08d61ddc377863713820954132818f11090a16153902f0846042414287108dbb0f3c3a74649854e0424324846f0dbd192608486490c961b723bbc5751b42156c487474b9536270210ec74b11f21d2c10e89508e971ddc14d874b121d12fe25f8e708a670ffc2994abda13e16a22a7c5ab194e16a2121c54b0a9e090a552c2b51fb23fa42d4446b936211ac53d89c1105226f406b8aa515362a7453f89bb13860f246ea890a954b035c53d87010d363af44db4533884214ca54ec503138d2a6e28388c6897f343425f4a8b831e) (ReplayFast.packedGroup 6 0x3c8425c8884836b115c0da807a8f5f130c4e68561130e0a7c7da87c5059e0614285865f0c6e29f43ee907917311e4e0d489c28f231584138901b0db51b1628587dd173110a621489b68a2f06a444244298a2e270c26189cd1216158412a87930f2209e444289870352405414f842d0c86170c32287d50c6e193438b8661118e3b847958fc7059e142c2898511173210a411e87dd1c3e1b144af451789b230dc2b584d90afe115473e851705de1ebc7e844c38fb6257c2b484c3130e09e420544c3921611ac3fa88c70986130426c89c3110a071e0d481c6898722146c183f50fea231c4d8890b08d629ec7e5863d0c7e26dc34d8593078e0f642618af28feb431c3ed895f08d626c448582550ad2130426c89c3110a1fd482288288feb15940d4863b0c6a1b3c3208271053216a4697850b0ebe271a3f2cd2f1579071e7e5823b038d1f6e4de89b713622a1c82844618d2e18dc23086d68b630a9c2d847d3973612223dcc4550ad63dbc26c90771cfa15fc25b87af9aae02541ab475d87c60fb45c64755863226723a7c0ab19f11cd6332863f0ca61b122e9cc2907ca2d52257c5cb0cda19dc17280d1061612342e941ad82ce06fc257820f03591ca60b384af037e42e22f8c84f0be2062c461422184423c52387c7b90a011c0e51689350352227a0e9c4570fba0774590837b137e09841198ea50ea6074c66f8e4c8aab1bbc37686af19c2155236fc4a91db50df61a1837c8d8f179433983ed073a1d5477e464988221bfa307c7db111516fe42d885c8a6f22545c3898e8a6302546f2452b8352200228fd0751e42080a281c2251a6d13f62f58b931a6d116e609839d18350c66455823b11b9065e0cb807b15c101c600b8199063201c403d9030832f116c0cb848889a31bfc1c544cf88ae30d2261c3031ca912c642380d713f10aee28382ba88f3063c7c9442b936e2734789882888471624381433592a219c215dc58903220aea18dc03d06350b1e23c84f885771b5439a86c684eb0ec41d985ac834b00947ab418d8a0e06320d1cca109323092066c1a308ca03340d2816f0ae209d415d8a7f211d0aee16380cd02de068c13a84c105760c7685790750c590aee26188e1066a28aa13ac1a308ca03340d284d1098605bc80882bb058e095418e80a9030a3e9431a864104ea34a40f48255053e3ed43828d3d1ff618e4096850b04260e84050904d0f9e362218ec31d11ce28d419ac58d1f910c76232861915290aee0d18465019a21b20d2c2c70ab6068c26080cd02de0aec19a90af0c5a429c0e681a5063a108c21584b1195634b481f44b192e225b4613897688572074419883907fe14aa211c98f1322247c4cb83cf07fe3a6a19ac4c30ae2119443c8b7512fe28ac08487af01ae28ba15dc2c70346033415d833512e6108c14d842b09621c3c36f865308de164a215c4d10c922272211c46513cd0cd64ad89a90c922642163ca0d03450aee84581a3819a05bc21185310346235c0c2806f0ab615d43778637215633320d1c0cd2156108c0b782c710220cd429b818500de22ec2c68cd1085501be0ee81a300e201bc1bd805d04c226fc3a982bb096a0de427e442ba15622e219ac0cd215620440b788bf14fe251c7cc86ef0c6e1a5c230891a858f1d7440889d1056238a2054c1dd1e16068c1bd805d00e209844df89e501510ac606b891a850b112c74f41d383ba0b1a066c75d0856119c26784c108ca1d3c06683350a05033621584d108ce074c00f850308ba03340ee88531d9a0ac414981070a3d033626880cd16f21f4c3f88285113903364b985771d121bbc236846f0d2e33dc0668cf08a07130c4b041d38856074c23284c108ce133c2358571211e0cd628d845d0669074e21584d10a06074c3fa4503885613442c4850311922de436a8d2b1995074e0e98a4c8a073a5c79a86ef0a0e18dc66688be885716fc281858b0856140c2c585710fca36a22dfc60f0e5216fa200c401101d16fe4a5855b11ae34440c785be8e53108c32b853190321ca4298855b10051ca640c85750dde1b5c2c6858f0e52258c7d0896e90331d742ba89450dde1bcc31b8d9b031e11cc6658d028e53163440c4423884629344fe8fa11095195e15a8d2e8c1f42ac45f8ff511ad17664a585d90c1d108e21185031e89108e2118da10dde18dc4a589b3116115565d78d230e5111d60ee8e8d10a63b3415844238846368437786370aaa16247a288d704aa26cc23486e5113a0f3c44a42858cae0a14439442388ea36843768ce10dde1abc2aa8933102224ec5d784230a1634fc14c903b1252411c47a44759b421bbc2c48475117d14760ee904d0a3a0b1a4e8c25713a1117e12f845e88c7338432080c888c3035c135847316b1117e231845e82231594088437b88c20dea324c58d0c911d8e17387628f730da43dc48f3826623ca146c05f051906c609581b0815302a45ae4d2f83ba2e547cb465792ee195c4524d29a012296254ad01311b911ee54a847a9a4f3a1c75745c1880e1702036c09f00d9348e285904892cb163c2c589649a07246c5bc8f03126512fe64f84be99ef28d478389fc99e325c478389668a6b035c29a8f390ae5334606b8cd099af035c8009044999b233c82288049997223c82287f0928b38a4688825711e905860af8161128920662c78818897f12fc27241b583ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6c677890b70bcd051e1b9837f07020d746088ab50b9617342e48055013635c430581b1173a26340a341b180122c0c1fa83b7017618540d88ea10c260bc20a3c147029612920a3cc130092002458180011836116c09882a90baa27741058b53028e35d21d1c0091606046c05d8c191c2e0ef21aec00916060e047728ab4845700046ba83a300122c0c2fa8dd90456302c6f58225086d08ae09580011aea0efc60f80a10656056c607822b09ee30642d38c1305ee0d7468d8ed108ba39822d3c12b00ae01241cf807889ef0e8c21d843118350efe113823318160cac60743bd86fe30421c1c15500120fd4082434b931a304a195c0a11bf10bf605c8efc85530f8c1f682f1183105267628b9c821f1d0c30a40e18002186a020c38300820ee206fc35b1c690316608800106ca1ce2004c3bf00120d7c60980fb183203a45a983e706da33742c38a20801303ec60c8c17077a0022061c35b182500260798009182203ec60c8c17077e0d045db80a306b603a46098b5307ce0e4406f812d0416030c30286891ae623fc1658f151815030e33985e506560034070400981f6306460b83bf0682030c60d80f3176e0d2c09880a3072610e41f2810f001203145ce874d1cae17ba062c0c502260ee40a4868d1406303c6b882a901c5043e051810e81870bf427b80c316a513de27b8b9d018a3cb227bc4f7182e03ec60c843f0c2a2ad408380a31ae60efc1a0860d0d1a19ec1dc8c13072a0e3c1b18c1f182a34248398cdd0b4e12cc49e460d89ee305c07d8c19087e185455a8107014635cc1df86771ae2417c6b78c1307620d8c2d380c71a0220fa2d3cc1d0606303c14d82cd181601cc6bf8be509160a4c238897489ef305c1df80fb183210fc05183411c5e1832251c25515de1eea1dfc001133d0ef621f82fc86af10fc21c8bb71a3e306a17ec0f3176d047604f875b00d5043e35b868f077d01061c78c148003021405380ab156a2edc0008121021d00060538ab5015e305c0008c11023a30640558bb7087e010404c8f311c5e1742000c0010e62304a000c0af182e0e440558bb7014e2ad408e8c19008219ec346868b0cee17247728b0305fa000419583e7069703a45a942fd814e2ad405582fd176d04760578c170132047460980a7156a02ac5db834b182200bc1be868b0b920bf21a5c3670082034a17ec099010a3b94087806a823b01041b080d2808302bc60b80890682010460c834f069230446da8c12821f04745814041815e305c0448041021e30741a882fc821f01041a086df021e307a17ec35718210a260908d651de1043e0578c17072a01041a080991a1a305402d8101015a029c0788bb718162ad45a9810f042601140968d8080830d040578c170132304c05680a7015601241c883430696302c55a8bb71822307402a810f0b92010460f821305f901060568c0b009202bc60b839101562edc0538ab500aa043c2e38a99181e199c2e4804118360a2460a82eb06ee13a43174289815a302c0558bb7014e2ad402a8a99181e02641448c07041a0bf62ea812d05e303c45a9404181562edc0988040851313dc14482fd09461e7a087cee501f62c0a020c0a7156a01540558bb7015a302c0578c170722012404c83bd182a0bc407d80f116062d4c09080b90082172c2e385cd1ae22a643058efd181e05640878c1a8083010477b848117c90ef60578c170722012417580a7156a02bc60b805501562edc0568c0b013214745f28e910b8e17443338a990d260ddc60784e90c5e306c21e83bc8a3b1204021411d823a06dc5ce45178516301a020c0411dca2c0a27ac5690b4e393c2d444c387f22d02008c04900b600421bdc2610d090a3674681dd20762a0c5ca837b0a920a4c76683af206633d414644b98c7e26ca1eec69b07b91256679807a88eb204c06b891c889b183c4f7406d990a367c63f806d159110ae08e8ac8885337847aa43138ae20c4a069c0d31051096e2c98cd91b55034e06989cb1362035c1748f7c81bb115c59081dd1d1e020c65389bf04c238b423a851c81a7130c4de80dd01a6096c3a58a7b105226c44de89bb0792100c54d425b89862734485888504aa0a9c4af856101a6270453d89b30c6a096c0ee89c7089a16f44d883c91375096e414888501a627040c78a7b04b62a7440b89b084b7130c4e6890b054e257c14c8293020e0a3c2a6888501a627044d986351a62020c1b989bb083a26c206ec42b1361034e4db84290986273448584b912be0a9c12d80d3092a2f3c4e140d38972257c28b898709860b044e6890b054e096c2148c6108c618d432e87bb10fe034c0aa810501ba13d44de45178986273448584b912be0a9c12d8429179e26dc4e184951d6a161c2a288850b62190c31b8fa519c606143e988c6892b130c4e6856107ea26c44de83c7084a16743c88b670e2612547a844b9921610a425c8bcf046e1afc4c389c30a2e26dc26189cd084a26f228bc4c3139a0a7c12a85168d7f095421484c3139a0b645e789b7053226f44e184250a2f145c3c844b9921609544db84b9030a20a44d889bd08061afa25cc90b0972231c2148bcf138622140c581a917da3c845f244b98852242c3d78bcf1386130c25c8bf1110a1b140d487931816149467a845710a51e4e48584290f721e4c60f44b9921610a4261907913861b140da8525189e) (q (ReplayFast.packedGroup 6 0x172c2108d711de20bc203bc00d182a339460880091606000c1cc80a505ce3b948028374800f30640048b03001a30540018ce5182201dc5ce8ec5000d01de05d811b082a385c754862280cb0aa4001404180be000410580970752307c10f82190a2e303a001cc1b0196003460a8003072e304c1c78c1706be001c0a790931c55001e00481550209000e0658c1b0006001c0868c16800f03140208c1f019630640018341068a0d4c60986df1839000e0208c1f00ca303c0658c1b02aa0024000807d0006001c36880771029000e0658c19183600245818045000601245a98c1301be30441eb80d880fb306c06581550012028c04d80a1182e2ad4605805d00ea01de0a78104800f306c0208c1f076a0194607812f019630640068c1500b6002458180010bae1754361866d0b9218140038ab500ba00dc03b811b173a052c04b822718160b340ae843f00a2305c6768365182640d46084077825e003460a805b0d8618142eb866d0656389c6058c17016a0d9403e8c10800f04bc0048b030242001c73a832b02b207a460582cb0c65010603b8c1100822ad46728006808301dc60880cb18360104086812a808301dc6088065181e087c0658c191836037c6098049008204ae1c38c168083003460a805b014610fc8508693008101de0658c1900122c0c1eb8077008a000c5a98b5b156a04ac06cc00d182a0b9c0048b0300660c2433785e301b2046c0a44077801a305402d8065181e04bc10f8009160601dc0958ab5013642dc2ea412b86821bfa03bc0cb1832019460780770146026c60b80a587122ad203ec00d182a0b9c0048b0307ae00cc1844077801a305402d812f043e0b9c0048b0307ae00cc2eb866d061101960048b030196306403e8c1107ae306c0008065183e34247258ab500be2d6c05d8b9c80cb0024581807d182200cc60d8151000201941d38ed3180e032c0aa821900ee380402f805d173a0b5c55a8719186101de0068c15180e13c46088c0b014a35dc5f28ecb0c561a1c03b40a5980e08640068c1509e230646088c1d06a60294609835f01a502962fc848f1f6501f66728065800e2ad40658c19182e10fc0518c1b00122c0c08680a518260194608807d206901960658c19182e000460d8007156a01747258c1f021a028c21f80a51826003460a82eb00ca30741b480d080cb3b2433b8064814b000402e8e4b183e05440068c15076204ac04b8ed3041608946038c0b014a1a443b186b918221454177835b1c8d043660c8341069e0d246088e351825032e60d80cb021a034600380d0825700340008d0902a23b4c38e410d9836032c0008cfe800f00245818121000d034637f8ab481970d9c1b5814706de304460b80a30682304c60e80cb173a052c1be868d0cee03447f48c568197007c0068c15182e028c0048b0300660bac1cb804900b6000453480bb0236001c55a810d01961c241158c0b183e2f941138e4b1ba611c460786690f5631742d784e9180e05940fe81e2821b046c09580bb00660bac024805b0d1a1a2c33b866d0b6a17cc82e80d106160964227810d079e158c2368cea8457003460a800101961c246058c1f044e36ba0a3c3610002051c793800d0716192420941478762376a006c385156a08ac5db8009160604840038147001908ae080800c81cb04045db400d801a0e1455a407d8cda0196346867a801b01945db800d183601f40728b9c80fb01945db800d183600245818121000e30641c1814f00fa17841d1407d8c1208aa032c06505ee33bc03283ab183200245818c17000e047c5ce80eb16a601f46838c1a80fb027c1c983e506b9019660c8c1300fa30441bf8c170692019203ecc13183201f40758b5300122c0c1a2811d00ca02ce0598c1a80fb30641a0806506fe0db46088c1d00fa056e0758b5280fb304c172800916060f5c024802b00aa000405c83e7023a306c0a2815b0f620cbc03e8c5713ba16dc40a85e70bde0964603866b0d5605a418682a10819056e1eb802b157619d208ed0631a2e1892032cc131832305c04f80eb16a6146460d843907221b1c6e7400d80122c0c60c809b0262048421d800702b60dfc3048c110cee18941a5400780122c0c00380b916a602ec0a44007801a000430d8c1718260e440328c1906a2001c0048b0300560472003c349000e304a1a8c065001a305c04f8009160600ac000806b0b96178406c835106821ce21a8c00d00122c0c0158c171832305404f806b0ba21a4c1c7800107720fdc57b861b182501961fa800d0606305c0048b0314d204045db80f116a60194609839106a230541aa812d1c890d560318c17013e10f460d83ad01ca2e740228009160600ac000806b1862042c10588f9181d0d461c88045013e00ac02a82eb00d62d6c2e585c71ae216d43338ef104b20ddc1f583ef08a61bda032c00d02022edc0788b53025a305c0048b031e4e306c21e8e44801b305c0048b03005629a46088f310b96171c2f08d710cce00341a08343069e0d446098c19183a0d5436f8d0d01b2307c60a83d51bfe13bc276810101e22edc5a986e11ffa3bc2006cc1718220024581802b00ca003460c838118260d84686838a86ab002458180b905e1003679885cb0bc2027c1eb8e17001a0d521c0c391068604721aec05500122c0c00080b9027618c44ee820b0bce26242e48ee5176d) (ReplayFast.packedGroup 6 0x1c542ce829905b203dc39780d700262c3a1a5c05700aa073c35a860306961e5c092872a8697014c13c80970822073c35a8653050e0d2c7ef86af0d7a0fd402b83510f4e349c7ff435188420f3c04b8411039e1ad430186b10d461a641fa805700b60154699812506060d443e78d490e450d4673e80d31f621cda1a5c1cf0d621a8c34c877b0efa1de41e484211f62130c3c08bcf0f9d073e02b805b083a33543cb406389321ca2030c06100c6023404781ce86672904198c1a912750cbe6e682088657009c13090a8831b112c263818c812f09e404b4311879e2a2a187c1bb012a4192186d0751e420802185c58d172d0c2623d8fa685e3011c840425b837a3cbc2f5828e814b37840524097812e33f412d82a902b90bbe1fc80d284b7246c4948d01129e096c760893a85933a3c47a42bb997e333c24c8c2c856f0b640fd828e812f33f45208d010b0e33f412d809709be297c15b8a19084a0ff458d8c891c16267a15bcd010b0e33f412d82b7012e137c52f85830a8a152448489b705920a6415382bb12b90b2675d89ae85770a3c16c82db0162050c24440978b06096c67e85871a020b240f4819d05762524528809704aa141c5328d388577162415d8939146e09542838d38857707a40ce84c10576283c45484250316342c5fd42c982ba33f44a3825b0b0e13042c185530a8a152467e8d0105de063c25e8f8b0e2218ec31a86c90c9630e41788a4511b228fc1848977054e38c40e682c88613214c7478e1d1d190bc617785870982063c12d8f8b0c761b2461c863d0d3612f43888cfd1a020bc475e89f505de063c2c384c104b612f43888f8b0c7a1a6c31d86c918720bc475e8cfd0b3a19f414c88cb0b0e13040c78c390b0633f452d85491d1a25fa178c5830a9233f46808a1b11a2285c17881410db50bc614c82a71d1a25aa177ccfd149d0ade15b858685d7286c4a489f5138a0f1c1fc8f7a85c3210c06b89f481b3036441b425b84b633f47b88cfd04b627ca15bce6b0e9e0b8212dccfd0542096c159c001055b06a40ae42a983520004150c5eb1e420b6212dc91b01ae204212cc4c501a5090e14e88f48457119c12d4219844e140a10bcb5709322e020fec23b11b507e612a8ffb053e1f240df879083eb366c4bb41e39eca28fa0f0c4590349075e12a87070f75072e2b58b848367112c4d9818f098e2aba0d7c0d702d7063c13581b307ba18f20b1c0dd0cae074a0aec7f1111e035c44a88a51d7a1a7431f87bb10d1056e097832a82a301841bd414f8e1e1d820a4cf1d0a3d051e2ae88ae82670da45cd412b86d23322094c1f303ea049a086c8a71279039628d90af14fe075c27a40098a3615b4791800881c30c4428040df91e222da06cc0d713c5034658c857d1669032e0c7823b0662072a062c3ed0511030e80f8484816b2eac2158bca816731cc5fd40a585660b72051c8bd109a0644431409790b222b40c588de80fb149c42881570be101de22e8a8880cb157c21283c707ee16240fc8a7508461c044a985c5025e028c3528395043e1db41f940098a360adc53c856d0011017e2b887c280830f242aa400d83520002004c45514261c6c8518ce903c23b641ac8242800f00046428c7f159230fc5d58b71071e027c10a88f280070004833861e8003001c07080031832000460b8007001a30540048b03182200cc173834f07ae0c24334866f0cce1aa46ff84e900820d8c60e846706ae103a020c00d00021342001c00301c900060018bb7020233940018bb702b63064608800706be00047048be500122c0c05c8045001a3054173803300062edc02d805f0b66179c020405f801a3054173800916060f5c019805f03120c3a02fc0091606000c5db86690bca010683180b2800f000c5db80eb1826000c5db8b53000e0f9c0808c18800f2d4c0068c151826019482e80070bce1a041e1805f183610545ce8003176e04fc09d8009160602e40068c15072e016c08a8101183204741a4834d1822305c60e8e6b070e010460587bd1569017e609800d182a0bac1cb8b5300ca0ccc00385e70d020ddc27485ed0cb212340018bb70002051402f8815180e01dc03e8c0f012e2e7408987b7002a008c4df4097842e0b2c246813304fe0ab42ca852480fb0ed42d2852e80bf304c0068c1505d60e5c5a980650666001c2f3868106ee11441e185ed0cb241741a08009160602e4024805b000229a460f871d0a1e125c276850d1c122f9401885b302d6017c20b8b9c80ef000c5db81450002058a02fc049001a305402d8009160602e417580310b6605940018bb7028a0e5c340837709d2000402f8c0f0272058c16582ad04fa045202fc28b1229001e0068c1518262d4c032905d06820bac1cb8009160602e4024805b0002277477e8613216604a460d8b9d181e38245f28031000e0ddc34185b502d229dc60340078002017c725800d09d2001a032c009160602e40068c1505d60e5c00086750cf21a0468a83771dfa184c85984e918362e74607805f1c96001e38e81af1b320a2c2d1817e8007000c00380d08007000c0038c17087a028c0068c1507320024581834100ca304c03b8c1100660b9c1dc868d06c219b482b8c1880ef030c032c341001a30541758003000e305c21e80a307320ee434680650cee29ba003c007000604c40048b0300ee0e2455a8ee51c8a))) (q (ReplayFast.packedGroup 6 0x4c2db428d80261db2143c01313ad0196009806484ff004c7dc42698026176a03cc01300f109360098d668493004c3da423f80263c1211cc0131741088e009876a8417004c2dc41ef802618c20f6c0130b5d079e00985dc8103004c04041b7802617520bec0130d85057e00985b482ab004c6c440c7876a1694063415398d612045fb414581ae106c134413f845e088c16f413d91de26a2092c4df062a120c2a285848247141c196411f8a0e06445578fa4821b06bc0ae40a58a9e0292062ca011266276c5138f4d01ae20d205ac569203101b615a8a7f051901ae06b81d680d3104404b404b9d663a8a00ac6ff159200540428089015e02b40558c85189a0314025806b01f603a40348bcb16e2322c21f8ac900da06dc05a406d825a39b40178db518e101ae00a804b018a02ac5e580ad189a02bc37f8ac9163e01ac4be8e750b9a182c0ad8c6500da2dc4082812d021a0b2c8078b43082501b65648b1f1cea17343058c8501e2322c21f8e270262323c71a8d0d18e20d3c03640c598f600540578c85018a322c08ec34901a503160098015009602bc6428391009202ac5e580ad189a026437f8ac901e203ec5b88b1f025a00a4647806b021a39d416582cd0b8e3194361870b0426324a035cc4d159201a60f481f303da37245fe4039802604b405c8ef10c62179c6b885c90c1201a411c8158805304b421e80c4802b004c37f8ac900a2382439c803917fa31c458f8029191e005463d839d027a172c304806b191603c40808b710fd62f2c4be80b907da026c77b8e7502b218c462681e90596082c124406b85ca0f5c1a2811d047e2dc40758bca802b00a464780510072005439c86ff00d631c458f8c8b07ae2b2408f80eb16e2418c2f385df1daa2eac09f8112823f2c7c6458ac9179604c421d8e4480d700a4647805100722c7c39c8c710032005c37f8ac9020225f419b8d0d19de048c63f8c850f3a2eaa014c6ff00a2005401c806b0051042e1a280d280d72c7c564897d023e05140898baa8053014400c812500520cdc63d402980a200540148f2d175500a600986ff1592014400b873918e200e458f81531796026c1728e0917fa00a405d8155191603c45b8806b0b8e042c7758c650bee00020aac3d716b5054e0808827191504961d883a718f60494642413d8cee35c43128c8b01e20bf45b841258e720164638412380260e3404a8c7115920eac1d983b1074a31fc6478c8505ce027c79885c70cce0ddc2748f1703ce0a2c632813d05e241d40004115865e2152086c6ff01f62b246cf8e43163d03b60c78a548163035c8288ebd11ee3d2c34e407591ae2de2039c9431472284446e83ff1695001e4e88264800715b4150800312760acc5204003821a15b42b482a10002000c03980cd083e16b416d82d901620554091815f096a3374233800709c204940768c8a800f107c2d6856d0246057c12383af00ea15240f782b703f607fc08a8153191603b4003415389020e2a003cda5000d049684784e11b4a24bc2998922821b000c16c841f0b5a089c126407394ba1c0c086842100e5000e2b682a100020b6c0aa82d90ad2154c001812502a605f4381827f10d60a1c44890450fe50a1e2b4886b079e16342a286351d3e114461588b284ff15b42b482a1000205f408682db02aa0b640018553024a054c0d488c10316247423a8275a09e09aa0bec2db02aa0b642b682a10006154c2b4812502a600040ae81a902fa3ef4299891282fb0b6c0aa82d90ada0a8400185530ad204940a9815d066200020a9c5690ada29740be8153114614cc44d417d927214cc49841538ada15a452e8a410a660ffc5a588d4824b0a840928a5d140e3ef44e94125800201cc09288931f7a221a092c1a912423ef448840739256003444b40038ada01cc06681530006049450740038ada28642b4856d0aa615142a48003098213942ba8f4f0dde061415b86371b3623b4006887082a701cc0aa856d02a629ac4968899001a28920a9c073019a05542b6853302a6049451b415382aa01cc29985690ada154c2a2854902a6000c5204153898213947a78185056e25dc66e880880e715a42b68a5d024a000c272824503d202c4091815303de07ec039848102fa26247078d071812318c61e8ba904fe23da0bec3410ad2148c13a828702fa0e2a143cc6f158e31e46418e69005e12ba001c0010ada1514241832504ea000c2cf8286864b341c7038287991e124c63c41258ad215b484784e1024a323c13a8d0683df15a42b68545039f12147a784e482a7091405885450a920a4415b898904ea0494244874f090904962b4856d211e1384647859f0005048e7f181ee81ef3f648128aa481530c9419489b680b715bc25a8c2302a5015603780a88027004c02a877119b61e8c1fd87b280ab1bbc2fe805480af3f2c0ae405580ae01543a081250f45014e0b185248027016c00980530f36278c3c481cf0bf6048a029c05700aa049402985ff0ece34ac822405b80ae016c39787330e4e163420e86b10d6634ac07b870080a7015c02d805500a503de38f8fa50e56061434c83c707ee159c690844908d20c0c244873680b30d0c0694053883a17ec09240138f8e1f7c029805700aa09e41a5879b00263f7c3bf82870ca21804092872e8027025c3cd84110f1e1ea413c805500b21efc21784250882) (q (ReplayFast.packedGroup 6 0x70c0ae421784aa0a7c31c41f58faa057203bcda10dde193454680770505079e0d484a283a70c1c06941cf80da102a03bc50b00ed05be0ab853a82c300840ef825f1f2a058203cc079019a267203cc003019a2964066807902de073c7db8a38839f19843788cdb0cba0a7c396825508c505be066883c80f301e414f816f0ab615d4161870d0dda1be43208665059e084c1d0829f09d21c8409880a10a2a06ae32d86b903ce088c023826e80f3073c066829f091a05bc2ad8571211e05743aa87cb0aea0b0c3868eff03521bd4376851112f636c43678ce10c8207740988079202a09bc1718d710355073e246855b0ae2423c81341ab84ba3bf424f4193814204c40aa4189869e034a0bfc9eb01ae20f20a8c87b13d90436529850d14b1030624682a880c301840b140bd831e157407081a904aa0a7c05e87051f6a0acc21685130a22030411f40bd853e09542ae844b1dc234f438887130e2e064c0c4846f0c6e1b9432286cd0cca126c3dd80bd120a0b4417683eb025a004a059c0b317fd03b639a8cb2814b02944fb846502a211ac076809707ea0c1c08684d30fde2764433410d860e043442240ed88ca11ac18380031492211c4e488b301da3d020a8c00302a229244fb80030962287c7ae827482a301a4052c9f7014a1194001893f014a16442328f3b0db2291c23081570cbe1af41688299143a3cfc1fb8774814b029431f85930b1a0312052c0a501ae1002052c7bb04d6063c4334003800603da03acfdd0fc9000e00180fc80e33e8406b893711423e7451b400382fe000c02f818500e201d44bb8b690456201a03ac17f000601c402f818516d2095c47d8f7680e3017c0c28150800715c422b806d1f7605fc03a8e3b00063c64061848305fe061418182610ab215441e28783135615dc377869707b20294038400389823eec22b800303563d3c0e9818502fe15642ba86ef0c6e01b473f81ce835715c425f407582fe07740d581dd08ae269c22b8f4f030a01b426080751cfe15e43778637039f099412982d880eb115c7a78185098201d20d5c4570ae2017c27282da82ff01b407e80f70a36284c751817f1501065e2b8826511ae18fc4378e7282ff136c18e40fd819a21ec07e416184be277a0a8c8890aae15d4377863703ea10146cd8966829f101c15b414b919e234c74e88048287397c20c89d4820f040c00a40f7800605ba052c4c1134e2202038c8d7123501b603680a5019a27ac036800302de01c405285530aee1bb434f86ef0c6e278c2b689d513e6246c4ed830b1f4a108477981850eae32ea058c3c71421029603680cd00e215a435d807100da033405883c90aa615142bb86ef0d2e0f6c06b80a5102102c62a28a2912663e1c22280a58c6e1a5c1ec8f791f4901b62b489fb014a15a42b68a5d00e2154c525894d144209541e380b100da29842c584510a861a6c7a483da80db15a4510894d0fc205742b68a5d0a92268c006827b1a3a01b40838a3311ca37147ac8fca816315a45108a4b01622122052c0a50ad2295a052c0a50ad222d42b4856d14ba1b2c070ca8b0b2206ca052c569129901c62b4883e8013085c5c5400380060d0c00480e1030a01c40cb86ff05ce0822038c003068600240c2807101ee081c66e80a508ca0d040a78f4f05560c542a58e9306de0d8c6a8817f016e1d141008245157a0b540008c7718da011c1728035050d03861a180e11842050a070c34310c203840a1ccdd0006016a07bc3430572017a070c4c1196e119c316847f06a102961a185450ada02940c2800306a2337402dc1610af1000e1a18009056a016c2a485450ada000c3ff80a503f603fc3e040a58ae2073a02dc34300120ad47f1806d1fb2153c55280f715d2346416e814b0a9a1f941498b2102a2050c070831280130d0c00480a508ce016c0d58f4f068906ae1a184550012016c23381aa84573e8447540a5830a016c004846704550026004805b856a016c0528aa480130d0c16f800900bd0c9629a8b8e85fb101c29a42df8686115c0048351030a15646c58006854702e411f41618dde18dc003405b864a0d0c17e8fbb0ada151402f8917054641541bc852100b62a7c194405b868615b417e805f064a0a8c82a816105fa0d0c192856d00be0a8c82a8de1010a167c2d08e7f022e3eec2b882df01de016a1a8c4c1134e1322194c5a106520d0a192c34305fa15b42a482b51a3a017c73f842902250bf666e84670aa615cc5188e890dde1a5c66e854506860bf40c2848906060c921a5c5ab076a16a21a1c3490ae212ac84783428693119c1a1ccdd019a0cbe41e853513d501ce03988aa835733741978343139e3e7c66e85590ae61bbc31b81ab103614143fc41ab84ae06ac7e985050fdd06ae66e85d90ffa1fec0d58800868b337419785710456061461983030686273c42b8af303163e7c2e087fc868733746d4422b99ba0cbc11543318a0a33347ea432f8b1e162c4b286eb0a710c964e7832507be1414422432982c20b72192ccc1139d08ae11582fd96d232a2179c3e313fd06462268a19032229b2178c42503f1065e09986ff032d0bae39e876885c33f2c7618dc083470b84175419192f2068a091c19102450206097821102b6182c04042e799f61cec24542db8186372216cc4570aa20bcc24a83d0856f10244f142b383f21c141f48a8a8027) (ReplayFast.packedGroup 6 0x18f434d8ebd019901a60608007054203340018069000e022c04b83f51d7a0f1c34a869f0212253c4a382df084a0a9a084d045024503060848007018104a64088123801a2102084c0d7019b001c150891b001a27ca038c0771009001e00184b3179e193c260815d000e278c41c8a3903a606ba003c003000e193c2608bcf096601c40ae80cd1422033e0e9816a819b05747a68275011f063c4a140718006001c0ae864f09822f3c246808b012e0fd44ea89fd13d610940c7847904d612f431a86a10e220314698859d0ce2050c33f821f019d001e001864f09822f3c259808b02ba023c0668589084a001c4f5818f0246233c217807117f5001e0018589011e057404b83f501ae0f1c41e818f0246074c402812901ba07c4285869d108a18fc8268006819b022c4fe80d71095023e41980d713a9023609f81ba8117022c15c82e3039e0234467896704ae05747e986351a62031482389d4811b073c4e880030572035c04b83f504ce18f434d8b910189022e00182b9039e025c1fa81090116023404787a50f0a031406682570289042606280030ad20a5c14c8159039e2744084809707ea2bac5c8415982120ae40e7896702b20312084c00305720b8c0e785690de6035c3d289d5052e031448d82990212108436e42b980062d0c2608833039e20742c782db057220f40ae8bcf0183210406088108573000c41783c7012e0fd40e981f11a42029434a82b910220a1442042e39072000c0e7897713c6025c1fa80d7206e18f434d83db078e282216fc55d0abe286216ec1d31f590b6e034800285b3158412a829f042e070421642d5979e000a048c1bb037202446fe42d396e632441f28c8c8597000453987cd07ca23a2161c42514310aee50c8939084a252215bc42107ee266464842438486240a15ac3f714310ace1f38a188513000c04b82c11ea620345044235846a0a246a18430826f04dc52288a303f224e2158c58d131e264c43b88fd06222652154c15d031e25ea123c15118e903f60488d46819b081c12383d280bf16241e3855f0b7901060d4859a800703f402f80cd0082000c7a642a782a20fc2144c431069610ba0a2c1850289097e12a8561085905d6010825f02ea05cc7ca409f994a0aec3ca409d813e02745894197832e07b60f685c6850f251c0ae84c71285096614382590456218a143c86503ee250213dc94704ef08ac0ae40d38642034a137c32301a5097618f80d2848b0d34069422b899a034a0fbc4d301a5065e18280d282cf0d4c0694151864e034a0a7c3fd01a5052e04d828882671594373412987ee0cd2093c1bf2175004e0228012823316546f4411581ae28ea089c1150232044c13b4119891e1d7208ac2f304ee0f9466341138ba60f942488cc482232f142be8bdc821b0dc41a380d281ab055c06a400380063d2207ec003144103360018a4a80bf000c4fd40418006253200ac10d149d00460d4894e8007004407e84571f76017c00a80cd0eae269c0c284c102c6000c0628fc10dde18dc6cd8977024e01044b340cd802a15c4272801101fa000c78c818502ba034c26a805f002a3f04377863700c2001a040c0a1010101c637f8cfb0229017e00a815d019a017c08884cb107601c44f4411182ba052c0c5805f033a0054066857109c220f44f5832f14ce2a1440b405f8006044400a815d00be062c46b8fc110221bbc31b82b104d5017e008801502ba017c4708805030a1dbc03b8f6081ef238411d89a080e708ec4814015802a03340398015019a00442b8800301ee41342858151104a26e435640f7802a0334001857102a208ac3768ce101ee296402d8d4e81ef005406680031049016e4bd82a7128500560ae8f7f01a613540a785790dde18dc0088015030a3eec02d8163000d016e00a81191efe005473f815d01a613540c28e09010a044c069814f00b60a54129819681bb2e3c41740118692004400a818508ce235c42f40158ec20052008c46701ee3f0437786370252119c008840501b904a648d846701ee3f0437a86cf133205744fb875f13e5049e40f8fa112d1044665b8315121d0376492883881ab0354673812681ab07dc7b985ff0c0234ac331826b02520b4a03ccc6f18d210545d2407781ae233a018c0310476208a018c52b0fed00560698015184201e40188003202215d437782e90d2e01ec1818c2100ee0c9441740779842095431b80031f7614d44fe805f00ee223c4b38fd301ba233a018c91b05fa2042008c0f71fce15cc37a86cf0dde1b4c4f08535108a2044420884b0e7e095446b879908a2044428684ad1eea00c406a849b151a059c1e583c902be36a400886270a0a370c2794079802a034c03c84070ae230cc1818c210af21bbc34b8d2101a6101c29a883280f3057448d8015184215c461980790ab615d43778637186e3f2c09988ce80f303dc00a8c210ae213947f38485089201e42ba86f50d9e0ba412285351089091648c888d13e226647f94079802a01e400a857118661bfc39d820880f3308407b858b1fce15d4377863706621b5a00ac0cd1286005403c415581420552115ce970f19056608484a6802b15c43088571002a040c12240158ae2097411586ff210a005407780ff02b1097607c8611048b139c00a422b81a6101c06689ea82b30b2c56d8b8d167a2f84090809b025a056485b86068447)))) (q (q (ReplayFast.packedGroup 6 0x2a459b842501262c4c00f815d1472063c4cb8fb51275024e0498b388153001c2ca8b3901fa382c127809d9626024e01e815c8107001c04985951672057401e8b1301062cdc6dd85310869024e0018019016a288a041c003003228240348af900fb10ec2088b3480d303fc019403d83860714583886115fd00660198069167201f4597801901de2b943a78af9025a1bfc0028e6b162601240078b07041e147457f81bf0e5202a415e400f800633e4043803d001e06ec26c84ba80fb01a459c801919f202246da4019800600cc0348b3901a22cac0858b2f04a22c1c03e8b13041e1bfc002809d008e15ec00c80ff00a203bc57c808701122b94096809304c60bec17c82f7166602ec59d84a90a52138c0418d0f00f502ee740839b0b8e1bf474881e921222bfa049c00300d22ce40688b2b00a202240858337165d0066001807d162601a459c80d116561bfc002810b165e0944583801900762bfc731872880fb000c0038b2b00d22ce4068810b165e380c00c8531066d01a603e8033165e0914034407d80fa255c595407d8066059c034c1031669007e0018007003e15ac22a8069096e089c78a4069800e36ca00fc003000e0b9c59c801f1e2a36cc056824b0a6208641138225160e40a459d8b25092201a418b801b0f2901a600184830a9a15147f68f6680c7022c417404f811620aa021c08b101500d6003898e8067000c021803509be00cc5fb84111a020574027818f14b1013e0ae803317ee063c001800702ba010c2088d01006a137c26e803317ee013c64380150316267446e81db00c6311c78581bf0552000414e890718bd018e0018043006a137c26e8a4f1e1200344a1404f8006001c0ae80430822340401a84dd00662fdc8368c47037e2e4c0004035990a0574003803317ee07140e08c471b660002019c003008612cc001804320a600cc7628003008600d464284df1e3a00045b581a5033a00cc2088c81007606840b98177009e320c71f8d6b18ea0f9c03182c70a49013e61d800116d607a409d83e500c61494274816d009e189c1198d711946038a031ca19190e13ec03181a91bcd018e4a78883124d00d600380331d8a3c740008223188e41b46dd8531190e402c21a849119460aec64140338006010c2598033190a00d478e800100c6088c62340638006001c02184b3082200cc01a8f1d000216142a48c851a02092c83681fb1b76321c14a82c509221e5462f40358006010c0198c8509662fdc0ae81c5038201a462340338006001c02184df00662fdc01a824b0be2311c7fb8318806b000c0198043096600d461d81bd000205740038bf7037e08846234035800e07a40198bf700862e9c0b4815d00fa000402381bf188e0da41b18f1500c631ac63a8225006a0b9462f815f0c4e074203ec0030066010c259830c809b063c00a4033800e000c02184df1dde3c7c0d2804d004e05c4000804702e630ec0b2819d065607a42088d01174e0da41b18c6b18ea0b94031803302be189c0e882c118bd00ce0018ba70086018c10a81e9082232040178033158a2c640ff80e901e6311c5b58bc701420f9c0f282a5047e317c641839f1a12321a031c0bf01762dac0748b18809b0134021c07d0246018c084804305aa0cf463a8001008e03c407d86ff0202024c5b58b19158a26045e38c47017200ac096820f027e04ac12e80d3047d04fe03180f116d604045e380fb16321bfc562807d007604240008165033607a473c81a702b904ae126826f0025010e0848001008e01f40318043034a0674635833703d231d417280f101f61bfc080803b16d62c645628bc7034202e40198e7502ca07b2084c86100fb01f46238093800e024c125407d8006001c084815d00fa2f3c5fb81c5037e04ac642800101ee0944123410982ba2fdc0c588d3021204ae001815d00fa2f3c5fb8237037e00040de90388213001c0318a09131e0fd4223883280fb2fdc084800700c6040403e8bc682132fdc03181e90126311c37f8ac51302080c07d810116322f1c77b85cf20ea16ec000820f1ab9024e04986ff1589024e0f4800700c603c407d81011e2a36cc5b58b19178e08946518e7880c7000c67e8003000e018c6808229000204ac5fb8109067a0cec04989e50046039c651412b80c60cf4091c0891c11042637f8ac5021202b40d68c468213018c622805080c731d437f8003190209140858d0118d62b1439c8007190a31ac7358c47010e17a42718c8702a612040f98063000206f409584cf01be3fe447140cd804a030613081d9051d02960a88a228117275404580071316278c26b891a8117022c48d4097800609540ab8fa50c7218f414c86c10eea3cfa045c007000609544fe808b1316278c0ab80b50982137c4f5815d05c2185c0c780a50c720a6414d8f3f12ce2e54467408b800e000c4ea89e3029e27f42b4898b02ae246c0ae82e1119e025c4f5808b05320a6c79f85a91fe2259c20f8b950886023435e81850501025e003800313160b844678255031e07dc31c8aa305320a6c0528f3f172a259a046c00320f2233484f81d50401022e00380031316095416886390cc206143229079026627ca003c00304f2001a034cf210001001e0ae80071252001c034893a800f000c04580c1000e025c1fa800d143201a47d489e28117000c003809702020232034c0c100d2) (q (ReplayFast.packedGroup 6 0x62406080a7005a0c6c2408e9301fe003c0c1802f15c62d5409087e8805f04b408781b1020a26d4578402d96f62ca4096814a8053002c00980af014e02b404c8165005a04340f28191005201645c18ad71662011401780b91dca065c5ad402996fe2b4c6588c53008a04b41c88b2d017200ac0908029007232e406980c7049a084c65e402d8016004c01080850006009400b801d04c2030405380ad013202240438165063612042328e9301fe003c22f81830a52076406d809300ee2b5c0168c0081272c546288ac316c2048477289b505ea2e8a03bc39100ee2b745598ab915261264096824880ef00b46028be91602126483d402d83e600b40df880500ee2c22009c0c1014e02b40558165004a004c5ee8bc3155a01645ec831b0902003c2328bb5177a01b60df802c802705940128189023a2f545df8aa9063612042328bb1001e00b40df8bb8801702ac06080ad02ca004c0368189023a2f54007800a80db030405380ad015602640128bdd17862d24556804900b20e44108813917b205f418d84810b8e3a445da40138042005c05580db0182029c0568013015a029c0368059015e0264120800f024d01b656b8b3118aa048416681448027062408e843f025e008400b82a713c6036c0b5801302b6003c594401393c604bc04940038182029c05680af01560264042808702ca0094095809f03da064414087a1055e03bc0368013000604bc093811d087e0a9c4f1809382d6056c5888b05059a09b4049415b825e052c06b90b3157e36f40ad416b951e39145714127824e2b9c5498b8303be2d82093c045024e30345848ab902d630a2093c26d024e2b5c73b8b30824f09b410d812f00b20e44120826904720a3428e8d5f02a21d640938b148007002c0018bc315f62d245de8391042204e405c826d0415002e0c4811d054e2f545df8b451772002c28e81bf1761004e05380af015602640b2801904862f7c5a38bbb15562f6c153890d0172086c01581ef04ba004a121c0a7015a02bc0408ab715b22b04548826d059a05642018092810302bc00c80170242090c1538cbf0f5a09bc0248080854f0bbc0a789e2848702b4057824284a32e245c0810b16f9090e09781b11c8a2e245af8403059a0562036c09f0182009404382810f42021409580af021a01b418d4105820a090c1288bcd023a2f42128c1b11c8a10fc5bb4243964e0474591410595960474567409f810a021c09580c1014e02b405780ab0112009408280f9013e03fc18d8337021a0834121824105de07c2120ccb5165a32c46298bd915a6077e024816b87220484040410d821a32746528059193104360868c9b0216325a04fc10501de030405780ab0112009419c809e821b062408e8c94813f021c0dd80890a5a02140958435048a2034106821d0806027c661843d0005041600b80ab010a008407380db020903060b681ad01120214043802501de0794060810d067214b40dd843502250306060810d82ce05aa060c1ad002e0794012801d018209840578089010e0ce40ef810d04a209020afc15901ae057a152d09b02b9064607c81ec8227064410c81f102262a9a0efc025002e007413081df051d08d6044895480db01b40128021046a0f447eb4245828609142268a08848708340e9821e80d3100c504401f80d2007a003c007048501ce0038072846b001c11a4111800e0ac2001c1110005027e003809e8063001c01840f7800e03da10ec007043904f6003813c824b049400142a1800e14da0e5c1cb0005037e00380de81cb000c00380e4852f001c8054295800e1d52140c00709ea000a13cc0070a61098e00385be84af001c6dd4251800e32b2127c4fd0005015600380548497001c3c34247800e2792122c0070ea108fe5f580028467001c56f4229935a000a113c4870005089600386d88447001c37d4221800e1f9a10fc0070d4d08660038794842b001c78a420f800e17c2106c0070e8d080e003906c83f741e400141f1800e3d4a0f6cd0100050796003900e83ab3fc400141d1800e282a0e7ce7d000507065a18002835b360c00141a79a6e000a0d2cd05000505c6208800282db161c001416b8afe000a0b4c57b0005059e2b5800282bf001c4104159800e262a0a9c0070f15051600388228287001c160413f800e2672095c007057d048e00389a48213001c4d040ff89b2000a079c4dd000503c6003890281c7001c12540d189be000a05fc57d000502ee2c08002816b161400140a98b06000a04ec0071189024e00388fc8107001c4cb407f800e26a203ec00712b501a607c8032807b2f9c7908bee803f000c01e8019003e137c019857b1dde069478f83d11a8900f6003800315fe01a4589815d007a086478a403d9626063c00380030032007c26e906d167600f426f8a51002a3c24583849906c62cba01ec003000e006400f85311b7600f40f484dd09be1654836818f167600542748f09160e0d8c0568f15165e37ac1128499161a2c944cd829f05d501a60ae800315fe006400f84dd006603440df8b0706c60da40de8b2f16562c3410680ff01de2be457280a1172604b41f3807f167500f600380030032007c26f824b16261d540ce8ff715fd007e0018019016a001c00180190106007c59c815d007a01a45898af91b7610d459b807d1499020e0038b390a62027200fc0070106) (ReplayFast.packedGroup 6 0x112c12a8fa7023e18d42488f9a800303bc000402381f20002010c103000100760b48000803702fc000401381ea0002008c08b0ff5003640880f102ba063c00688f52056055c49d400d88ca1b8c40880f10b1207740b0891b007e118449d823702dd002e45f86e300aa23d2004c1511851001609f883d1286284426b8a588003002416a8063000a05740058001066603ec080812901ae2bd40ab80351e9a03c2005c00b00210026004800b0026057400d801d001a0564045804f0e4a20b441881b30b1202f2006c00507ea09540108f4d05ba0032010ca19004208ac0678a14804300d40f38a18803b138c0e0401b82ba010c12c80cf128500660ab81148027002c004801102ba000400284e30382004c12c8106802706a450c80d9034610940fc815e802306ec01781b8801705c4002400982ce00141fa80bb098203cc004815d0016013c0068a111e9a250a006c9371f522812005c0cf00c500260ae8167017603cc0bf800507ea018c0e980d701ba204425c869c800b0084002836d02d9001600c80050041001e7048a9719e639fc01d8003004d001601981250012001c0ae8005033a038c00881ed001a3fdc5fd8bed01fa002c07b81bb1479003614a89430f9204fa004c00501c60c3c004833f19e605741b1909a80130ecc1d881ed048e049400680050022067405980a3041e214414f843918c5001e002819d001a038c21c885117ea00745f640058032004c0f6802904ae09e410180ad052e37ac0028009000e0a3c2a480a8801300841b1816c800f000400881ed000e2d948258c5b05663182002c005005202b413c825703da0a5c00c8203002600040748ec501d6039c16b80230036088c19f904b1081001601480ad004209e412b8deb03da0a5c10a8019040600440168875000a03a40758ec5162e0a4c0b6836d06d231641eb89e3041a2f4a002c02904ae09e410a802d015a37ac0f682970032080c00980091cd6256405a8f2500090026010802903fe089c054802903fe00640f6820304ae0a5c0088279042a00b405980ad1bd615242a2828f09f600240268024805b07b407e402980520824010802d001a0db4019836906c603440148013000200640f68031040200dc01c8f0b085e03140288111026e0b2c504405183da10e415b87cd143100e601981ed085e07b40a1800d0022316400480b3048a10e463c8b6f18960f9c4804037801a00640f6800b0a4a08b402a8233048a10fc21c8bc8806300dc0188021005a0db41b48363005203a407580a9040215142a48ec5001a07b401982070032004c0088385018a0c0421780790072142c292822d00aa1f441238d13051202dc21385991792318c58e8135023607aa01cc1ed085e15142a48ec5001a004427c8051029a0a4401c405183da10bc2a4800d002208840e88039962e0a241eb82b713c500c62a380a8805b00a400982a4805305b401d802106d200a2003c21904c606a40034029801a008406881a102e605dc78f8019002207b41028385018a05d406d811709fe10bc0a180790a4a2c5c1eb8062802f382401d80030341004e00c802900ba07b40dc85eb1e3a0c3c5c98091002e076c066816d004a00c40098bf9005a3182018c02503da2fd462d802d831e087c015c0d10dfd004e012801103da00ac0168bf3031e004c37f402d843207c410e850d07c2034402d80e1129500ae0f68c6700722dca012c01103da0464012402980320522012c26318cd0046015802503da00a40ae8f210002004452f402b801a07b4526814f03da288a012c01903da297c0b6802b005a08bc04a803103da310c62481b902f600940de828f067e024443e81f0806300b41178095037200940bd8231037a07b40ae80df03b60a3c19f8091005e03440188c7d18ce2dcc646803987ce07c2018c015130a1ba43ec402f802e021c028402d837600ae0ae8001035207b44a7402981e60692010c00d054e01a44ea401d87c60a82006c00d0033059c054401381a20052006c1ed001a10bc644400d83da05040098c8b001a0abc00081ed003200440ae4019803205e40624019884e0312006c41f001a31dc53980190bd621d200cc013191607b400c81ed02ba06f464680a90a8a13ec78e8015031e2fe200cc0d10149003620f8013191607b41878019048e21d40ae800d129d00661b1833c802713040b6400f81060a7c49d400b81fa3ada004c1ed18ce0b4c0f840058286044a001c0c1015a02bc0558165004a0014005823500062f7c5ed8bc102162f5c18d8481001e11945d9806d1775000e11a80af000600b40028019001600ac00b8087010a37f413e809902ca02040908009194a1eb45c48629188205cc4da8c03175a0bd477b4009801602bc001802d000a006409082350056030404380851bfa02b404482a70012094409680b91de2052c2f384031c6d00260908025002e00741308021063612040078e9301fe117c0c181b10a5207640048b5716be00c43f6400b804a022419b80af000a029c0558aab000609f40168019004202140128017003a098456c82a71bfa2a4477885e70be6376455080c115aa042c568831b0902003c7498183048626d45664005810a029c0168dfd046a002c01480050026047421f82a7151e42f44f1402d8042005c06d400b805200840558003004a005c00e82610016004c21f82a7023a))) (q (q (ReplayFast.packedGroup 6 0x6452c400782ba001c0a28011000613040e38811000f00440c5808b01ae09ac31d862100061304010823b19a6001a010c0110116062c06b8003098203c412a81a903910046008809c803f0bbc01a4011900a22fc008801f1eb6236a00fc0d7117e236c7a682a0800f062c001801b01c60064039891b128624ec0028403000e08a200cc063003e035c00c8810803f05740c78019127609d4494401982ba112c263818f005a03840d4818f098e09541ea81c8801b00040d4800c801f138c001400d853e3e242cd87130a7e0eea002c0d10007000c002815d004a00340ac801512350036006893b000600140ae8025002a020a006c025000600140ae800d002a0082006c003000a0094494800d00c9000e007801f0006061400c8fa4801f007c0ae8003030a0094007808303fa2bb200fc0250b1203c448d88bf1022035c06a893a800b008c031800303c2061400280f1028a09547d280d70c6a3384320801f039e3dfc181808308063eb200fc0f102a6000c0cc902902ba009400f8109037200040d485b11dc201f414c8fe500a63cf4585400580c6000c0f4815d030a009400288111276000c0c2806301ae09ac00cc6370cbe0062002c5890ac207e412a8d3d1f4a3ed4382821702620e8410986351a56028402281b70daa142427585bd00be0f340f74003800a000c014815d098e11940128287002a0422014c003000a05740fb802782e2072a001c003186e008e00f815d004a250c09f882503f1000e0ae8003004a008c4a18a4f04aa0004020402382ba000c01285891e32008c0ac80f10212048c12a85610266114401486428047008c01380048047009478c815d000a0b640118fcf038a34f2011c025003e00040f1800b82ae2102001c0050006002c09f802303f60422011c2ab04ed002e00180250b12007c232815d002e03c44d98d2b0daa089402a824a8007008c2328025053a0a7c00185070015000e012829f0006003a011c025053e00144a18023004f0aac13d4023804a0a7c61b8942800b009400289e312760574041883901ae128c011833303f628e2002c0050033018c0ae80250042006441982f11021006601280191f6e24a2002c063004a162432f86610cba18dc34b86d70d9a33840028f1903f6122c1818f3701ba21044228147106500160ae801f000a141c4d98b6300150096012801f004e27f45118a711095009e00f8a4c804b007c4a74023853e1eec25186350c6e3384320865f1f123cac48282cf05a200041d082130276028413f81ab0c3a145200bc017195e290a010c063006a03c45388144803f00840d64017827a03c200ac18f1a7a0a7c00082551366063c0fc8635042e3ed41d086410262084c0508d250356070c30b85148007246c03289288003009426080150a1a12342858001000605744a180f10b12063c06588bf001a0cb2001c0d10096252a000c15d0006000401280150a1a123427186ff030a252c03d818b0e76082445f40038002009400a80d1011e0572000c025002a14342858001000603444a5803b033e076c0d040038a1612342868015004a006c2ca8e09002e00ec043800308fa03c44a58c35039a00aa000c0250982005428685110a261654285801f01a20574078894b1286032c45f8031028623d43bb8f4320560a7400080a111e62d3200fc01b091a138c4a58c9f00f633943a7802300021bfc0138499003e2fa2013cafd17622d3c55880b9013604b4105401f891a12640a8811d007a007c5d982a316a1009601280150a1a142c013894b20aa115c78c81cd0302030c015c18503363e14164402782ba00ac2638026805700544a1402782ba00542c4818d117e00341e0402581e20056012802b0a1a16542858033004a09542ae80270c861c441398035002a0fa469f4015804a005401387110aba095432180350896162414286550c6a099401784730da900be2c480c90dee0562016c1951f4900a601c86e4804f0054012855d04aa1624225803e804b009c0d480470056005422582550a22144c2ae8589053e00a4482802f005a197c37283e90049009e015801504aa14442898589006e349401386430c8a18dc7d2846f0da900de00a844b04aa15742c4803704e2190c01fc6e502b200e61e38034806f00ac28685950a1600ce14c8123013a40ec09e402b8c320056015813f00560054286850b02463a8c1b980570c6a34c4320815d026605642cb8e5f018900ae14f801504aa07d200ac2550a1a1444289848d0b2a142c0ae81a900660a7c0fc901504be190c32281310c6e19343308fa5059e06140c3823d038a00ac14a80150f9600e44bd40158a1600c400a402b847a08dc0fc829f04be04c4251841f00e200dc13e81b504b61f5c1008209036e17cc6ec803f051600ac5cf403f8056309201bc595028600dc3eb8983007311dc1414037a0aa115c78c807b039a006c06884331c620004226896c8067165409f8123013a415403081cd027a01f47188d2d026500c6785903b1d1e077414b854d0ea500b6168802d059d00be033802d0f91009612a8035053e1444289855d004a00bc263849104e21d24014402f806a15742898511053e00941568026805b04b40aa40298b86191438b86611a7e0b440c982ce804f112c12a829f0aba097c13887910262190c32386450c6e1b3c33089b3093e0b3c0248154804b) (ReplayFast.packedGroup 4 0xc2608007001e057403181d3035e204400a83091546212c40280e51089001e09f815d000e000c0ac84c101e6074c0d78144800f0424000c01102ba001c00680090026005c0008003003600140d48159091a006412d80610a4a007c6174019835215940ac8145027a01aa00bc013001201fa009c00d0022057400184c1000a0024010814480230064004813e801b03c4004c011102212340ae801100260034425824f0352000c00d800500c620e4201848d047e0024419400d8006130400688108027004400c883c8023000c00d808b01ae0574003848d002200140118025129e1dcc000801700a6004c49d4017929e000400b80ed11e9004e045815708062f8c0098b3e804b008c04580d70aca06a482284a303ae18d43f1801702c6298c4f0845116da3a7a011c00309820014010808b01ae123401282990052008c13340298116150449d815705a2100c3b24025800a000c00e808b01ae00941338d9d04a601d447a40258116035c011c023078e24a2011c63d0d360f6c201893a8043022c06b8565035241140eb863b0c7a0a64367869b034e142c24e84a10a7a335c08583da8023000c260808b01ae05740038019004200444a18565035241140eb863b05320a6c36781a70a161d7c5298d2f12f5008600c80030982057400689428023)) (q (ReplayFast.packedGroup 3 0x27ca004c00502ba293c00a8946800b0014001c009000603fc000800f0012000c07f800114820034004800301fe000408480110c6e197c00582d080230024000800301fe00444f9904510810036008800d0012000c07f801d02ba000414c85ab083e042414d897f002618f436084431081004e00180ff03aa069c00e8fa51f960614470806f01190046004800301fe00044a3400d8012000c07f8001128e002400180ff000200345208009000603fc00081090012000c07f815d00020b0c0fc400f854e2862006c009000603fc0008a5e801300240278943001a0bbc508400d907a013c822863d0d36035c05883da8013) (ReplayFast.packedGroup 1 0x6009c002800100120422002c001000a001c005800d14be05740c78a41128e025c420400d800a293a005ca41056a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23673 : (runProg 6 (evenMask 217) (s23673,get4 s23673 0) p23673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h102 h107 h110 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s23673 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4932 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2250,Z7548,Z2250,Z2250⟩,Z3456⟩,⟨⟨(R u7 Z317 7),(R (R Z5128 u84 84) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1464,Z6895,Z1464,Z1464⟩,⟨Z2602,(R Z7759 u28 28),Z2602,Z2602⟩,Z3663⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5438 u91 91),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1706,Z7091,Z1706,Z1706⟩,(R Z2771 u125 125),Z3874⟩,⟨⟨(R u65 Z856 65),Z5580,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1954 102),Z7273,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R Z3119 u122 122) u128 128),Z4399⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4986 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2402,Z7598,Z2402,Z2402⟩,Z3512⟩,⟨⟨(R u7 Z342 7),(R (R Z5172 u84 84) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1563,Z6927,Z1563,Z1563⟩,⟨Z2638,Z7780,Z2638,Z2638⟩,Z3718⟩,⟨⟨Z663,(R (R (R Z5474 u91 91) u107 107) u112 112),Z663,Z663⟩,⟨Z1767,(R Z7136 u28 28),Z1767,Z1767⟩,Z2866,(R (R Z4064 u78 78) u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5644 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z7333 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3255,(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1206 u56 56),(R (R (R Z5844 u56 56) u112 112) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7678,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3572⟩,⟨⟨(R u1 Z402 1),(R Z5220 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1601 u91 91),Z6987,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2666,Z7825,Z2666,Z2666⟩,Z3762⟩,⟨⟨(R u71 Z736 71),(R Z5494 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,Z7173,Z1818,Z1818⟩,(R u57 Z2947 57),(R (R (R Z4111 u56 56) u78 78) u120 120)⟩,⟨⟨Z974,(R (R Z5695 u56 56) u120 120),Z974,Z974⟩,⟨(R (R Z2056 u38 38) u56 56),Z7439,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,Z3337,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5095 u84 84) u91 91) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5869 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2550 121),(R Z7737 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩,⟨⟨(R Z515 u12 12),(R (R Z5304 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7039,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R Z2714 u84 84) u120 120),Z3830⟩,⟨⟨(R u76 Z801 76),Z5531,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u68 Z1853 68),Z7244,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3031 57),Z4248⟩,⟨⟨Z1070,(R (R Z5769 u106 106) u112 112),Z1070,Z1070⟩,⟨Z2191,Z7484,Z2191,Z2191⟩,Z3415,(R (R Z4724 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4953 u78 78) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2259,Z7574,Z2259,Z2259⟩,Z3471⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1484,Z6899,Z1484,Z1484⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7763 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3689⟩,⟨⟨Z609,(R Z5449 u91 91),Z609,Z609⟩,⟨(R Z1734 u38 38),Z7103,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2795 u38 38) u56 56),Z3878⟩,⟨⟨(R u26 Z873 26),Z5597,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7283,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4431 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4999 u56 56) u78 78) u120 120),Z35,Z35⟩,⟨(R u71 Z1167 71),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2420,Z7614,Z2420,Z2420⟩,Z3524⟩,⟨⟨(R u71 Z363 71),(R Z5178 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1571,Z6939,Z1571,Z1571⟩,⟨Z2645,Z7791,Z2645,Z2645⟩,Z3729⟩,⟨⟨Z705,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z705,Z705⟩,⟨Z1782,Z7145,Z1782,Z1782⟩,(R Z2874 u120 120),(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z926,(R (R Z5651 u56 56) u120 120),Z926,Z926⟩,⟨(R u71 Z2013 71),(R Z7359 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5848 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2507,(R Z7693 u28 28),Z2507,Z2507⟩,Z3579⟩,⟨⟨(R u65 Z427 65),(R (R Z5268 u106 106) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1605 u91 91),(R Z6999 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2674,Z7830,Z2674,Z2674⟩,Z3780⟩,⟨⟨(R u71 Z745 71),(R Z5502 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,Z7198,Z1823,Z1823⟩,(R u121 Z2957 121),(R (R Z4153 u84 84) u107 107)⟩,⟨⟨(R (R Z994 u4 4) u28 28),Z5703,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u57 Z2089 57),(R Z7450 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373,(R Z4672 u112 112)⟩⟩,⟨⟨⟨Z268,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z268,Z268⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6411 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2567,(R Z7742 u28 28),Z2567,Z2567⟩,Z3632⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z5419 u91 91),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u1 Z1668 1),Z7055,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2719,Z3840⟩,⟨⟨(R u1 Z817 1),(R Z5550 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1860 68),(R Z7251 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z3045 121),(R (R Z4340 u91 91) u109 109)⟩,⟨⟨Z1076,(R Z5774 u106 106),Z1076,Z1076⟩,⟨Z2202,Z7497,Z2202,Z2202⟩,Z3425,(R (R (R Z4914 u78 78) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4963 u56 56) u78 78) u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2288 76),(R Z7589 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3491⟩,⟨⟨(R u71 Z330 71),(R (R Z5155 u84 84) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6912,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2620,(R Z7767 u28 28),Z2620,Z2620⟩,Z3694⟩,⟨⟨Z637,(R (R (R Z5464 u91 91) u106 106) u107 107),Z637,Z637⟩,⟨Z1741,Z7121,Z1741,Z1741⟩,Z2842,Z3882⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1984 7),Z7294,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z3181 62),(R (R Z4501 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5020 u78 78) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z5832 u56 56) u109 109) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z7630,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,Z3550⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1581,Z6952,Z1581,Z1581⟩,⟨Z2657,Z7799,Z2657,Z2657⟩,Z3737⟩,⟨⟨(R u7 Z714 7),(R (R Z5483 u91 91) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,Z7154,Z1790,Z1790⟩,(R u57 Z2938 57),(R (R Z4092 u78 78) u109 109)⟩,⟨⟨Z942,(R (R (R Z5669 u56 56) u106 106) u120 120),Z942,Z942⟩,⟨(R u71 Z2021 71),Z7404,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3318,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z5066 u84 84) u112 112),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5856,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2518 57),Z7701,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3595⟩,⟨⟨Z436,(R Z5280 u107 107),Z436,Z436⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7011,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2681,Z7852,Z2681,Z2681⟩,Z3795⟩,⟨⟨(R u71 Z751 71),Z5509,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,Z7210,Z1830,Z1830⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z1044,(R (R Z5755 u106 106) u107 107),Z1044,Z1044⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z7457,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,Z3380,(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5106 u84 84) u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1363 u28 28),Z6887,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2576,(R Z7746 u28 28),Z2576,Z2576⟩,Z3641⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5425 u91 91),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u65 Z1692 65),Z7061,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,Z3860⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1865,(R Z7255 u28 28),Z1865,Z1865⟩,Z3071,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩,⟨⟨Z1083,(R Z5779 u106 106),Z1083,Z1083⟩,⟨Z2210,Z7518,Z2210,Z2210⟩,Z3441,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4971 u78 78) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2316 u46 46),(R Z7593 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3503⟩,⟨⟨Z334,(R (R (R Z5165 u84 84) u109 109) u112 112),Z334,Z334⟩,⟨Z1553,Z6920,Z1553,Z1553⟩,⟨Z2632,Z7772,Z2632,Z2632⟩,Z3710⟩,⟨⟨(R Z651 u109 109),(R (R Z5469 u91 91) u106 106),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u102 Z1757 102),(R Z7132 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2851,(R Z3898 u78 78)⟩,⟨⟨Z909,(R Z5637 u112 112),Z909,Z909⟩,⟨(R u7 Z1992 7),Z7308,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3232 u64 64),(R (R Z4556 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R (R Z5039 u56 56) u78 78) u112 112) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1184,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1184,Z1184⟩,⟨Z2459,(R Z7646 u28 28),Z2459,Z2459⟩,Z3566⟩,⟨⟨(R u1 Z389 1),(R (R Z5212 u91 91) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1589,Z6967,Z1589,Z1589⟩,⟨Z2662,Z7812,Z2662,Z2662⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R (R Z5489 u91 91) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u67 67),Z7165,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z2943 57),(R Z4100 u78 78)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5678 u107 107),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z2052 u38 38),Z7416,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3324,(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5072 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5861 u56 56) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2541 121),(R Z7733 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩,⟨⟨(R Z462 u12 12),(R Z5293 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7027,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2694,Z3821⟩,⟨⟨(R Z779 u12 12),Z5516,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1847,(R Z7228 u28 28),Z1847,Z1847⟩,(R u57 Z3021 57),(R Z4220 u107 107)⟩,⟨⟨Z1054,(R (R Z5760 u106 106) u107 107),Z1054,Z1054⟩,⟨(R (R Z2157 u46 46) u58 58),Z7464,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3386,(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5121 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u76 Z1439 76),(R Z6891 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2584 u58 58),(R Z7751 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3647⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z5431 u91 91),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u65 Z1700 65),Z7077,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2766 u118 118) u125 125),Z3864⟩,⟨⟨(R u65 Z849 65),(R Z5571 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1900 102),Z7262,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4375⟩,⟨⟨Z1095,(R Z5784 u106 106),Z1095,Z1095⟩,⟨Z2244,(R Z7527 u28 28),Z2244,Z2244⟩,Z3449,(R Z4923 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4933 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1125 u118 118),(R (R Z5794 u107 107) u109 109),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2253,Z7557,Z2253,Z2253⟩,Z3458⟩,⟨⟨(R u71 Z318 71),(R (R Z5129 u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1469 u30 30),Z6896,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7760 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3665⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1712,(R Z7097 u28 28),Z1712,Z1712⟩,(R u62 Z2777 62),Z3875⟩,⟨⟨Z859,(R (R Z5581 u56 56) u120 120),Z859,Z859⟩,⟨(R u102 Z1957 102),Z7274,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z3120 u122 122) u128 128),Z4404⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2404,Z7602,Z2404,Z2404⟩,Z3517⟩,⟨⟨(R u7 Z343 7),(R (R Z5173 u84 84) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1564,Z6934,Z1564,Z1564⟩,⟨Z2640,Z7781,Z2640,Z2640⟩,Z3719⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5475 u91 91) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1770,Z7138,Z1770,Z1770⟩,Z2869,(R Z4075 u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5646,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z7349,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3256,(R (R (R Z4579 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5050 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1207 u56 56),(R Z5845 u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7688 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3574⟩,⟨⟨(R u65 Z415 65),Z5241,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1602 u91 91),Z6988,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2668,Z7827,Z2668,Z2668⟩,Z3763⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,Z7185,Z1819,Z1819⟩,(R (R u57 Z2948 57) u58 58),(R (R (R Z4112 u56 56) u78 78) u120 120)⟩,⟨⟨Z977,(R (R Z5699 u56 56) u120 120),Z977,Z977⟩,⟨(R (R Z2081 u112 112) u120 120),Z7440,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3339,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5096 u84 84) u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5870 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 Z2551 121),(R Z7738 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3618⟩,⟨⟨(R Z518 u12 12),(R (R Z5307 u56 56) u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1659,Z7046,Z1659,Z1659⟩,(R (R Z2715 u84 84) u120 120),Z3833⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z5543 u106 106) u109 109),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R u68 Z1854 68),Z7245,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3032 57),Z4252⟩,⟨⟨Z1072,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z1072,Z1072⟩,⟨Z2194,Z7485,Z2194,Z2194⟩,Z3417,(R (R Z4728 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4956 u78 78) u91 91) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R (R Z5800 u107 107) u112 112),Z1129,Z1129⟩,⟨(R Z2264 u12 12),(R Z7578 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3472⟩,⟨⟨(R u71 Z324 71),(R (R Z5152 u84 84) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1487,Z6900,Z1487,Z1487⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7764 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3690⟩,⟨⟨Z620,(R (R (R Z5451 u56 56) u91 91) u120 120),Z620,Z620⟩,⟨(R Z1735 u38 38),Z7106,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2825,Z3879⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5614 u56 56) u106 106) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R u102 Z1973 102) u118 118),Z7286,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5015 u78 78) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2425,Z7615,Z2425,Z2425⟩,Z3525⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1574,Z6941,Z1574,Z1574⟩,⟨Z2646,Z7795,Z2646,Z2646⟩,Z3732⟩,⟨⟨(R u7 Z707 7),(R (R Z5479 u91 91) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,Z7147,Z1787,Z1787⟩,(R Z2875 u120 120),(R (R Z4087 u78 78) u107 107)⟩,⟨⟨Z935,(R (R Z5663 u106 106) u107 107),Z935,Z935⟩,⟨(R u71 Z2016 71),(R Z7360 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4592 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5850 u56 56) u112 112) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2509 57),(R Z7694 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨(R u65 Z428 65),(R Z5272 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z7002,Z1606,Z1606⟩,⟨Z2675,Z7831,Z2675,Z2675⟩,Z3782⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,Z7200,Z1824,Z1824⟩,(R u121 Z2961 121),(R Z4168 u84 84)⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R Z5705 u56 56) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u57 Z2091 57),(R Z7451 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3375,(R (R Z4681 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5100 u84 84) u91 91),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6884,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2570,(R Z7743 u28 28),Z2570,Z2570⟩,Z3633⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z5421 u91 91) u106 106),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u1 Z1672 1),Z7056,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2720,Z3854⟩,⟨⟨(R u1 Z819 1),(R Z5554 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1862 68),(R Z7252 u28 28),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z3046 121),(R Z4348 u91 91)⟩,⟨⟨Z1077,(R (R (R Z5776 u56 56) u106 106) u120 120),Z1077,Z1077⟩,⟨Z2204,Z7500,Z2204,Z2204⟩,Z3427,(R (R Z4915 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4964 u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1139 7),(R Z5805 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),(R Z7590 u28 28),(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,Z3498⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6913,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2623,(R Z7768 u28 28),Z2623,Z2623⟩,Z3696⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z5465 u91 91) u106 106) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u102 Z1744 102),Z7123,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2843,Z3883⟩,⟨⟨(R u26 Z884 26),(R Z5632 u112 112),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1986 7),Z7295,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z4503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5026 u56 56) u78 78) u107 107) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z7631,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,Z3551⟩,⟨⟨(R u71 Z369 71),(R Z5188 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1582,Z6955,Z1582,Z1582⟩,⟨Z2658,Z7801,Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z7158,Z1791,Z1791⟩,(R u57 Z2939 57),(R (R Z4095 u78 78) u112 112)⟩,⟨⟨Z943,(R Z5670 u106 106),Z943,Z943⟩,⟨(R u71 Z2022 71),Z7406,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319,(R (R (R Z4611 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5067 u84 84),Z194,Z194⟩,⟨Z1235,(R (R Z5857 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2525 57),Z7708,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3596⟩,⟨⟨Z440,(R (R (R Z5282 u56 56) u107 107) u120 120),Z440,Z440⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7012,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2682,Z3803⟩,⟨⟨Z754,(R Z5511 u106 106),Z754,Z754⟩,⟨Z1832,(R Z7217 u28 28),Z1832,Z1832⟩,Z3018,(R Z4184 u84 84)⟩,⟨⟨Z1046,(R (R Z5756 u106 106) u107 107),Z1046,Z1046⟩,⟨Z2140,Z7458,Z2140,Z2140⟩,Z3382,Z4704⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1364 u28 28),Z6888,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2579,(R Z7747 u28 28),Z2579,Z2579⟩,Z3642⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z5426 u91 91),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u65 Z1694 65),Z7070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2745,Z3861⟩,⟨⟨(R u65 Z843 65),(R Z5565 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z7256 u28 28),Z1871,Z1871⟩,(R (R Z3092 u58 58) u64 64),(R (R (R Z4360 u56 56) u91 91) u120 120)⟩,⟨⟨Z1088,(R (R (R Z5780 u56 56) u106 106) u120 120),Z1088,Z1088⟩,⟨Z2212,(R Z7522 u28 28),Z2212,Z2212⟩,Z3443,(R (R Z4919 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4975 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R Z5810 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2318 u46 46),(R Z7594 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3505⟩,⟨⟨(R u7 Z336 7),(R (R Z5167 u84 84) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1554,Z6921,Z1554,Z1554⟩,⟨Z2634,Z7777,Z2634,Z2634⟩,Z3713⟩,⟨⟨Z653,(R (R (R (R Z5470 u56 56) u91 91) u106 106) u120 120),Z653,Z653⟩,⟨(R Z1762 u106 106),(R Z7133 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2862,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5638,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z7309,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3233 u64 64),(R (R Z4559 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5042 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1193,(R Z5841 u112 112),Z1193,Z1193⟩,⟨Z2461,(R Z7647 u28 28),Z2461,Z2461⟩,Z3568⟩,⟨⟨(R u1 Z392 1),(R (R Z5214 u91 91) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1594,(R Z6972 u28 28),Z1594,Z1594⟩,⟨Z2663,Z7813,Z2663,Z2663⟩,Z3757⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5491 u56 56) u91 91) u112 112) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7166,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z2944 57),(R Z4104 u78 78)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z5684 u56 56) u109 109) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R Z2053 u38 38) u56 56),Z7418,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3326,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5088 u84 84) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5863 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2542 121),(R Z7734 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z5295 u56 56) u112 112) u120 120),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7032,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2695,Z3823⟩,⟨⟨(R Z780 u12 12),(R (R Z5518 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u68 Z1848 68),Z7235,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z3022 57),(R Z4224 u109 109)⟩,⟨⟨Z1056,(R (R (R (R Z5765 u56 56) u106 106) u109 109) u120 120),Z1056,Z1056⟩,⟨(R (R Z2159 u46 46) u58 58),Z7469,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3388,Z4716⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5122 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6892,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2586 u58 58),(R Z7752 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3649⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5433 u91 91) u106 106),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u65 Z1701 65),Z7078,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2767 u118 118) u125 125),Z3866⟩,⟨⟨(R u65 Z851 65),(R (R Z5574 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1903 102),Z7265,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3106,(R Z4383 u106 106)⟩,⟨⟨Z1103,(R (R (R Z5786 u56 56) u106 106) u120 120),Z1103,Z1103⟩,⟨Z2245,(R Z7528 u28 28),Z2245,Z2245⟩,Z3451,(R (R Z4927 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5796 u107 107) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2254,Z7563,Z2254,Z2254⟩,Z3469⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1470 u30 30),Z6897,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7761 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3668⟩,⟨⟨(R u76 Z595 76),(R (R Z5444 u91 91) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1714,Z7100,Z1714,Z1714⟩,(R u62 Z2781 62),Z3876⟩,⟨⟨Z864,(R (R Z5585 u56 56) u120 120),Z864,Z864⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7276,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R Z3121 u122 122),(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4990 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),(R (R Z5818 u109 109) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2407,Z7603,Z2407,Z2407⟩,Z3519⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1565,(R Z6936 u28 28),Z1565,Z1565⟩,⟨Z2643,Z7787,Z2643,Z2643⟩,Z3722⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5476 u91 91) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1771,Z7140,Z1771,Z1771⟩,(R Z2872 u120 120),(R (R Z4081 u78 78) u106 106)⟩,⟨⟨Z917,(R (R Z5647 u56 56) u120 120),Z917,Z917⟩,⟨(R u71 Z2010 71),(R Z7354 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3257,(R (R (R Z4580 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1210,(R Z5846 u112 112),Z1210,Z1210⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7690 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R u65 Z418 65),(R (R Z5244 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1603,(R Z6996 u28 28),Z1603,Z1603⟩,⟨Z2669,Z7828,Z2669,Z2669⟩,Z3776⟩,⟨⟨(R u71 Z740 71),(R Z5498 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1820,Z7195,Z1820,Z1820⟩,(R u121 Z2955 121),(R Z4120 u78 78)⟩,⟨⟨Z983,Z5701,Z983,Z983⟩,⟨Z2083,(R Z7446 u28 28),Z2083,Z2083⟩,Z3341,(R Z4660 u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z5097 u84 84) u91 91),Z247,Z247⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6363 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2560,(R Z7739 u28 28),Z2560,Z2560⟩,Z3619⟩,⟨⟨Z519,(R (R Z5310 u56 56) u120 120),Z519,Z519⟩,⟨(R u1 Z1663 1),Z7048,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2717 u84 84) u120 120),Z3835⟩,⟨⟨Z811,(R Z5547 u106 106),Z811,Z811⟩,⟨(R u68 Z1857 68),(R Z7248 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z3033 57),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨Z1073,(R (R Z5772 u106 106) u112 112),Z1073,Z1073⟩,⟨Z2196,(R Z7491 u28 28),Z2196,Z2196⟩,Z3422,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4959 u78 78) u91 91) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),(R (R Z5801 u107 107) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2266 u12 12),Z7584,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3475⟩,⟨⟨(R u71 Z325 71),(R (R Z5153 u84 84) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1490,Z6901,Z1490,Z1490⟩,⟨Z2613,(R Z7765 u28 28),Z2613,Z2613⟩,Z3691⟩,⟨⟨Z621,(R Z5452 u91 91),Z621,Z621⟩,⟨Z1736,Z7113,Z1736,Z1736⟩,Z2836,Z3880⟩,⟨⟨Z877,(R Z5616 u106 106),Z877,Z877⟩,⟨Z1977,Z7288,Z1977,Z1977⟩,(R u62 (R u57 Z3130 57) 62),Z4464⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5016 u78 78) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z5830 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2426,Z7623,Z2426,Z2426⟩,Z3545⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5182 u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1577,Z6942,Z1577,Z1577⟩,⟨Z2649,Z7796,Z2649,Z2649⟩,Z3733⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z7148,Z1788,Z1788⟩,(R Z2876 u120 120),(R (R Z4088 u78 78) u107 107)⟩,⟨⟨Z938,(R (R Z5665 u106 106) u112 112),Z938,Z938⟩,⟨(R u71 Z2018 71),Z7388,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4596 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z5058 u84 84) u91 91),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5851 u56 56) u112 112) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2512 57),(R Z7695 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨(R u65 Z430 65),(R Z5273 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1614,Z7004,Z1614,Z1614⟩,⟨Z2676,Z7844,Z2676,Z2676⟩,Z3787⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,Z7206,Z1826,Z1826⟩,(R u121 Z2962 121),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨Z1023,(R (R Z5706 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u57 Z2093 57),Z7454,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3376,(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5101 u84 84) u91 91),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1358,Z6885,Z1358,Z1358⟩,⟨Z2572,(R Z7744 u28 28),Z2572,Z2572⟩,Z3635⟩,⟨⟨(R u76 Z579 76),(R (R Z5422 u91 91) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1674 1),(R Z7058 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2722,Z3858⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1863 68),(R Z7253 u28 28),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z3055 121),(R Z4352 u91 91)⟩,⟨⟨Z1079,(R Z5777 u106 106),Z1079,Z1079⟩,⟨Z2207,(R Z7512 u28 28),Z2207,Z2207⟩,Z3428,(R (R Z4916 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4965 u78 78) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R Z5806 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,(R Z7591 u28 28),Z2310,Z2310⟩,Z3500⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6918,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2629,Z7769,Z2629,Z2629⟩,Z3707⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5466 u91 91) u106 106) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u102 Z1750 102),Z7124,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2848 u56 56),Z3885⟩,⟨⟨Z887,(R Z5633 u112 112),Z887,Z887⟩,⟨(R u7 Z1987 7),(R Z7297 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3211,(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5033 u56 56) u78 78) u109 109) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,(R (R (R Z5836 u56 56) u109 109) u120 120),Z1177,Z1177⟩,⟨(R (R Z2452 u107 107) u112 112),Z7634,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3563⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1583,(R Z6961 u28 28),Z1583,Z1583⟩,⟨Z2660,Z7808,Z2660,Z2660⟩,Z3741⟩,⟨⟨(R u7 Z719 7),(R (R Z5486 u91 91) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,Z7163,Z1797,Z1797⟩,(R u57 Z2940 57),(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5673 u107 107) u112 112),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2023 71),Z7407,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321,(R (R (R Z4612 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5068 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5858,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2535 121),Z7714,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨(R u26 Z450 26),(R Z5287 u109 109),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1637,Z7017,Z1637,Z1637⟩,Z2686,Z3811⟩,⟨⟨Z758,(R Z5514 u112 112),Z758,Z758⟩,⟨Z1835,Z7220,Z1835,Z1835⟩,(R u57 Z3019 57),(R Z4188 u84 84)⟩,⟨⟨Z1051,(R (R (R (R Z5758 u56 56) u106 106) u107 107) u120 120),Z1051,Z1051⟩,⟨Z2145,Z7461,Z2145,Z2145⟩,Z3384,Z4708⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5114 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1365 u28 28),Z6889,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2581 u58 58),(R Z7749 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3644⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1695 65),(R Z7072 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2757,Z3862⟩,⟨⟨(R u65 Z845 65),(R Z5566 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u38 38),Z7258,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4364 u91 91)⟩,⟨⟨Z1089,(R Z5782 u106 106),Z1089,Z1089⟩,⟨Z2242,(R Z7524 u28 28),Z2242,Z2242⟩,Z3445,(R (R Z4920 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2320 u46 46),(R Z7595 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3506⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,(R Z6922 u28 28),Z1557,Z1557⟩,⟨Z2635,Z7778,Z2635,Z2635⟩,Z3715⟩,⟨⟨Z654,(R (R Z5471 u91 91) u106 106),Z654,Z654⟩,⟨Z1765,(R Z7134 u28 28),Z1765,Z1765⟩,Z2864,(R Z4056 u78 78)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5640 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z7322 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3234 u64 64),(R (R Z4560 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1199,(R Z5842 u112 112),Z1199,Z1199⟩,⟨Z2463,(R Z7649 u28 28),Z2463,Z2463⟩,Z3569⟩,⟨⟨(R u1 Z396 1),(R Z5216 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1595,(R Z6982 u28 28),Z1595,Z1595⟩,⟨Z2664,Z7814,Z2664,Z2664⟩,Z3759⟩,⟨⟨(R u7 Z725 7),(R (R Z5492 u91 91) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7168,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u57 Z2945 57),(R Z4108 u78 78)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R (R Z5690 u56 56) u112 112) u120 120),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z2054 u38 38) u56 56),Z7419,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3327,(R (R (R Z4640 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5089 u84 84) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1251 57),(R (R Z5866 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2544 121),(R Z7735 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3614⟩,⟨⟨Z493,(R (R Z5300 u56 56) u120 120),Z493,Z493⟩,⟨(R (R Z1656 u94 94) u128 128),Z7033,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2700,Z3824⟩,⟨⟨(R Z783 u12 12),Z5527,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1849,(R Z7238 u28 28),Z1849,Z1849⟩,(R u57 Z3029 57),(R Z4228 u112 112)⟩,⟨⟨Z1058,(R (R Z5766 u106 106) u109 109),Z1058,Z1058⟩,⟨(R (R Z2161 u46 46) u58 58),Z7470,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3390,Z4720⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1447,Z6893,Z1447,Z1447⟩,⟨Z2590,(R Z7753 u28 28),Z2590,Z2590⟩,Z3651⟩,⟨⟨(R u76 Z588 76),(R (R Z5436 u91 91) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1703 65),Z7088,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2769 u118 118) u125 125),Z3868⟩,⟨⟨(R u65 Z853 65),Z5576,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u109 109),Z7267,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3117,(R Z4387 u107 107)⟩,⟨⟨Z1105,(R (R (R Z5787 u56 56) u106 106) u120 120),Z1105,Z1105⟩,⟨Z2247,(R Z7529 u28 28),Z2247,Z2247⟩,Z3452,(R (R Z4928 u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4952 u78 78) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5797 u107 107) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2256,(R Z7568 u28 28),Z2256,Z2256⟩,Z3470⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1472 u30 30),Z6898,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2610 u122 122),(R Z7762 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3670⟩,⟨⟨Z599,(R (R Z5447 u91 91) u112 112),Z599,Z599⟩,⟨Z1726,Z7102,Z1726,Z1726⟩,(R u62 Z2790 62),Z3877⟩,⟨⟨(R u26 Z866 26),(R (R Z5595 u56 56) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u102 Z1963 102),Z7277,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R Z3123 u122 122) u128 128),Z4416⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4992 u78 78) u106 106),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5820 u56 56) u109 109) u112 112) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2413,Z7604,Z2413,Z2413⟩,Z3521⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5176 u84 84) u112 112),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1566,Z6937,Z1566,Z1566⟩,⟨Z2644,Z7788,Z2644,Z2644⟩,Z3725⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5477 u91 91) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1773,Z7141,Z1773,Z1773⟩,(R Z2873 u120 120),(R (R Z4083 u78 78) u106 106)⟩,⟨⟨Z919,(R (R Z5650 u56 56) u120 120),Z919,Z919⟩,⟨(R u71 Z2012 71),(R Z7357 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3258 u125 125) u128 128),(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5052 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1222,(R (R (R Z5847 u56 56) u112 112) u120 120),Z1222,Z1222⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7692 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3577⟩,⟨⟨(R u65 Z424 65),(R (R Z5255 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1604 u91 91),(R Z6998 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2670,Z7829,Z2670,Z2670⟩,Z3778⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,Z7197,Z1821,Z1821⟩,(R u121 Z2956 121),(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R Z992 u28 28),(R (R Z5702 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2086 57),(R Z7448 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372,(R (R (R Z4663 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z261,(R (R Z5098 u84 84) u91 91),Z261,Z261⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6395,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2563,(R Z7740 u28 28),Z2563,Z2563⟩,Z3620⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z5311 u56 56) u120 120),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u1 Z1666 1),Z7049,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2718 u84 84) u120 120),Z3837⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5548 u56 56) u106 106) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),(R Z7250 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z3034 57),(R (R Z4339 u91 91) u109 109)⟩,⟨⟨Z1075,(R (R Z5773 u106 106) u112 112),Z1075,Z1075⟩,⟨Z2198,Z7496,Z2198,Z2198⟩,Z3424,(R (R Z4904 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4962 u78 78) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z5802 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2268 u12 12),(R Z7588 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3488⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6910,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2619,(R Z7766 u28 28),Z2619,Z2619⟩,Z3692⟩,⟨⟨Z625,(R Z5453 u91 91),Z625,Z625⟩,⟨(R Z1737 u38 38),Z7115,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2838,Z3881⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1981 7),Z7289,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5018 u56 56) u78 78) u106 106) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R Z5831 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z7629,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,Z3547⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1579,Z6947,Z1579,Z1579⟩,⟨Z2652,Z7798,Z2652,Z2652⟩,Z3735⟩,⟨⟨(R u7 Z713 7),(R (R Z5482 u91 91) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z7153,Z1789,Z1789⟩,Z2877,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨Z940,(R Z5667 u106 106),Z940,Z940⟩,⟨(R u71 Z2019 71),Z7399,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R Z5060 u84 84),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5854 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2516 57),(R Z7696 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3593⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7005,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2680,Z7845,Z2680,Z2680⟩,Z3789⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5507 u56 56) u91 91) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z7208,Z1829,Z1829⟩,(R u121 Z2963 121),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨Z1032,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z7456,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3378,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5102 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1362 u28 28),Z6886,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2573,(R Z7745 u28 28),Z2573,Z2573⟩,Z3637⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5424 u91 91) u112 112),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u65 Z1689 65),Z7059,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2731,Z3859⟩,⟨⟨(R u1 Z825 1),(R (R Z5559 u109 109) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1864 68),(R Z7254 u28 28),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z3069 u91 91) u107 107),(R Z4356 u91 91)⟩,⟨⟨Z1082,(R Z5778 u106 106),Z1082,Z1082⟩,⟨Z2209,Z7517,Z2209,Z2209⟩,Z3430,(R (R Z4917 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4966 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R Z5807 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2313,(R Z7592 u28 28),Z2313,Z2313⟩,Z3501⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5163 u84 84) u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1499 u125 125),Z6919,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2630,Z7771,Z2630,Z2630⟩,Z3708⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5468 u91 91) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1754,(R Z7128 u28 28),Z1754,Z1754⟩,(R Z2850 u56 56),Z3886⟩,⟨⟨Z897,(R (R (R Z5635 u56 56) u112 112) u120 120),Z897,Z897⟩,⟨(R u7 Z1990 7),Z7298,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3231,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5037 u78 78) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,(R Z5838 u112 112),Z1182,Z1182⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z7643 u28 28),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3564⟩,⟨⟨Z387,(R (R (R Z5191 u56 56) u84 84) u120 120),Z387,Z387⟩,⟨Z1588,Z6966,Z1588,Z1588⟩,⟨Z2661,Z7810,Z2661,Z2661⟩,Z3754⟩,⟨⟨(R u7 Z720 7),(R (R Z5488 u91 91) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7164,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u57 Z2941 57),(R Z4099 u78 78)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5677 u56 56) u107 107) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2030,(R Z7413 u28 28),Z2030,Z2030⟩,Z3323,(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5860 u56 56) u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2538 121),Z7723,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3610⟩,⟨⟨(R u26 Z459 26),(R Z5292 u112 112),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1649,Z7018,Z1649,Z1649⟩,(R Z2689 u56 56),Z3818⟩,⟨⟨Z774,Z5515,Z774,Z774⟩,⟨Z1846,Z7222,Z1846,Z1846⟩,(R u57 Z3020 57),(R Z4196 u91 91)⟩,⟨⟨Z1053,(R (R Z5759 u106 106) u107 107),Z1053,Z1053⟩,⟨Z2151,Z7463,Z2151,Z2151⟩,Z3385,(R (R Z4709 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5120 u84 84) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1366 u28 28),Z6890,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2582 u58 58),(R Z7750 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3645⟩,⟨⟨(R u76 Z585 76),(R Z5429 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1698 65),Z7073,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2761,Z3863⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5569 u56 56) u112 112) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u38 38),Z7261,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4368 u91 91)⟩,⟨⟨Z1092,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1092,Z1092⟩,⟨Z2243,(R Z7526 u28 28),Z2243,Z2243⟩,Z3446,(R (R Z4922 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4978 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1149 7),(R Z5812 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2401,(R Z7596 u28 28),Z2401,Z2401⟩,Z3509⟩,⟨⟨(R u7 Z338 7),(R (R Z5170 u84 84) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,Z6923,Z1560,Z1560⟩,⟨Z2637,Z7779,Z2637,Z2637⟩,Z3716⟩,⟨⟨Z657,(R (R Z5472 u91 91) u106 106),Z657,Z657⟩,⟨Z1766,(R Z7135 u28 28),Z1766,Z1766⟩,Z2865,(R (R Z4063 u78 78) u91 91)⟩,⟨⟨(R Z913 u84 84),Z5642,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),Z7330,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3254,(R (R Z4564 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5046 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u56 56),(R Z5843 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2472,(R Z7650 u28 28),Z2472,Z2472⟩,Z3570⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1600 u91 91),Z6985,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2665,Z7823,Z2665,Z2665⟩,Z3760⟩,⟨⟨(R u71 Z733 71),(R (R Z5493 u91 91) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7169,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u57 Z2946 57),(R (R (R Z4109 u56 56) u78 78) u120 120)⟩,⟨⟨Z971,(R Z5691 u112 112),Z971,Z971⟩,⟨(R Z2055 u56 56),Z7437,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3333,(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5092 u84 84) u91 91) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5867 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2548 121),(R Z7736 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨(R Z514 u12 12),Z5302,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1657 u128 128),Z7037,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2706,Z3825⟩,⟨⟨(R u76 Z790 76),(R (R Z5529 u56 56) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u68 Z1851 68),Z7243,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3030 57),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z1067,(R (R Z5768 u106 106) u112 112),Z1067,Z1067⟩,⟨(R (R Z2162 u46 46) u58 58),Z7479,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3413,(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5126 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1461,Z6894,Z1461,Z1461⟩,⟨Z2596,(R Z7757 u28 28),Z2596,Z2596⟩,Z3661⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5437 u91 91),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u65 Z1704 65),Z7090,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2770 u118 118) u125 125),Z3873⟩,⟨⟨(R u65 Z854 65),(R (R Z5578 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1951 102),Z7268,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R Z3118 u122 122) u128 128),(R Z4391 u109 109)⟩,⟨⟨Z1114,(R (R Z5791 u107 107) u109 109),Z1114,Z1114⟩,⟨Z2248,(R Z7530 u28 28),Z2248,Z2248⟩,Z3454,(R Z4931 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23673 ok23673)
