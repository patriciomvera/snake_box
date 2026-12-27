import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36283 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 102266124468235) (lf 765699903489130528) (lf 155659)) (node (lf 12148121765) (lf 9150611975841031946284) (lf 12148121765) (lf 12148121765)) (node (lf 15369609413) (lf 1117021365481701472) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 666607518621007880) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695919) (lf 7822122132363240767512) (lf 7453340380972290916390) (lf 1695919)) (node (lf 4228259887) (lf 126455917625396) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920055308) (lf 1103475376589717516) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1728691) (lf 8191264170624869285896) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 9150539907251877609496) (lf 1071971072872398928) (lf 18143619751945)) (node (lf 34638307581975) (lf 112163071557696) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966728) (lf 111061412429856) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3211543) (lf 7453178241490100633620) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 128657491460124) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211759) (lf 8412724216084984234060) (lf 35738356211759) (lf 35738356211759)) (node (lf 8265136760400524181660) (lf 13557497930) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162439) (lf 765694405930991638) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 1080962874132037643) (lf 882793493800976416) (lf 319495)) (node (lf 12416589991) (lf 918836590645182516) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 9150666050922397696102) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 6051252706886319079432) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940557) (lf 94568200896536) (lf 7674701312056231444522) (lf 14026940557)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 87970862596116) (lf 5302214727) (lf 5302214727)) (node (lf 206716307046488) (lf 693631314334793740) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6789122479188201341064) (lf 126454038577176) (lf 891820484265033796) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 125357211287616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 1103496268921569316) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178785) (lf 792714904183635988) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 126454307012636) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 1117021364139524172) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315920) (lf 1103503967247908926) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 909809594007109654) (lf 3424597) (lf 3424597)))) (node (node (node (lf 614411) (lf 954875276826345483) (lf 765702102512386084) (lf 614411)) (node (lf 1342097980676988938) (lf 9150485879449511854132) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 48933703852041) (lf 2007144) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317913796814) (lf 7453232278088559411208) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46732801155093) (lf 119859250921496) (lf 7231979457584931782704) (lf 46732801155093)) (node (lf 16174686381) (lf 1080973874214862920) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 1103512760522489876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248952513) (lf 765688909446594572) (lf 17248952513) (lf 17248952513))) (node (node (lf 119857371906203) (lf 981883685282676764) (lf 114356189331536) (lf 119857371906203)) (node (lf 12416622745) (lf 1053958874459701320) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332425) (lf 134701315325990) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391789) (lf 7674755343157132083220) (lf 3391789) (lf 3391789))) (node (node (lf 123705863954585) (lf 8412535047308448284716) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171377) (lf 8855464092651374805076) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 134703462809670) (lf 15504023779) (lf 15504023779)) (node (lf 3342697) (lf 828755800259641370) (lf 3342697) (lf 3342697)))) (node (node (node (lf 112711552966797) (lf 1026943867054456843) (lf 855774095059959844) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 116560312827956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416455883) (lf 1103490769484300296) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191877809) (lf 936849886690279432) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84022336846697872777953286) (lf 8855337958876459368472) (lf 891820490707484740) (lf 84022336846697872777953286)) (node (lf 169328347742228) (lf 128657894359136) (lf 169328347742228) (lf 169328347742228)) (node (lf 114912858317001) (lf 1103475377529241626) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211529) (lf 7453376395475658784780) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638235) (lf 9150449837458353291292) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 9150620998433449492552) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410684874907) (lf 1103489672657010736) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424567) (lf 6272631657866327261206) (lf 3424567) (lf 3424567))) (node (node (lf 8265006124671624741008) (lf 7822338316140471222316) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 42336097181763) (lf 128658297274470) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029942616135) (lf 134706147213400) (lf 61029942616135) (lf 61029942616135)) (node (lf 3416479) (lf 909811794104107034) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1220745) (lf 1008900880973791243) (lf 792721501253402656) (lf 1220745)) (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 43435608825923) (lf 136354475212896) (lf 43435608825923) (lf 43435608825923)) (node (lf 62129454243913) (lf 6493929528659879837704) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731789) (lf 1053928084912439320) (lf 91266445148198) (lf 2214731789)) (node (lf 4228243495) (lf 131953475846196) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 12349177868) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 74773770731528) (lf 2007253) (lf 2007253))) (node (node (lf 10330573015638421454868) (lf 8486511163792654336024) (lf 130854232637544) (lf 10330573015638421454868)) (node (lf 170427993604118) (lf 9150539929242110165056) (lf 170427993604118) (lf 170427993604118)) (node (lf 8855446076609906933904) (lf 1103503965234642976) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3326231) (lf 720657310145576980) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 1053965468576776220) (lf 6375596059) (lf 6375596059)) (node (lf 1432179319744348190) (lf 9150593979034708475980) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025195727) (lf 1507416) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457353) (lf 792716004769005590) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143287027277830) (lf 116560715481099) (lf 8191264183819008819232) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 128655344173108) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874311) (lf 16644915320) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207784521898) (lf 7453205256490795139080) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879587985) (lf 8412526029114077249560) (lf 891806190613872682) (lf 11879587985)) (node (lf 35737416605713) (lf 8855464076158700388406) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731143) (lf 1103478675661520916) (lf 7449731143) (lf 7449731143)) (node (lf 140754200461496) (lf 720652912099065868) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635278472) (lf 136349643374616) (lf 107759119564868) (lf 828750302635278472)) (node (lf 9076653869361651826838) (lf 9150666030031676768320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 130852890460196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227941) (lf 936849887495585812) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293661) (lf 9150666010240467468316) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 136353133035596) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 1103490773510832196) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162463) (lf 936831191771381782) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9887652997286160605194) (lf 13690830859) (lf 7453277329477995986980) (lf 9887652997286160605194)) (node (lf 129205167038635) (lf 8412634130898297126964) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 1103463281693196296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080995317645164718) (lf 7453250292487068925960) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339658901) (lf 7822284261949826400280) (lf 7674728336952530599984) (lf 99516339658901)) (node (lf 12953460881) (lf 128656552181836) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 1103478675795738646) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 7674638245168773726220) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 8855247889082935050268) (lf 1286173) (lf 1286173)) (node (lf 136902151184537) (lf 128657491820616) (lf 136902151184537) (lf 136902151184537)) (node (lf 48933972287513) (lf 1103478677137915946) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522861) (lf 936830092259754004) (lf 3522861) (lf 3522861))) (node (node (lf 123705863938201) (lf 12483657772) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695665) (lf 8855473099850629562452) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 134703731114058) (lf 1876069) (lf 1876069)) (node (lf 3457393) (lf 7453277323980437848090) (lf 3457393) (lf 3457393)))) (node (node (node (lf 385041) (lf 128658162089995) (lf 909817291662245924) (lf 385041)) (node (lf 97318390292645) (lf 1117012566435889204) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860593524939) (lf 134699301928968) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507124760752) (lf 1071957875511640072) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615985504407) (lf 8265060162915189489688) (lf 107764488405060) (lf 100615985504407)) (node (lf 101716973740181) (lf 1080989267377651812) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595529) (lf 1103492969715548186) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326217) (lf 8191264172823892541452) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 109961632350236) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559227) (lf 9150666034429723279432) (lf 12953559227) (lf 12953559227)) (node (lf 990912328639266970) (lf 1103496269726875696) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244351) (lf 7231862349700968775702) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 8412670155297269645356) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1917146) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 6051162634893771505672) (lf 131407143526599) (lf 131407143526599)) (node (lf 128653061193739) (lf 6272631663363885400096) (lf 128653061193739) (lf 128653061193739))))) (node (node (node (node (lf 1351821) (lf 1080958476085461003) (lf 936849888300892192) (lf 1351821)) (node (lf 10847144912192639614982) (lf 136350985551916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736546106405347334) (lf 126459138850916) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738633) (lf 7674521149379438624776) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473609) (lf 6641602569237720039448) (lf 7674638261661448142890) (lf 3288473609)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989769868) (lf 1103492968776024076) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130743) (lf 666609716570521612) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462613) (lf 123155503644696) (lf 7674755366246876266558) (lf 101715094462613)) (node (lf 105015777091751) (lf 8412724209487914467392) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794259) (lf 1103473179177041956) (lf 1794259) (lf 1794259)) (node (lf 3162395) (lf 738671709728833556) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 8486529180390187106332) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 8855464088253328293964) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 1507432) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 101165136936982) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1253513) (lf 15704997899) (lf 936836690403262496) (lf 1253513)) (node (lf 101166882275492) (lf 981890283963154484) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259986953) (lf 16443015204) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648379043718479918) (lf 6272631650169745866760) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1543675923) (lf 9150395792063801491480) (lf 909820590197129258) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 9150666024534118629430) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966989007) (lf 1103489670777962516) (lf 14966989007) (lf 14966989007)) (node (lf 2007261) (lf 738667311682322444) (lf 2007261) (lf 2007261))) (node (node (lf 10404098780955983101962) (lf 7822194192156302082076) (lf 936857580050448454) (lf 10404098780955983101962)) (node (lf 101717107974297) (lf 8265060189303468556360) (lf 101717107974297) (lf 101717107974297)) (node (lf 14966907031) (lf 1103486373450989606) (lf 14966907031) (lf 14966907031)) (node (lf 3260711) (lf 1071957876316946452) (lf 3260711) (lf 3260711))) (node (node (lf 87046200935750735069642768) (lf 7822230229749414133804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421873) (lf 8412724220483030745172) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890896033) (lf 13154058308) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440993) (lf 6493974574551758274586) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11611021453) (lf 128657088217099) (lf 855785095276511268) (lf 11611021453)) (node (lf 1053944579064430763) (lf 112162266251316) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114362699792580) (lf 1103472077786349576) (lf 114362699792580) (lf 114362699792580)) (node (lf 62129856913457) (lf 7010555456314998652936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136316053) (lf 8855301930079440338968) (lf 7674755358550294872112) (lf 117110136316053)) (node (lf 8855301943827497320592) (lf 1035944475010842708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192781) (lf 1103496267982045206) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 909828289194442764) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 864793393506025500) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 1053965471529566280) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 1103496269324222506) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260721) (lf 7453178242589612261398) (lf 3260721) (lf 3260721))) (node (node (lf 106113677861009) (lf 8412580083304722071596) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595545776) (lf 15705210964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 195719848296484) (lf 1103503968455868496) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408249) (lf 101165405372442) (lf 3408249) (lf 3408249)))) (node (node (node (lf 647199) (lf 15435874315) (lf 7453250308979743342630) (lf 647199)) (node (lf 846773498580123812) (lf 9150593965840568942644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1679437) (lf 1103512759717183496) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 7674728314962298044424) (lf 2007267) (lf 2007267))) (node (node (lf 100066162573463) (lf 8855355973274968883224) (lf 108864000032838) (lf 100066162573463)) (node (lf 101716973625493) (lf 15436562534) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 1103473178908606496) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293453) (lf 76972793987084) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 112160655638556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559221) (lf 8412670172889455689804) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 134701986414640) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 7453232285785140805654) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447600162) (lf 1008926174841929772) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 117111747322053) (lf 8486529217773582450784) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 630578720528236552) (lf 131407143297191) (lf 131407143297191)) (node (lf 102265050595339) (lf 7453223284083444187168) (lf 102265050595339) (lf 102265050595339))))) (node (node (node (node (lf 1613989) (lf 918833285130780683) (lf 7453340377673756033056) (lf 1613989)) (node (lf 126456052433063) (lf 8264961099116549947444) (lf 126456052433063) (lf 126456052433063)) (node (lf 15503843527) (lf 131956697071716) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860028488) (lf 6493947543058389352456) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5436219409) (lf 8264916047727113371672) (lf 101166478983210) (lf 5436219409)) (node (lf 12819226795) (lf 8412634131997808754742) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 134699570495500) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 6272586616372495335436) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 9150611964845915668504) (lf 936853182003937342) (lf 88520954912905)) (node (lf 105015642841255) (lf 8486529200181396406336) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922882998292) (lf 1103486373316771876) (lf 186922882998292) (lf 186922882998292)) (node (lf 3293467) (lf 7453250299084138692628) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 8855473095452583051340) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018385) (lf 1103490773108179006) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 882787996242837526) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13490135177) (lf 12885426187) (lf 7453232293481722200100) (lf 13490135177)) (node (lf 101166882259080) (lf 7527172400960118521908) (lf 101166882259080) (lf 101166882259080)) (node (lf 57730333745221) (lf 2007224) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058063) (lf 7231862342004387381256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004465171) (lf 8412535036313332006936) (lf 1071950177185234986) (lf 29139004465171)) (node (lf 16174686383) (lf 1008911882130292800) (lf 16174686383) (lf 16174686383)) (node (lf 16040714443) (lf 1103496267847827476) (lf 16040714443) (lf 16040714443)) (node (lf 17249018097) (lf 7010528436916257636364) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407194837147) (lf 9150359765465805717532) (lf 936859779073704010) (lf 120407194837147)) (node (lf 12416639129) (lf 112163608428616) (lf 12416639129) (lf 12416639129)) (node (lf 135254830104726) (lf 111061815083046) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195179) (lf 7674728321559367811092) (lf 3195179) (lf 3195179))) (node (node (lf 88521357631641) (lf 9150395803058917769260) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744825) (lf 9150593983432754987092) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564941984) (lf 1103512763743715396) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457381) (lf 7231862351899992031258) (lf 3457381) (lf 3457381)))) (node (node (node (lf 112711552868493) (lf 125358956118027) (lf 101166076461092) (lf 112711552868493)) (node (lf 26941055131685) (lf 8486457135990288580660) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362699792520) (lf 134702523547656) (lf 114362699792520) (lf 114362699792520)) (node (lf 1657386792662138928) (lf 792708308187611144) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14295670933) (lf 8265042148516679974936) (lf 1071953475720118320) (lf 14295670933)) (node (lf 102266796671155) (lf 15705260218) (lf 102266796671155) (lf 102266796671155)) (node (lf 53331750363153) (lf 134700241584150) (lf 53331750363153) (lf 53331750363153)) (node (lf 3482023) (lf 7453340366678639755276) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 128655343976476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 8855464086054305038408) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 130853293113386) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473717) (lf 828750302432985110) (lf 3473717) (lf 3473717))) (node (node (lf 7084274890716363292816) (lf 8265042159511796252716) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9445602263833815416992) (lf 128657894621280) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 134155788370084) (lf 130855843250256) (lf 134155788370084) (lf 134155788370084)) (node (lf 3506553) (lf 7453376403172240179226) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1433745) (lf 16643981323) (lf 936849888703545382) (lf 1433745)) (node (lf 846773498580074636) (lf 9150611980239078457396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388872717) (lf 87970325725196) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 891787498916200456) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346069) (lf 8412670144302153367576) (lf 999910180299456586) (lf 48929945346069)) (node (lf 9002839869819446395028) (lf 16107651184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 12349341728) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260687) (lf 7010438369321756573716) (lf 3260687) (lf 3260687))) (node (node (lf 8117414157133615890572) (lf 1053958871506911260) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 116561923440716) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 134703329247300) (lf 15101304989) (lf 15101304989)) (node (lf 3522881) (lf 7010528442413815775254) (lf 3522881) (lf 3522881))) (node (node (lf 15369347237) (lf 9150593961442522431532) (lf 15369347237) (lf 15369347237)) (node (lf 14295834821) (lf 125359358771296) (lf 14295834821) (lf 14295834821)) (node (lf 1071983720075411622) (lf 7010429355525432049672) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 128653329661963) (lf 7674593220167616217120) (lf 128653329661963) (lf 128653329661963)))))) (node (node (node (node (node (lf 286739) (lf 918828887084204043) (lf 765699904562872352) (lf 286739)) (node (lf 125906229502117) (lf 125355869110316) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 15705309280) (lf 15369674949) (lf 15369674949)) (node (lf 66527500755045) (lf 5903633718300100444168) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113261375897744) (lf 8264843990133075312664) (lf 7674755353052736733222) (lf 113261375897744)) (node (lf 7449485359) (lf 1117021362528911412) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1103478675124649996) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108019663920054450) (lf 8781559980984648679432) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48930482233365) (lf 116558433779736) (lf 122058139484248) (lf 48930482233365)) (node (lf 1396149973036613654) (lf 8265096213702441074752) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 8265082710607389065360) (lf 1103496268653133856) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227927) (lf 693635712381304852) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 1117012564825276444) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211743) (lf 8486511192379956658252) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 134704134553680) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 7231916392896497319958) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 12080021515) (lf 7453376406470775062560) (lf 581639)) (node (lf 11879637129) (lf 954865387664212020) (lf 11879637129) (lf 11879637129)) (node (lf 57729259987013) (lf 131956831289446) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139978) (lf 6272613635771236352008) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10805715081) (lf 7379508360984463310872) (lf 855777393594843178) (lf 10805715081)) (node (lf 1450033) (lf 8412724203990356328502) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 140754200477940) (lf 828750301761896460) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 720660063086346376) (lf 15704719384) (lf 891820485338775620) (lf 720660063086346376)) (node (lf 9076653869361651925158) (lf 126456722931776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 134701180977188) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211553) (lf 855785094202769428) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 1080992563899269148) (lf 1318945) (lf 1318945)) (node (lf 860289795624386718) (lf 15705145420) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315872) (lf 134702925938750) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490133) (lf 8191264178321450680342) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155085) (lf 119860458258443) (lf 765702103586127908) (lf 1155085)) (node (lf 1342097980609806346) (lf 109963242962996) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 57729796874249) (lf 16443621486) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080995317913796782) (lf 6494019600652427411464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801187861) (lf 1026922979823222808) (lf 7453340386469849055280) (lf 46732801187861)) (node (lf 106114751766673) (lf 13423296584) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 1103469879702585366) (lf 1712209) (lf 1712209)) (node (lf 17248821441) (lf 828759097855049740) (lf 17248821441) (lf 17248821441))) (node (node (lf 981886983952629915) (lf 8412526031313100505116) (lf 1071971067906162768) (lf 981886983952629915)) (node (lf 16711622837) (lf 8855392028460266979400) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 11140923430) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440941) (lf 909808494495481876) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454623) (lf 100067101294636) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 9150611997831264501844) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772459235) (lf 1103512763877933126) (lf 15772459235) (lf 15772459235)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 918828892453732493) (lf 128657893621771) (lf 7453376408669798318116) (lf 918828892453732493)) (node (lf 1351106279510458380) (lf 1008926175378800692) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129206509478091) (lf 1103492968507588616) (lf 129206509478091) (lf 129206509478091)) (node (lf 141303419117745) (lf 101164197281800) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10256524826167014998022) (lf 9150485864056349065240) (lf 909834889216999492) (lf 10256524826167014998022)) (node (lf 169328347742228) (lf 15033909344) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573325) (lf 1103478676064174106) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 891789697939456012) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 105563585773596) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844155546) (lf 126457259802696) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867210) (lf 1103490772168654896) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522871) (lf 6493992586751244533782) (lf 3522871) (lf 3522871))) (node (node (lf 8265006124671490523280) (lf 112161729380396) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 55530505150531) (lf 15436824678) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 134705073422430) (lf 61029942616103) (lf 61029942616103)) (node (lf 3383707) (lf 936833390794637338) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1351817) (lf 1026915279751708683) (lf 882806692772347936) (lf 1351817)) (node (lf 56628540137507) (lf 15704883244) (lf 56628540137507) (lf 56628540137507)) (node (lf 56629748359235) (lf 1053968771943546980) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755017) (lf 828744803935240200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 8855139800492854706200) (lf 1071947978161979430) (lf 3288473613)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1103489670241091596) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221))) (node (node (lf 10330573015638421438472) (lf 1053965468308340760) (lf 7453367415764194721854) (lf 10330573015638421438472)) (node (lf 105015777091763) (lf 116561118134336) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609772716176) (lf 134700912672800) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3408153) (lf 720657311219318804) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 8855446047466539712540) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 123158993305676) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195679) (lf 134705074077790) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162443) (lf 855785094336987158) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188989885118226438) (lf 14631256071) (lf 909815092638990368) (lf 1188989885118226438)) (node (lf 12416491657) (lf 12483723316) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 136355548954736) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7674566185375712411656) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 8486313005409049673752) (lf 7674755355251759988778) (lf 14027071633)) (node (lf 62126769446957) (lf 125356540198966) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 134702523645972) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 7231862344203410636812) (lf 2105589) (lf 2105589))) (node (node (lf 828750302635262088) (lf 6641602571436743295004) (lf 1071964470836396100) (lf 828750302635262088)) (node (lf 9076653868811560468630) (lf 131954281152576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 1103478676869480486) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162407) (lf 101165002588180) (lf 3162407) (lf 3162407))) (node (node (lf 35736342700049) (lf 131951865233436) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028256) (lf 128657491918932) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490641) (lf 1103496271069052996) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277151) (lf 82470352125974) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9887797112474236461066) (lf 119860995194891) (lf 7674638258362913259556) (lf 9887797112474236461066)) (node (lf 129205167055019) (lf 8486421107193269551156) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614661) (lf 1103464381204840456) (lf 114912455614661) (lf 114912455614661)) (node (lf 1076488969238724782) (lf 7674611221371986198536) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525703317) (lf 8265006119719660945432) (lf 882802289893998640) (lf 117108525703317)) (node (lf 16174817457) (lf 1080976073238118476) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 134702523662358) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227907) (lf 792710506137124876) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 9150395794262824747036) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 1117012567778066504) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 1103486373719425066) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178801) (lf 936830093333495828) (lf 3178801) (lf 3178801))) (node (node (lf 106113677893777) (lf 7822284272944942678060) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197695649) (lf 9150621005030519259220) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731139018789) (lf 134703731245130) (lf 57731139018789) (lf 57731139018789)) (node (lf 3482023) (lf 909828290133966874) (lf 3482023) (lf 3482023)))) (node (node (node (lf 647185) (lf 1080989262411497483) (lf 936838888352776228) (lf 647185)) (node (lf 97318390292621) (lf 14631206964) (lf 97318390292621) (lf 97318390292621)) (node (lf 128656686547147) (lf 1103503963624030216) (lf 128656686547147) (lf 128656686547147)) (node (lf 1153054011731607728) (lf 7453340364479616499720) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671562903) (lf 8412634115505134338072) (lf 909835988728627270) (lf 10671562903)) (node (lf 99517816152213) (lf 15302344804) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353743) (lf 111061009776666) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178765) (lf 909804097522712588) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 8486421093999130017820) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 131954818023496) (lf 12685107381) (lf 12685107381)) (node (lf 999919527894007962) (lf 134701986283568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277119) (lf 7453223278585886048278) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 1053958872580653100) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1117024663613931632) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 6272523563778688778248) (lf 127008828350631) (lf 127008828350631)) (node (lf 1080947480969019403) (lf 6493992592248802672672) (lf 1080947480969019403) (lf 1080947480969019403))))) (node (node (node (node (lf 1613965) (lf 11543085063) (lf 101165807894560) (lf 1613965)) (node (lf 12282355879) (lf 7379517383576880857140) (lf 12282355879) (lf 12282355879)) (node (lf 13893181639) (lf 1080992568731107428) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 675614716802023432) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957257) (lf 7084324427007554584600) (lf 792726998811541546) (lf 5435957257)) (node (lf 12819243183) (lf 8265042165009354391606) (lf 12819243183) (lf 12819243183)) (node (lf 990904631520952460) (lf 111060070252556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023655) (lf 828744804203675660) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929289) (lf 8486529178191163850776) (lf 909831584239665214) (lf 88520954929289)) (node (lf 105015777091735) (lf 1053965470992695360) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1103475378200330276) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 1053967667600064540) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 9150611993433217990732) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 134706147819630) (lf 14967070879) (lf 14967070879)) (node (lf 3391821) (lf 7453340372176197894166) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646729) (lf 131953878499339) (lf 87967910264864) (lf 1646729)) (node (lf 96768164659336) (lf 8855301945472603127860) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852101) (lf 16443031590) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090855) (lf 6493992579054663139336) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812111379) (lf 98966247473176) (lf 936842186887659562) (lf 1812111379)) (node (lf 11879702701) (lf 900825491073204288) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 107762072190996) (lf 16040730831) (lf 16040730831)) (node (lf 2007229) (lf 7453232280287582666764) (lf 2007229) (lf 2007229))) (node (node (lf 1270031589472165898) (lf 981879287236100124) (lf 936857581124190278) (lf 1270031589472165898)) (node (lf 12953526455) (lf 8486421118188385828936) (lf 12953526455) (lf 12953526455)) (node (lf 16577519767) (lf 1103489671985922086) (lf 16577519767) (lf 16577519767)) (node (lf 3309863) (lf 7453340371076686266388) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820312) (lf 981883686356418604) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691421857) (lf 8486511196778003169364) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345375905) (lf 1103503967650562116) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490145) (lf 7453205266386399789082) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13758505101) (lf 1080980466318344203) (lf 909828290805055524) (lf 13758505101)) (node (lf 128655344107691) (lf 981901279079596084) (lf 128655344107691) (lf 128655344107691)) (node (lf 936859236700815496) (lf 1103473177297993736) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856716849) (lf 7231916385199915925512) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147990677) (lf 9150449835259330035736) (lf 909823887658270768) (lf 12147990677)) (node (lf 12282405043) (lf 128657089052756) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 114359276273686) (lf 53331750395921) (lf 53331750395921)) (node (lf 3318163) (lf 936849886958714892) (lf 3318163) (lf 3318163))) (node (node (lf 10477894764999764770828) (lf 918836589034569756) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103916399648939) (lf 9150593976835685220424) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426767385) (lf 134701583630378) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309873) (lf 6051252714582900473878) (lf 3309873) (lf 3309873))) (node (node (lf 123705863905425) (lf 1053947877464211500) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595545760) (lf 9150666041026793046100) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1603338648727093284) (lf 134704133898320) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424633) (lf 1071957876719599642) (lf 3424633) (lf 3424633)))) (node (node (node (lf 647215) (lf 131957099724811) (lf 7453277330577507614758) (lf 647215)) (node (lf 792728653582860428) (lf 123157382692916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 81373255860236) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 882780299661443080) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 9150503878454858579992) (lf 1071965575314260038) (lf 1253401)) (node (lf 103915996881045) (lf 131957100331120) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353741) (lf 1103478676466827296) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162383) (lf 1071933684510818316) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615939732) (lf 8265096193911231774748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559213) (lf 1053958874728136780) (lf 12953559213) (lf 12953559213)) (node (lf 14832853149) (lf 11812012080) (lf 14832853149) (lf 14832853149)) (node (lf 3408193) (lf 747680007421476886) (lf 3408193) (lf 3408193))) (node (node (lf 1315106069726666786) (lf 128657491591212) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 125907840344261) (lf 1053967672163467360) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 5534689829625983565832) (lf 135805189808295) (lf 135805189808295)) (node (lf 918820090991050763) (lf 7674584212968361459744) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 882795696851353736) (lf 954862082686615563) (lf 855771896036704288) (lf 882795696851353736)) (node (lf 11879637157) (lf 8412535051706494795828) (lf 11879637157) (lf 11879637157)) (node (lf 126457663258823) (lf 136354743648356) (lf 126457663258823) (lf 126457663258823)) (node (lf 131407411962059) (lf 828747002958528520) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9731940489) (lf 8412490000317058220056) (lf 101166479114282) (lf 9731940489)) (node (lf 16040452267) (lf 8265096208204882935862) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 9396092940) (lf 5436465223) (lf 5436465223)) (node (lf 206716307046488) (lf 828747003226963980) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 101715631349909) (lf 125354526933016) (lf 104460584681534) (lf 101715631349909)) (node (lf 105015642841239) (lf 1053967670015983680) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522401300) (lf 1103490771363348516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3391773) (lf 765693306419363860) (lf 3391773) (lf 3391773))) (node (node (lf 14966579355) (lf 1053968767111708700) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327662) (lf 9150621000632472748108) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690018337) (lf 111063425695806) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 7453376400973216923670) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106507) (lf 119860189790219) (lf 6494019616045590200356) (lf 106507)) (node (lf 1400875) (lf 7822320306140008218676) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 16443228222) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192058031) (lf 7453223270889304653832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122323) (lf 9150404799263056248856) (lf 909828291610361904) (lf 46732801122323)) (node (lf 132504104607919) (lf 128655746875456) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972615) (lf 134700107235348) (lf 14966972615) (lf 14966972615)) (node (lf 17249018081) (lf 7231889365801174908940) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 94568469331996) (lf 999910174259609674) (lf 120409073885339)) (node (lf 16711622839) (lf 8265096218100487585864) (lf 16711622839) (lf 16711622839)) (node (lf 135254024700054) (lf 1103496269055787046) (lf 135254024700054) (lf 135254024700054)) (node (lf 3244331) (lf 882786896731209748) (lf 3244331) (lf 3244331))) (node (node (lf 106113677910173) (lf 98967589650476) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 123159530176596) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 1103496271203270726) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506533) (lf 7453223280784909303834) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11611119757) (lf 15705260043) (lf 7231979450987862016036) (lf 11611119757)) (node (lf 26941055131661) (lf 1053958873117524020) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362699776136) (lf 12349145096) (lf 114362699776136) (lf 114362699776136)) (node (lf 1657386792259289136) (lf 882806691161735176) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 954862087519273109) (lf 8412616101106624823320) (lf 909831590682116158) (lf 954862087519273109)) (node (lf 1482805) (lf 131956026589296) (lf 1482805) (lf 1482805)) (node (lf 101553310987325458780586000) (lf 1103512760656707606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3514795) (lf 855760900920426508) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305586188) (lf 12483526684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 9150611991234194735176) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 134702523875376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506485) (lf 7453205264187376533526) (lf 3506485) (lf 3506485))) (node (node (lf 8264866511433774596240) (lf 8486403088396713525292) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5033730115) (lf 15034171488) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 134705073340504) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539321) (lf 891797394520850458) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1695889) (lf 6346382606463792283672) (lf 101166210547750) (lf 1695889)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104516) (lf 1103472078054785036) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023603) (lf 891787499989942280) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 8486457120597125791768) (lf 111063023288394) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 16644522104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085524113) (lf 1103486373048336416) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 8855392004271011168284) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 128657491853388) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 13154844740) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 7231889371298733047830) (lf 3547567) (lf 3547567))) (node (node (lf 1482917) (lf 123156845821996) (lf 1482917) (lf 1482917)) (node (lf 15369576645) (lf 1053968771675111520) (lf 15369576645) (lf 15369576645)) (node (lf 1108012517094375590) (lf 7453151213295266594824) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1080949679992307723) (lf 747685506053357600) (lf 1080949679992307723) (lf 1080949679992307723)))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 954857684640038923) (lf 7231916398394055458848) (lf 9518817198302440800262)) (node (lf 15369347237) (lf 8855473077860397006892) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964864197) (lf 9150666047623862812768) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 57731273498697) (lf 6051207670890045292552) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 8412417942723020161048) (lf 909818390100131878) (lf 1187857)) (node (lf 3154468903) (lf 15704948788) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 96766418878476) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 936823495189987336) (lf 2040053) (lf 2040053))) (node (node (lf 48929945329673) (lf 14630977560) (lf 12348883032) (lf 48929945329673)) (node (lf 170428463505446) (lf 1053958873922830400) (lf 170428463505446) (lf 170428463505446)) (node (lf 8855378520966094717072) (lf 134700912541728) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3277079) (lf 828750302298767380) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 14631010332) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893667069982) (lf 1053965471798001740) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 192420910841886) (lf 13960151120) (lf 192420910841886) (lf 192420910841886)) (node (lf 3260743) (lf 7453277321781414592534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 12214255623) (lf 7674755349754201849888) (lf 1122313)) (node (lf 12416508041) (lf 119859251150900) (lf 12416508041) (lf 12416508041)) (node (lf 40136939708425) (lf 136354877866086) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139946) (lf 828750301493461000) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11879456905) (lf 7822230218754297856024) (lf 882798991359115306) (lf 11879456905)) (node (lf 35737416622125) (lf 9150593966940080570422) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 1103473178103300116) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315284664) (lf 7453205258689818394636) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278484) (lf 9150666008041444212760) (lf 936856480538820676) (lf 828750302635278484)) (node (lf 9076653869361651925142) (lf 1117021363334217792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 134701181108260) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244321) (lf 891813891221798932) (lf 3244321) (lf 3244321))) (node (node (lf 35736342732825) (lf 1117021360918298652) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 9150666036628746534988) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 12751536190) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3539285) (lf 909809595080851478) (lf 3539285) (lf 3539285)))) (node (node (node (lf 42333143965709) (lf 1026932871938015243) (lf 7010555471708161441828) (lf 42333143965709)) (node (lf 102816082665643) (lf 7822338320538517733428) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745161) (lf 1103458883646619656) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855513644349823500462) (lf 7010528434717234380808) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046451145187346) (lf 128655343943704) (lf 7674701315354766327856) (lf 10182981046451145187346)) (node (lf 132504104607917) (lf 954875283671515212) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523156041) (lf 1103472078725873686) (lf 44535523156041) (lf 44535523156041)) (node (lf 1157561459784024256) (lf 7010555458514021908492) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 119859250954395) (lf 8486313007608072929308) (lf 130849266532440) (lf 119859250954395)) (node (lf 12953526425) (lf 9150539933640156676168) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332377) (lf 1103512761730449446) (lf 53332287332377) (lf 53332287332377)) (node (lf 3457325) (lf 8191264177221939052564) (lf 3457325) (lf 3457325))) (node (node (lf 88521223381137) (lf 119859251085356) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557105825) (lf 125358553464916) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 1103496271471706186) (lf 15772475619) (lf 15772475619)) (node (lf 3342703) (lf 765696604954247194) (lf 3342703) (lf 3342703)))) (node (node (node (lf 139275) (lf 1080987063388209163) (lf 891802892078989348) (lf 139275)) (node (lf 1351104630041640972) (lf 1026940573888315444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314784459) (lf 111059801817096) (lf 129207314784459) (lf 129207314784459)) (node (lf 140753663541456) (lf 999900281473581064) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10256632915856673923078) (lf 109961363914776) (lf 936856486981271620) (lf 10256632915856673923078)) (node (lf 103916265447603) (lf 1035953271103864932) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178595533) (lf 12349292570) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260681) (lf 7674755338759085572108) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 7822320292945868685340) (lf 86322065875085) (lf 86322065875085)) (node (lf 846779546229620890) (lf 1117021363871088712) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867162) (lf 1103492971191943216) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162431) (lf 828752501456273430) (lf 3162431) (lf 3162431))) (node (node (lf 2617548835) (lf 981901278542725164) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 131957100593264) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 134706147213416) (lf 57731273252903) (lf 57731273252903)) (node (lf 1008889885857349643) (lf 84669375381530) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 1613961) (lf 128654403534855) (lf 891813892027105312) (lf 1613961)) (node (lf 10846928735012479320070) (lf 9150666019036560490540) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027628456416746422278) (lf 8855473108646722584676) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66528037642341) (lf 7010438362724686807048) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 9150287705672744402968) (lf 7231916403891613597738) (lf 5435957261)) (node (lf 7449600047) (lf 12483739702) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989769924) (lf 107761535320076) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929301) (lf 8855446045267516456984) (lf 882809986475393086) (lf 88520954929301)) (node (lf 101717107957927) (lf 128657491755072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 10738270240) (lf 1745107) (lf 1745107)) (node (lf 3490073) (lf 828752501322055700) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 8486529206778466173004) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 14899675230) (lf 15101321423) (lf 15101321423)) (node (lf 3195211) (lf 909828289865531414) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188989885655097350) (lf 14631256075) (lf 8781559994178788212768) (lf 1188989885655097350)) (node (lf 12416589961) (lf 7527136372163099492404) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745223) (lf 16442785800) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856897071) (lf 720650713075810312) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027202705) (lf 1053941279052169240) (lf 909820589123387434) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 1117021362663129142) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 12349243412) (lf 14027448523) (lf 14027448523)) (node (lf 2105565) (lf 7453223273088327909388) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 909835982286176326) (lf 1269787)) (node (lf 106115288719541) (lf 136352327729216) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967005335) (lf 96768163708966) (lf 14967005335) (lf 14967005335)) (node (lf 3211559) (lf 999900282278887444) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 136349911810076) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 1117012568583372884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025113761) (lf 114362363281476) (lf 123710025113761) (lf 123710025113761)) (node (lf 3318163) (lf 6051252716781923729434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887797121270329483274) (lf 1008922871206674443) (lf 792723700276658212) (lf 9887797121270329483274)) (node (lf 102266259734699) (lf 8855355988668131672116) (lf 102266259734699) (lf 102266259734699)) (node (lf 110514274869385) (lf 1103466580228128776) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 765686709349597192) (lf 1974385) (lf 1974385))) (node (node (lf 12147957909) (lf 8412580072309605793816) (lf 882802290967740464) (lf 12147957909)) (node (lf 16174686353) (lf 13691732044) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395977) (lf 1103486372377247766) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 792710507210866700) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 98966515908636) (lf 18143888236557) (lf 18143888236557)) (node (lf 9150449853405433594008) (lf 14631370824) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 66526963769417) (lf 1103492970789290026) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211569) (lf 81370840498196) (lf 3211569) (lf 3211569))) (node (node (lf 123705863938193) (lf 981890283426283564) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197630113) (lf 126458065109076) (lf 141300197630113) (lf 141300197630113)) (node (lf 195720049893444) (lf 134704133767248) (lf 195720049893444) (lf 195720049893444)) (node (lf 3252619) (lf 936849887898239002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 253963) (lf 15301640199) (lf 90166933520420) (lf 253963)) (node (lf 95119232770189) (lf 8412724202890844700724) (lf 95119232770189) (lf 95119232770189)) (node (lf 128657491853515) (lf 134699302060040) (lf 128657491853515) (lf 128657491853515)) (node (lf 140753663295664) (lf 855758701897170952) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 12282175639) (lf 8486421091800106762264) (lf 936857586492899398) (lf 12282175639)) (node (lf 103916265447589) (lf 128658297012326) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 130852219371546) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 8781559983183671934988) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1053954473460334620) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 136352864600136) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 11811881008) (lf 15101305051) (lf 15101305051)) (node (lf 3309887) (lf 7674584207470803320854) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275619) (lf 9150539918246993887276) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868503918762827842) (lf 16107913328) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 135805726941383) (lf 6493884492663606050824) (lf 135805726941383) (lf 135805726941383)) (node (lf 774704900767711243) (lf 828752502127362080) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1351829) (lf 11543085067) (lf 101165808025632) (lf 1351829)) (node (lf 15503581351) (lf 7822239241346715402292) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 15705342052) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040712) (lf 675614717875765256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288604689) (lf 7379472332187444281368) (lf 792726999885283370) (lf 3288604689)) (node (lf 16040468655) (lf 8412616117599299239990) (lf 16040468655) (lf 16040468655)) (node (lf 990906280989720716) (lf 1103496267310956556) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781943) (lf 7453160222693544607756) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349911) (lf 1053967667331629080) (lf 8191264200311683235902) (lf 101715631349911)) (node (lf 101717107859607) (lf 9150593972437638709312) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1103478676735262756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 7453232284685629177876) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 8855464061865049227292) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309487) (lf 125358016593996) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 15973417070) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440973) (lf 855766398478565398) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10268844169) (lf 1523719) (lf 1071944679627096096) (lf 10268844169)) (node (lf 101166211170440) (lf 9150449850652492824628) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874309) (lf 16443064362) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192090831) (lf 828752500516749320) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 7822239225953552613400) (lf 8191291210914331230250) (lf 1812127763)) (node (lf 132503030849709) (lf 954868686601748544) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 1810621) (lf 747674509863337996) (lf 1810621) (lf 1810621))) (node (node (lf 1270031589404983306) (lf 8264916049926136627228) (lf 108858631192646) (lf 1270031589404983306)) (node (lf 106115288719513) (lf 1053954476413124680) (lf 106115288719513) (lf 106115288719513)) (node (lf 135254830104774) (lf 1103490771497566246) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326247) (lf 855765298966937620) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919787536) (lf 8264952087519248678956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 1053965472334872660) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 134703328591940) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3514795) (lf 720660608680460314) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293082253) (lf 14227767303) (lf 936849888569327652) (lf 95118293082253)) (node (lf 128655344124075) (lf 8265096207105371308084) (lf 128655344124075) (lf 128655344124075)) (node (lf 936859236700815496) (lf 1103475376321282056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454063665) (lf 7453277314084833198088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295474325) (lf 105563317338136) (lf 936845485422542896) (lf 14295474325)) (node (lf 12550840499) (lf 14228602964) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418129) (lf 134700241453078) (lf 62127843418129) (lf 62127843418129)) (node (lf 3326211) (lf 101164465717260) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305635348) (lf 954865386053599260) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916399583387) (lf 123158724870216) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601361141784) (lf 11409227818) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3391797) (lf 6272613643467817746454) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454617) (lf 105564659515436) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595480224) (lf 131955623329876) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 13959495760) (lf 125909316706469) (lf 125909316706469)) (node (lf 3449251) (lf 7453340374375221149722) (lf 3449251) (lf 3449251)))) (node (node (node (lf 81605370723245044590002182) (lf 1916939) (lf 891813892429758502) (lf 81605370723245044590002182)) (node (lf 846773498580123788) (lf 8486529193584326639668) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921869) (lf 1103466580496564236) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 882780300735184904) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 936859785516154954) (lf 18143619768341)) (node (lf 9002857885867424759972) (lf 136355146842232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 96767761055776) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211535) (lf 5903633724897170210836) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615939724) (lf 8412670146501176623132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 8855392030659290234956) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 130853695766576) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 6494019608349008805910) (lf 3440961) (lf 3440961))) (node (node (lf 12148121765) (lf 14631141420) (lf 12148121765) (lf 12148121765)) (node (lf 13758963909) (lf 8855464099248444571744) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365720846534) (lf 5903624711100845686792) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 119857236639755) (lf 738678305724858400) (lf 119857236639755) (lf 119857236639755))))) (node (node (node (node (lf 73735) (lf 119858847449099) (lf 855771897110446112) (lf 73735)) (node (lf 12416508069) (lf 100067638165556) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 1080992568865325158) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 7453178234893030866952) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 1053936881005592600) (lf 7231979454286396899370) (lf 10805715085)) (node (lf 12819226791) (lf 8412670160794827784246) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 1103464382010146836) (lf 6376005711) (lf 6376005711)) (node (lf 25233924200) (lf 7453178237092054122508) (lf 25233924200) (lf 25233924200))) (node (node (lf 101715094446217) (lf 8855473066865280729112) (lf 1071961172301512766) (lf 101715094446217)) (node (lf 100617327796375) (lf 8855464081656258527296) (lf 100617327796375) (lf 100617327796375)) (node (lf 186922681532436) (lf 1103492970386636836) (lf 186922681532436) (lf 186922681532436)) (node (lf 3440925) (lf 828759098391920660) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 8855473069064303984668) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327646) (lf 126457528238156) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332689952801) (lf 1103496270666399806) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 891795195497594902) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 13422362631) (lf 7010528450110397169700) (lf 221195)) (node (lf 10994466657705893576714) (lf 8265042163909842763828) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259970569) (lf 16443277380) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994831) (lf 7674584199774221926408) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 29139004497941) (lf 864793393237590040) (lf 101166881636400) (lf 29139004497941)) (node (lf 12953460909) (lf 12886425664) (lf 12953460909) (lf 12953460909)) (node (lf 16040714439) (lf 9932832788) (lf 16040714439) (lf 16040714439)) (node (lf 17249018049) (lf 7453250294686092181516) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073901723) (lf 7527082315773431414812) (lf 111057654448202) (lf 120409073901723)) (node (lf 12953526453) (lf 8412670170690432434248) (lf 12953526453) (lf 12953526453)) (node (lf 135254830006422) (lf 114360350015526) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260715) (lf 882786897804951572) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954589) (lf 7379517379178834346028) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 8486529211176512684116) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564843680) (lf 134703462678598) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3539301) (lf 7674584209669826576410) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13758603405) (lf 131956025982987) (lf 7453340379872779288612) (lf 13758603405)) (node (lf 24741897609229) (lf 8855392017465150701620) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1103486371437723656) (lf 1663051) (lf 1663051)) (node (lf 141303419363537) (lf 891813890416492552) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 8486403077401597247512) (lf 104465953390654) (lf 1237015)) (node (lf 20669964324) (lf 136354073100408) (lf 20669964324) (lf 20669964324)) (node (lf 101553901283135817486237712) (lf 130851950936086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 8412580074508629049372) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 125357748158536) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 12349472816) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522869) (lf 720658409657204758) (lf 3522869) (lf 3522869))) (node (node (lf 8265006124671624773784) (lf 9150485875051465343020) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5033746499) (lf 128658163056740) (lf 5033746499) (lf 5033746499)) (node (lf 134155788124324) (lf 16442523736) (lf 134155788124324) (lf 134155788124324)) (node (lf 3187075) (lf 7674755346455666966554) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1433759) (lf 837755302798655512) (lf 101166210678822) (lf 1433759)) (node (lf 3288719403) (lf 8855473082258443518004) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104460) (lf 90169349013516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 7674755336560062316552) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 1053958871238475800) (lf 114361558040656) (lf 48930482233367)) (node (lf 9002857885867424645268) (lf 109964048269376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178546321) (lf 1103489671583268896) (lf 132505178546321) (lf 132505178546321)) (node (lf 3195157) (lf 675621313871790100) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 9150539909450900865052) (lf 2214846491) (lf 2214846491)) (node (lf 7084401006900703232156) (lf 1117012568046501964) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14832803997) (lf 134703463465030) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 7453250300183650320406) (lf 3195205) (lf 3195205))) (node (node (lf 15369412773) (lf 1053967668673806380) (lf 15369412773) (lf 15369412773)) (node (lf 125908377247941) (lf 8855473106447699329120) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 7674512142180183867400) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 10469212171) (lf 7231889376796291186720) (lf 10469212171) (lf 10469212171)))))) (node (node (node (node (node (lf 1155209) (lf 119858310512651) (lf 7453277327278972731424) (lf 1155209)) (node (lf 15369412773) (lf 9150620983040286703660) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 6272568599774962565128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 8486204919017992585240) (lf 936839987864404006) (lf 1140957193)) (node (lf 4228243499) (lf 9150666023434607001652) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 134702523580428) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 936823496263729160) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233353) (lf 8412724187497681911832) (lf 130854232637528) (lf 48930482233353)) (node (lf 170428463505430) (lf 8855392024062220468288) (lf 170428463505430) (lf 170428463505430)) (node (lf 8855446076609906966672) (lf 10738139168) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293463) (lf 7453205263087864905748) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 8412724189696705167388) (lf 4228112411) (lf 4228112411)) (node (lf 1432179870104141854) (lf 8855446073854818779212) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15101321435) (lf 16443179096) (lf 15101321435) (lf 15101321435)) (node (lf 3293511) (lf 792716003695263766) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188963496839159814) (lf 112162668904459) (lf 909815091565248544) (lf 1188963496839159814)) (node (lf 12416589989) (lf 1008908583192756276) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852103) (lf 16108044400) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857655943338) (lf 7231844327605877866504) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14026940553) (lf 8264952076524132401176) (lf 7453376411968333201450) (lf 14026940553)) (node (lf 62126769446959) (lf 123157516910646) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 1103475377126588436) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437688) (lf 7674566187574735667212) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828746454143238280) (lf 131951596797976) (lf 936856481612562500) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 15705047104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 1103512761596231716) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277089) (lf 909828289731313684) (lf 3277089) (lf 3277089))) (node (node (lf 53328528777241) (lf 15704752156) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 131955086458956) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401054597152) (lf 130854635290686) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277145) (lf 8781559988681230073878) (lf 3277145) (lf 3277145)))) (node (node (node (lf 42334217805837) (lf 128656551280651) (lf 7231916400593078714404) (lf 42334217805837)) (node (lf 129204361732267) (lf 8265060178308352278580) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877828) (lf 76974940848136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080995317913600174) (lf 7231889363602151653384) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10537345173) (lf 12483493912) (lf 855780692129726512) (lf 10537345173)) (node (lf 132503030833297) (lf 119860459159628) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 1103473178237517846) (lf 53331750412365) (lf 53331750412365)) (node (lf 3187075) (lf 7453277316283856453644) (lf 3187075) (lf 3187075))) (node (node (lf 119859250970779) (lf 1053941279320604700) (lf 119859250970779) (lf 119859250970779)) (node (lf 16711688377) (lf 116561655005256) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 130853024677926) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506477) (lf 8781559987581718446100) (lf 3506477) (lf 3506477))) (node (node (lf 106113677893785) (lf 128655344107564) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288670369) (lf 1053968770869805140) (lf 106115288670369) (lf 106115288670369)) (node (lf 128658297356515) (lf 114362765934666) (lf 128658297356515) (lf 128658297356515)) (node (lf 3441009) (lf 828759098794573850) (lf 3441009) (lf 3441009)))) (node (node (node (lf 253969) (lf 15033171979) (lf 909817290588504100) (lf 253969)) (node (lf 1351106279510409228) (lf 1080983769416859700) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314800843) (lf 1103496267042521096) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541424) (lf 101164197412872) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10256632915856606773254) (lf 7822338305145354944536) (lf 107764488273988) (lf 10256632915856606773254)) (node (lf 101716973740197) (lf 128658162794596) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573321) (lf 1103486372645683226) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 909804096448970764) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 9150485866255372320796) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 15705112648) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 111062486171696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211583) (lf 7010501420816051503126) (lf 3211583) (lf 3211583))) (node (node (lf 2885984291) (lf 8265096202707324796972) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 136355147104376) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231)) (node (lf 1026904284635267083) (lf 1071941381092212762) (lf 1026904284635267083) (lf 1026904284635267083))))) (node (node (node (node (lf 1220749) (lf 128654403534859) (lf 909828290536620064) (lf 1220749)) (node (lf 10847144907794593103878) (lf 131952938975276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 7453160220494521352200) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731785) (lf 85772107743256) (lf 7453277332776530870314) (lf 2214731785)) (node (lf 11879702699) (lf 8412580088802280210486) (lf 11879702699) (lf 11879702699)) (node (lf 936861435992506508) (lf 1103490769752735756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040055) (lf 7674512144379207122956) (lf 2040055) (lf 2040055))) (node (node (lf 84122774184073) (lf 9150593950447406153752) (lf 7453376422963449479230) (lf 84122774184073)) (node (lf 101717107957911) (lf 14631305280) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586323) (lf 1103512761327796256) (lf 14698586323) (lf 14698586323)) (node (lf 3522841) (lf 7453223277486374420500) (lf 3522841) (lf 3522841))) (node (node (lf 10805829787) (lf 123155772080156) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 1053967670821290060) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 16443179112) (lf 15101321375) (lf 15101321375)) (node (lf 3244363) (lf 101165136805910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205143287027277830) (lf 125356808634379) (lf 936836689329520672) (lf 9740205143287027277830)) (node (lf 828759099600830600) (lf 7822284277342989189172) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964745) (lf 16442982432) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143398363182) (lf 720650714149552136) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7674638256168252833928) (lf 8855247886883911794712) (lf 8191264189316566958122) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 15704965174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 1103486372243030036) (lf 14027448519) (lf 14027448519)) (node (lf 2105533) (lf 738667310608580620) (lf 2105533) (lf 2105533))) (node (node (lf 10404098780955983101962) (lf 7527046286976412385308) (lf 909835983359918150) (lf 10404098780955983101962)) (node (lf 12416639157) (lf 7822338331533634011208) (lf 12416639157) (lf 12416639157)) (node (lf 14161600663) (lf 12349390886) (lf 14161600663) (lf 14161600663)) (node (lf 3227943) (lf 101165002719252) (lf 3227943) (lf 3227943))) (node (node (lf 87045020344130017658339344) (lf 7527082324569524437036) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926222913568) (lf 14631469140) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 134703328460868) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408225) (lf 6272613645666841002010) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10537279629) (lf 1026937269984591883) (lf 792723701350400036) (lf 10537279629)) (node (lf 128654538801323) (lf 9150503893848021368884) (lf 128654538801323) (lf 128654538801323)) (node (lf 114912455614601) (lf 1103469878763061256) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856913489) (lf 765686710423339016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441557) (lf 1053947876122034200) (lf 891809489148756016) (lf 14295441557)) (node (lf 132504104607889) (lf 1008922877246570580) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843418185) (lf 1103489670912180246) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260675) (lf 882806691430170636) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 8412535038512355262492) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 8412724213885960978504) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287234073) (lf 111062083518506) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244337) (lf 1071938082557329428) (lf 3244337) (lf 3244337))) (node (node (lf 123708011454621) (lf 8265006130714777223212) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 1080992567657365588) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 195720049893412) (lf 13959364688) (lf 195720049893412) (lf 195720049893412)) (node (lf 3375481) (lf 101165405241370) (lf 3375481) (lf 3375481)))) (node (node (node (lf 385035) (lf 15301640203) (lf 1071946878650351652) (lf 385035)) (node (lf 103915728511117) (lf 8855446060660679245876) (lf 103915728511117) (lf 103915728511117)) (node (lf 128657491869899) (lf 9127657480) (lf 128657491869899) (lf 128657491869899)) (node (lf 2023669) (lf 7305793433487435923464) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 1053954473191899160) (lf 108863999901766) (lf 12282224791)) (node (lf 103916265447573) (lf 1080990366889279590) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 1103472079396962336) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244301) (lf 936825694213242892) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 8855355975473992138780) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 8265096220299510841420) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 1103503966308384816) (lf 14832853205) (lf 14832853205)) (node (lf 3326271) (lf 738672808166719510) (lf 3326271) (lf 3326271))) (node (node (lf 55528894341157) (lf 116559775957036) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755778) (lf 16644784248) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 135805726941351) (lf 7453115184498247565320) (lf 135805726941351) (lf 135805726941351)) (node (lf 810733698323546123) (lf 7231862355198526914592) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1613973) (lf 102266661404683) (lf 1071957877122252832) (lf 1613973)) (node (lf 15503646887) (lf 981884786404933684) (lf 15503646887) (lf 15503646887)) (node (lf 15503794375) (lf 9150666049822886068324) (lf 15503794375) (lf 15503794375)) (node (lf 13282196226605860044872) (lf 5903651732698609958920) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5436088337) (lf 7822194189957278826520) (lf 909828291207708714) (lf 5436088337)) (node (lf 11745452199) (lf 9150485880549023481910) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 134699570364428) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 675616915825278988) (lf 2023607) (lf 2023607))) (node (node (lf 101715094462601) (lf 8855464059666025971736) (lf 909831585313407038) (lf 101715094462601)) (node (lf 135802102669463) (lf 123158187999296) (lf 135802102669463) (lf 135802102669463)) (node (lf 186922882998340) (lf 134702523777060) (lf 186922882998340) (lf 186922882998340)) (node (lf 3277083) (lf 828755799856988180) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 9150611967044938924060) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 1053968770332934220) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 1103489673596534846) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 7453367393773962166294) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13490069641) (lf 1523723) (lf 828753601907441700) (lf 13490069641)) (node (lf 101166882275464) (lf 105565196386356) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120437257) (lf 16443113520) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090799) (lf 7010501413119470108680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 8264961083723387158552) (lf 93465468403754) (lf 1220629)) (node (lf 12953460911) (lf 119859653853248) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 1103492969312894996) (lf 14966972619) (lf 14966972619)) (node (lf 140753864720572) (lf 6494019602851450667020) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 102815008792731) (lf 1053936881274028060) (lf 1071965570348023878) (lf 102815008792731)) (node (lf 136902151184567) (lf 9150503904843137646664) (lf 136902151184567) (lf 136902151184567)) (node (lf 122059885166742) (lf 1103492970520854566) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162411) (lf 7453367392674450538516) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972785569808) (lf 8412526040109193527340) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691389089) (lf 8855446078252865290324) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714698912) (lf 13154189380) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391845) (lf 6272631660065350516762) (lf 3391845) (lf 3391845)))) (node (node (node (lf 112710479126669) (lf 14227767307) (lf 101166076330020) (lf 112710479126669)) (node (lf 1417261) (lf 8412670159695316156468) (lf 1417261) (lf 1417261)) (node (lf 110514207752328) (lf 1103478674856214536) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657386792662138960) (lf 792708307113869320) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117110136348821) (lf 7822320290746845429784) (lf 96764003287088) (lf 117110136348821)) (node (lf 12550856883) (lf 123159933567072) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192777) (lf 1103503964563554326) (lf 62128917192777) (lf 62128917192777)) (node (lf 3449251) (lf 101164465848332) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635340) (lf 119859250954268) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276715) (lf 8486529204579442917448) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350171) (lf 134701583761450) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424565) (lf 6493974572352735019030) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454609) (lf 7822320301741961707564) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 136353669906516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134155788370116) (lf 1103512764549021776) (lf 134155788370116) (lf 134155788370116)) (node (lf 3473785) (lf 882790195266093082) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1302673) (lf 16107044875) (lf 909828290939273254) (lf 1302673)) (node (lf 846771849111306380) (lf 8855464075059188760628) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 1103469879031496716) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 7674737322161552801800) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 8265096191712208519192) (lf 111063023157322) (lf 13745439023113)) (node (lf 9002857885867424759956) (lf 1917114) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132505178579089) (lf 134702523744288) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303))) (node (node (lf 8117414155484147122316) (lf 8486457122796149047324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 9150539935839179931724) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 134702926594110) (lf 15101305037) (lf 15101305037)) (node (lf 3506497) (lf 828755799991205910) (lf 3506497) (lf 3506497))) (node (node (lf 1417381) (lf 1053965469650518060) (lf 1417381) (lf 1417381)) (node (lf 125908377215173) (lf 9150612004428334268512) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 828743704423596040) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1026906483658555403) (lf 7453232291282698944544) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 188423) (lf 1026919677798285323) (lf 7453367399271520305184) (lf 188423)) (node (lf 11208532105) (lf 864793395116638260) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 15705358438) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 7674539163777948139528) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 9150359763266782461976) (lf 7453340383171314171946) (lf 11879456909)) (node (lf 16040452263) (lf 9150539923744552026166) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 1103469879568367636) (lf 7449747535) (lf 7449747535)) (node (lf 25233924184) (lf 7674539165976971395084) (lf 25233924184) (lf 25233924184))) (node (node (lf 101715631349897) (lf 9150620972045170425880) (lf 7674737355146901635140) (lf 101715631349897)) (node (lf 105015642742935) (lf 9150611986836148224064) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522401300) (lf 111061680865316) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3490077) (lf 7453277320681902964756) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 9150620974244193681436) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299262110) (lf 1080992567120494668) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 134702925807678) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391829) (lf 7674755344256643710998) (lf 3391829) (lf 3391829)))) (node (node (node (lf 352267) (lf 13422362635) (lf 7453250307880231714852) (lf 352267)) (node (lf 10994466657705893576714) (lf 8486403092794760036404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333810761) (lf 16443375696) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411994799) (lf 738665111585325064) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46731190542357) (lf 954865385785163800) (lf 101166881767472) (lf 46731190542357)) (node (lf 11879686289) (lf 918844287629230152) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 134700107366420) (lf 16040845519) (lf 16040845519)) (node (lf 17248952545) (lf 765688908372852748) (lf 17248952545) (lf 17248952545))) (node (node (lf 102265185861787) (lf 7822230220953321111580) (lf 1071967769371279434) (lf 102265185861787)) (node (lf 106115288703129) (lf 8486457146985404858440) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568218308758) (lf 134701315194918) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3309867) (lf 7453376399873705295892) (lf 3309867) (lf 3309867))) (node (node (lf 106113677910169) (lf 8264961094718503436332) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 1053967671358160980) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214430625952) (lf 1103503967784779846) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3309929) (lf 7453232287984164061210) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13758734477) (lf 1785867) (lf 7674701308757696561188) (lf 13758734477)) (node (lf 26941055082509) (lf 9150539922645040398388) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175202411205714526218) (lf 1103489669972656136) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141303419363505) (lf 909828288926007304) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 30238650343447) (lf 1053952274168610840) (lf 104465953521726) (lf 30238650343447)) (node (lf 20669964308) (lf 1786042) (lf 20669964308) (lf 20669964308)) (node (lf 101553901350691461298454544) (lf 1103469879971020826) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178761) (lf 882782498684698636) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 1053947876390469660) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221098) (lf 8855473093253559795784) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245001371) (lf 1103486374122078256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 720658410730946582) (lf 3359031) (lf 3359031))) (node (node (lf 8265006124671624773776) (lf 109962706092076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 15302606948) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 852056) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 909811793030365210) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1695903) (lf 7379400274593406222360) (lf 1071957877524906022) (lf 1695903)) (node (lf 3288719399) (lf 9150620987438333214772) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 91268860657676) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 909801897425715208) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346057) (lf 8855392002071987912728) (lf 114361558171728) (lf 48929945346057)) (node (lf 1499191) (lf 1053954475876253760) (lf 1499191) (lf 1499191)) (node (lf 132506252353681) (lf 107762877497376) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162391) (lf 675621314945531924) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 116558702215196) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 14631403596) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 134703731900490) (lf 14832738461) (lf 14832738461)) (node (lf 3227973) (lf 7674611229068567592982) (lf 3227973) (lf 3227973))) (node (node (lf 1876133) (lf 8855464070661142249516) (lf 1876133) (lf 1876133)) (node (lf 14295867589) (lf 126458870415456) (lf 14295867589) (lf 14295867589)) (node (lf 9076870067985174806694) (lf 666607517547266056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 810742494416699403) (lf 7453250305681208459296) (lf 810742494416699403) (lf 810742494416699403)))))))
set_option maxRecDepth 524288 in
private def p36283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496601e818724b2491e83990711ee23acc14080b504b604d41208717a48e1c5a92cc187007a008414483011f0a383c7be8e95012207a412d82430e761ce439f87cd0fbe1eb437186f50e9a1bc4013802b00ea0abc1568049009a069420e84970c9a132c2388f5b1f3e02ac282476d8f5a1db21ebc2890042061c1c283d723cd1cce8f3813524b21cca3b4c6ad0d6a0f421ebc72f0f9a1da21e7c3d70d5e0f3a958d077255f0c047c652ad831647d23c8c7710f211c463ee8710a55700ec045825f0091083e3e687df0e521cbc3a681f3041e180415752a983364a5a953c191062a03c2952c19101054a8e20b853aa3f347e412152a18536192a94fc021041d4a7604c849d00e91be637c8074a537113429a52638042498a94cc0ad095e020a94bc0ad252b12c4041529383ca0832948c2b701054a3e15c8082a51b03dc013528b8f021b7a944c14903b14a1e14291e68f1b1f7c3c65285851e020a941c2c701054a0605481daa4ff0c7c1d1527d8522020a26dc43709b549e60c3803d24f149ee18091f4a4f302d418086f6a4ef090c001812ea4eb48ac39d47998f3213728f5d1eb00e9490e27b80828de700740f3924304851b1e03a86c70de549ce3798074a4e30b2c1ea526f8e661eb438380e6a4db007401347318e621cea935d22b0e9d49a636f87dd0dfe038a017c01d005d499e1d382b089bf167426f51f5803a499c3d68733041a000c8fa5267803a1b9c0135265803a03ec072476b8f861daa931c0b5030a00fc180812f249a1d4c38a52618f5a1cfa92fc19d0645497614a864aa4b7061c01e925a8eff1f343bf525b870a04bc3b692598f5a1c6292bc6f500e945f603a84df22fa1bca92ac2950cc9494e4a383aea4a348b40d74029803a021c0248029249f48ac377524d816a0382925c293073d08f601f823ca493063c0bc52478f861cf252dc0490e7e1eb437849478fa61dd2456d245115a296c05f8946a48b491405e80c112f1491647e80c31111490e39f80050f5a1b4236dc6db0f45490628585a2a47f1d4c39d47d38faa1f4a37dc6fb00e91e7e3f0879ea3571cdc8d582aca47b06641d1523b8c06455a37ec6fd0fbe1b8291cc4b3010548de25f8594a46b067418980f0a467047c1db80a303b147e603a91f90e7148c63ee8736a45f1f34397522d8e4a48ae3e686e2a453008401346f7803e1bda913c3330745489603f83a2a4470e8c0d0853ea4430b7490fd1d70d391bde03a86f70d9b1b3438180e6a40b1ce490282ae8ddb1f7c37651e3a3c60aba90ec03f004207a4905823f24371cb490cc7df0e71485e0e783d8a42b008490552138116097c1575211800e00240bb46c78d8e1b7c015520f8dee01d23c1c7cd0f05483639987ad0f0d482e0f4820ea413012415692078dda48163ef874ca40712b404147538f9a1c0a369c6d30ea548063ee86fea3c3009c03a91e10dbd47c63e187168e5747c439551ff830a03828fec7dd0e5547ee3ef87128f031f743c051f98fbe1bd28fbc3bb073d1c8604a8720a3d747ac37d4721835e01d48f087208e631b3438180e28e0b1c143e18730a3eb038401391f38dfe47c63ee86dea3df113c29a51ed812a47928f5c20d23d31b4c39951e783d208328f2c2ad23c701d43a591e18fba1bca3e4c07907451b6636c87c8873b07f45cc439b873a01f41cd47638d120fc42bd85228dbb1b743b151bb86ea15fc8dd46db8db61f628efc035025147760d385a2a3b703b419351d980ae12528ebc7d10eab1f843aa51d18d16474236bc7d30dae1dd41d451d585460ea28e9c0ab03bd474616982f68d471a1435c86a2a39f1ecc36d877707551f8e0d683aa8ebf1f8c3af51cd83520eaa8e5c6890a1a15f406585248eaf1d5c1d586d70ee9472601c8458a38f15c435b47a18faa1e82386c6db0e19471634286a2a387073c2df51c1849e0d8a8dfc71d059f1f543ab42bb859e0aec04151bd8536093a8ddc1cb00ae05d28adc67122b546e61ba86b6a36f0a6412651b5852e093a8d9c57108ca1232285c7d30faa1ec2280c50100f6142a2ebc6870bad46c61b083650532093a8d7c6ad0d6a15d40ee81db03260f425cdc4b508dd2e66345833d06e20bd25c6cb8d17232e44300860d17352e465d2860317312e365c98b910c0e2e328d6d1ad1d0a10a473c46a98d761aa28d6d1a31d0e10b473b51ab8fba1d2a8d4c36d06c9469e03b807b0b291d963ee8764a34b0dcc35b51a3887e109c73d51a18d26106a8cfc7c30e0946761b582d505e914de3498537233712d420d5199896e11ba8cbc68f0d4546560518191022607628c9c6650cda0a548c8c4bf0105463e2bb8490a31b19dc33e8538a3171af435451898d1a1a9a3d4c7dd0f51078e2bb849483bb078c03b81dca30f1a1435451858b5a460e2588508a30301f40ef517f81520b428bec7dd0f3145ee14a8648a2f312d4234453d8a7a19e429b51778b6645d62d886b6a2e716ac2d486b6a2e31a2c0fe85dca2df14e429b869322db12bc225841aa2c712bc8b1516b832a16b48b4c4b10b29459e2419165895a11a28b1c44f0a1145862a8869ea2bf15fc8aec37b0d6d456e1ba91598afe1ada128c29b04a1455e34e91558b9e454e3e887b78fc21eda8a8c5770d6d453e2f8914a89cf139c27d8082a29b0aac32d514b852e08628a4c2ab04c1451e26784d71711) (ReplayFast.packedGroup 6 0x1c6485d872f200e0534099423f820e06c203ac281047e01d47df8e9d1f863ecc01d825b03d24b1203ac1870812008403a8e491d7a3ffc04883a7029a42bc013d251004d01d60108187007a0a040f492d7048603c439d87390e7e01dc03f87cd0fbe1eb437186f50e9a1bc4965809100ea48a401392c725a548a60488021007a48a4969825b029a00ac02682af083a11c4262864d0a0a4092969cea5020e3b9a965c2811c524b0c6f752c784b6296a204c03d050241c47208ff71d6602440a6825b081108fe6a78191050200fc9638fbf1c3a3a740f4825b047e1cec3e686e325a203cc07852c7807e3c7c0c88281030e04bc0f482430e761f3407880f3022a4b4a95dcdfb029e37ba097c03f1d663c5412d80b3029e090438b812e9e3f064408680f08e4b0f843928fc920e6423c01e8187051207a4121873f0f5a1c6485d872f200e4a740078f1ea53b00f4059814b025d1cbe0c8811501e11c960b883e10e5e3f0c8388e49030e008494e8fff074e4b2c78c87250222425a392c0f10e4a42be08390ac8e4b067c85783a701221c9496381b48e4b024495d8724a5970244080814b24a248a294ed2bf022a425a3a2c10521591cde3e587448e5f05c41f092cb0e5e4a7496b8e1d1f661cdc78081111f954b5e0f4803f0502061c96e82430e721f7c3b392d702224b6480752d7830e0a0496d529d850239047df8ff70122061c1d392d51e2a044483b472fa5ae1cbc70e8fb30e6e1cca905c1071fbd1cde04881e9007e0a0408092290dbe1f7439b823f04b200447dd472f83d2008401f8281030e090c39d87390f9a1f7c371872f0dea1d9c078819f25be024403a920b0bbe4b841d39029253a129c812902322da409c80f843b00554b860c38281070d4b7e0c3828125b238a296ec281007e07a412187390fbe1bd439d87cd0e5e1b8c3658187004202cc93b814b1c52024403a920b000a00ac24b85df0816107420d9022a5b73c1c96cc3a7070d4b5e1408fbf1fee061c1d392d70fbe1ce492c52d78ece0e1a96ac10102961c4c0d752cb807e0a040b883e1259607a495f80f3022a4b4c3e6873b04854b4e3718e5f25a3024491452cf8d7e19b2966c37304e14b2e1f092bf2593045483b52bf832203c238ac091003a064401f83a503b2052409787150f9a1b8c013921d820a42120b8c3e102e23f24839908f051207a40038ec70226401c044814d14b60974824822b217505c61f08281243a4afc7e1803d02263ffc04a83a7000e3af40a692c882df05c435a816ea593002c81f825f24114b1e2cd90ac841f008439d820f0e714afe140803f03d2044c00392bf1d3a3ecc12d92c5847e1ce43ef874d25254afe0f48281257e3b4480792c38116096c0a68a5aa5834b040a6814b1d194b06752814f1e0d4afe0f492bf04b609641158eaca57f0a0401f82430e721f7c3a692931d4a022c52d814f00123c1a52dc03f14b6090a949c28125254ace807814b1e4d4a4e04a83a705594a2611f87390e7e1f7c3d6874d0de20ab402483a525114a3612d82591d5949de01f8187256604ba90ed07102263fdc1d380950502487483b4713807e1c9c39187c30fbe1cf43899276a43b00fc115903903ce09648d5d1ab0485044e0c8811301e1102652d824087c30f8420490812186427c7ea80071db24874926d05d0456436a90ec27f007a07a412d823f0e721f7c3a6873b0f9a1ca4045921d055e07cc3009116881310247e49073211e3e14366c03d030e02d4010828903d20c0436644098502001c937924d050200fc0f484091d2a090c39d87390f9a1f7c394872f0e9a3e3412d808b03d200841158f6b24160abc0f986011f49102618081e9007e00841408408a4df0a048388fbf1ee23acc01f8187016a096c120873f0f5a1c64097814f00123c52926cfc31efa061c1809097016a0084937802104564a4c81f4731830e0084180924c8997007c39843e187c2132c84090c31faa427c7358f93251a4af607f9112a51b02440f4803d04fe00849465269816a0614048802124d248a2946d28d047e1cec95dc7cd0dc6009a946c25900224172923c03d2579132e1f084cb20e641c47208fbf1ee200fc0c380b5248e04d292cc03f0486079c0089038a48f024438a87cd0dc60074007928d1e291c0e05a8187007e1c0c09a521b830e024400e924d0dff1bfc3ee91f58dbe49b2381c01d0e2a1f34381924d01ee443e0078f1489970f8414484cb06023d447be803d030e07a4121873f0f5a1c6488751e7807a05240b3812f01663bea887c03d026a02cc0078efa89970a242658e1d1f923d44048818b23ea03dc399c00f1e01132e1448021007a132c0c38289211e4aec7be43e18e660f82366c2430d9a1cea265c1e90813090c39d87cd0e5e479a1f0d08121863f5484f8e6b1f263b64010827f007a07a40488185016a096c11f921d0e761ce439f85df0f9a1f7c3d686cb0dc61bd43a686f1000a00ac03a82af009a0f8420484cb2216443c8b691108e6749643998fbf1f923a747e18021051200ec90d4733a4b200f40c39247030e00f41448733211e3e140f480b5257b04d4959c71704851cce1448187256602d439992bb9c9202448fa92b981fe42b295bc595256b14442b44733851200840c3803d0e654ace1448021007a3df474a921ba3ce096c90d8240a4b349647df83011ea1)) (q (ReplayFast.packedGroup 6 0x83c7f04ee1812a05449634c939a9e09fc0f492c3192534062bd85248de33b842f28eea899f34e413f926f00ea34047e18e9d1f6607a412d808b032608f439d926124561bc49288e1d24da00ac026920501e6133c94480ab1fb94946115873f1f76052452d4d019a7249bc03a8d011d7a3ffc9738e4924a24ae47be86e30e8b1d1478c5251a5ce3924045925125be3df2928d26d0dbe480492852e7811609fc115873f207e05240f2825f00921bbc3788729245e1b4c0f9929f055e180485852e585ba1d543b983a8a11f423c01652d9a5b200b2971c4af0a0547d614291f4a5c31b7c3888ec6a5bf045491a52dd83d24b5a96dc10701f63e8296cd2090dbd4b5e05a8716a5ab041c7a152d383c205ac8bb47998f161e62968c0fd1cfd49d61508648a4df001c8f9c011046546ae0d091f29dbb02cc38b4dc782ce347e08d81d89a03340468f8edd1a7201d48d580ab012207a413e926f1b8e43d4768825b047a481439d926124561bc401584cf0099371e93a809103d209f437192090dd61b7c968825b009a481401584cf1b8d49d60f4827d241249d474681051dcd49d636f86eb0122096c0268049240a00ac0a784cf1e8149be048827d23eb47d4904c1e924e946ae68f8edd012234e40f4827d00ea482493780f302363b4412d91aaa4df064c0f4928924de3b4437192d19d2a4b2e07f8ee6a4df07a40c9928901223b443718e95030a02d477592cb24d3111477352099a3e3b7469c92d101e64824079811524de096c9348e94a5a301d40c98d1f1dba34e40f492891d1a4b4c17f90bb23d21b9c9688ed101ee0c4c74a52d39a7207a476e807503264a2468f92d31da14a26048827d007e096c944520983d209f4768825b24114b4e0c983b703c207642bc817706de0e6a965d08f005d4b160a4871782621c5c1214d1f9a023b7469c80751a3e4b146c052c980561cac85d52c581e602740c983b703b2059c953d235251b4a3494ec0f7020a3e82946cefb250f03fc7a15279897a106a68fc0111a3d49de36f9275a462090a939c68b0d0a0d3268fd26f04b2347a937c1e904fa482611e873b24564b4276ecd3900ea4824680926f011637bc0068edd1da207a413e822b251a3ab411e873b0e5207cc2e58eeaa4df31946c081e904fa08ac39f928d029208f493086f10092324a933d13d0bca44b292dcf271f1a03e487b5259833a03c2928c185016a038a919c4f90cd948a6277866ca40b09f4902823ca413001c63251ffa1761c147e451f38542020a8d7c17d0296009a8d5c23d24ea49b252dc1e714b51f8601f825903ce1f828d1d26d23e63f22861c2a10741423e36f920101c51c5635c9186825f1ca439d407580ea04bc38a908f218607a41438240a33b053c83947dd8116097c3ee47158e2a353a8cbc0ab0a05462e3a980e6a31303ec7e450838d2e0caa3b3c24324321d9a120c2ff048141ce05987d486530a1c3814321864219ec1944fbfa41a103a3a6d1fb02611c56097827f00ea0bfc381c1e9048342ec3969219048504be03a82ff1f7e42048389073050e061c3818eb3025e096c04582410e761cf490c926124561d4c3b5874d0de246141d283a71fee41dc08d87151c82013402481490fbe3dc40c881d90156420c15784cf00551f7e05a80e68e2b3acc045907104b649bc1159195207205240f387de8e073efc8409071050e41cc03a82ff000e390404887031fee0e9c8c4910e8e073efc3818f7125923efc3818f710322061c8c5871502ce3c5238acfbf030e1c0c7b881910e2a462e04e828703b249641d2873d0ed60e1238acfbf016602743818f71030e0a1c0a4871524b546260be92d48fc309f48d547df850e296a3eec03b24111bce01f86f28a6f14dc29c47d5850e49da26dc09309b5137e24e84de8f9b0a0493347cb895616123e2c28924f100a601d80288f8715f48d747c18882468a015c01d005500b600e802c841b0084106404d80760132098c03d026104d601e8134881f008c207404980760122206c023081910460118410826700f4099421180420842073c01f01cd038e00f80e281cb007c07240e1803e038222fc04108bd012e01d804a848700fc1214241807e09023dfc685232d1ed608a92a68ec31f543b047938fc21e4a3a0c7e10e811c6e3f0871a8d971f3436547298f9a1ca23c5c7dd24e51dee3ee878a8ef31dec3bc475d8ef61d723a4c77b0e911c3e3bd870e8f671ed43d947a38f6a1e8a3cbc7b50f2d1c7e3da871e8f131f2c3c447b98f961ee23b8c7710f891eb63b887c08f3b1dc43ce47ab8f5a1efa3d3c7c30f551df63e187a68e4f1f0c39346c98fbe1b2236ac7df0ef9001636a80048da31b4400246cf8d9e0012365c6cb00091b263648004804f023c00e8026a30b061c1438384a2c700740be80910202052c01350bb80424a1a7e4c0b5003e47fa763c17d25391cfe0c992328d531a1435447398d0a4622392c68523151c6605391628deb02ac8c245d98d0e176217cc68b05f10bee34582fa8a4b1a2429245dd8d0e17722edc6870bb514ae344852a8a4f1a2429345238d12148a294c6890a510bde34582f685fb1a2c17e42f58d160bd2353c6850d4d1a9634286a48dc7044491a44098d1a1a8a1f0c68b233905c6150923880eb366c1f081710e4a01d47e49073211e3b1c01e8187051207a4121873f0f5a) (q (ReplayFast.packedGroup 6 0x3e7c39f90f4823301d408c926287af172c09741198226021469c807507ae18bc6e381191bde02247148e5f0dc6347c7074119845a3a0c14980850776064c08c9195a5da0762816c50d0a45371e007862e9aff064c6e347179afe1ada317c1e900d21c5c31792bb258240b2317c22d0c5e3a0e7688089201d18be11682930776064c31792ed232918be0c983bb010a3b4431792c11f191c5e0338069000e37ec741930b00d2019c05981e90e2d3a0e72f80b325be383c0f484cb8996090a3e2c3bb03260a4c97643d782260f5c3e28e83001237bc0448e289d07003c1eb47c587ae01d469c811300d202148ff87c51cbe01a41148e831db2417488b825d025e172c006910a9d0707a4121873b245e3a0c980d0bb05fe3c7a3e2c1e900d208b43e292b184823c7a8ffc0b702ce4ac48ff8e5e87af34e403a8113010a0f5c98092fe8e27436c0f48712a60334e40f48075022602141eb923f845a41ce73590731bf547fe39f822d0f8b07a47358e0f0e6248fc12143d7a6124acc9848e5f02924c043e29195074a001c1eb8ed88f8b1f148ff5309a61208b4985cdfb029638a2984c1490e7e08b48ffce6b1c1e353e18091fe8227044c6a74f198292053c0a68f191ffe044405483c703220762983c1e524da1cac1064d679ace0842981c2d305e94bf61169096a5bb0674041506988863e92831d063086241a296bc5ad03c1467614292089e1f0f0435b47138e263b4239fc1910e7d3ab6756919d1e1d47d674a919d1df5414e0cf80f08e7f0f1c08a81d8822734e48fa811287af07a41eb82ff1da23c7c389d19d1e4d044e69c80750e26498c14281e90226029404f80a91bde38a40a6817d0e7e3b767078e5f0dc63b746fd473f82fa4b72089c28503d2044c39f902d9c1e397c772c6e31bf6090c39e91f11d8e4b7c714473f9cbe0a1439f8def1a3e38a40a6820f044e38ea68fc3b503264b040a48d1f25751cfe05a8185050a07a438b8ee5030a4b5c0c98293092e020a089c1130e7e0a141169053205949be2e185d6a0a70534807473f850a0eec116873f232a0524816c20f0452414a39fc19307760a14317820f258249ba317c149029e076408c8f268227044c39f8113033a0a4c0418497050a4bf40be81892052464497484bb205a409481185e7242a1cd43b8862f0c9e40aa97ec19d05264c2239fd303045a1cfc149828503d200fc0108ee525fa4c248fc81a11f4601fc14984ab093a3e9c98390f4a613020c982c49725ad4bf639f92dd850a4b72977c66122f51cfe0be81851eb5044e39f811326054bb61cf83a106de4bb2089c19307764654149816b02260c6c1b2839ea5af0a140f4803f004247e239fc73f02924c14960c28503d2061496b473f8e7e1f160038ed08e2734e414281e9007e008403a87c5014a027c05480ad1c3a39ac7148def1dd239f40a6871304864bbc0d892190dd6495c263804a8f8b01d43e2926398ca3872926c3c71f9531961168fca8f8b34e403a87c5249a498c6328285041e08a41169052a4df08a47b552638086053496080091c51493614281e926024934735919d24c6090c6fd8e0f0e764bf478f524d850a083c926828503d2090c39d922f1d0649bc089530180860a140f48149029e4ac473592bb04861cec39e87530ed61cc48c28e0f032204340ec52b1a6020a140f482430e761cf4917876b1d0646541e391851e4d3a0e11692b121751f1669c828503d23a0c3e28ee90267090c39e91f102654c161168f8c8f8b3a0c69c828503d201d43e28e6b1bde1f5493182430166383c39e8dfb032204343b58167230a07623e2ce831a720a140f487c51db2498c1218e950e76044c97ed22f24dd1f1697e8075045a3a0c69c87c502ce4bfe86d81e91ddb1f540598f269d0701d469c828503d200fc0108eed25fe3ba49828e6b04861cec90c875324ae1cc424b8e0f0106067c740849d095639f474193078cc24b9a982c007260708b47685301845a436a97fceed1a720a140f4803f00424bf4735818704861cec90c875324ae1cc424b92a51c1d4bf669c828503d200fc01080071db2061c121873b24321d4c92b8731092e4a9474a4eed829234e43e28eed1dca37ba776c00700124b02774c18702fa4062772c0071c52003c0a58dfa8f8b01d414a807d050a07a401f80212602077c77285ad0f8a39ac7418e81030e12ac8fc47c580ea0a5403e81df0b5a46540038ed91dda3ba474a84ab0f893b9603a8295007e3b9497f80071cd64bf47415301878e3b440038e5ea5ff00fc76c8eed25fb061c24f91f89dcb39f40038ee4a5f7198c35b52f9810e49b297bc0810a054bd605491770a054bce2d681dea30b0e941e3918505fe3c7c95852f18af61ada977c2870e2248c49778003048540e61139038a5df061c09852ed85ae0d92944d28920ed4bae1c78082a5d30a4c0d0929683e706848c8412f83ce08f409781f2a5cf192432385c50c511d8e2868762a58718d40415289845a01d20b8c19d02e149be17f90baa4a30534013520d897e49d28c8c2a123213b862e186289acf48342084c938b8a17ea52dd22d0361133e89f84ab227501d66c080751acd083e12e8a5a80eb49bc03a8d3904fe133c04a8c931f863a740f4825b047a1cec9158ee11e021b8c7a8820f1c3a03ec936420f812a3f0c0f4827f1d3a096c11e822b1f76) (ReplayFast.packedGroup 6 0x3cc03a813304de3c04926820f03223d4407f8fde841f3f2c05481d90292059c1138e9d041e3eea137c1051fbd04ce03a80a90312132c03480f30de61d9c09982931bdd04ce03a806909960624379876704de0f5c099817b03220a140f487131f1904ce05480f303b2052409990da87af02a4382807d02f606440ca83d7257a3e4a1ebc28503d2008408982430e7648bc3668fa31f4a12ac2538fa71f36485433085df05a245b412b82271f2e0f5c7b5470581520a14079870482670a140f4818702651d9e14281e907761d9a137c07500d2132c0c486f3015203cc720826e8f8b005411a47178d161ada137c0a901e6371c38b87c502f606440ca826f21b51f1607981d90292436c0f48021030e044c3ea80b521ea1f147c6849d0a6243e238bc28503d2008401f8e7d02f606440ca826f2222445424e86fb24c208f40078ed9044e097482e426f850a07a4010811304861cec917826f0e2d39f605482850e0b07640a481670e0a0a140f487d5048602d439d922f26023a5410782271ed5371e14281e90ecf0f1c3b390da8de702a40798e811b8e06443798e1d85260eec8ca46f39d02371c0c886f3015207a401080f321b6061c08984971c3a39f40414e818de603cc95383c703d20084740817b03224a7414281e90e263bea740ce7d015203cc0ec81e1253205242d68e811e663d1479f8187094e044a73ec0a901e601f414a81d903c205242d68e7d1d0302cc08287d5222539f67998f471e8a061c25581128de702a407986f31c830a4c1dd8def832646526e3cdef1f191bce37990db0152390403e8dc69c8303cc37990db1c3a07a405481d902923bb270ec1e9050a090c39e876b030e0e941c282ff257e4aba6f7c0f71e4d1bce379828525be38747cf92090dbe41a401546f3850a07a46f786f31e663b640a78705844e1c12379c0a91c3a47d439f8149044e1bca70ec0f7250d37be1e380a901e6004c6f791111e66442c07b84371f2600ac0c880f10dbe0bfc8fe90ba9bdf0a140f480f3030e371c121807d0e761cf40ec922f23e209bc12091e69b8f0a140f48021030e044c12184970e7648bc13780830322065438bcf9f093a3e8a137c30121750626265828503d201a40c4826f1c3a38a468f87171c3934e62be86b68e2f0a1400780151bde1c5c71d4d1f9c5205f46fd930b01ea3b748394c659e4e403c08190f684df01d4034826f09951f1686d90f521d6126c089426f801209ba38bc14d041d09be0528c65045a09bc149900f24b605f498292dc84df4acc97f418989960a140f4806901e601d4054826f0312002470e8d1f0e2e34e2399c29305a11c5e14281e902f606447078713816a491a0c4c0a9050a07a407987131c3a37ec38b814920e60eec0c981e10b5a39fc74080f903123b7238bce5f01521cfc38b471398ca03cc3898149045a1f1497f4713815208b4399462f800e1c4a137c0750152132c14281e9004201a4079862f0012387473e826f1a3e34e60ec814902ce37bc1078e3b044e397a68fc3bb1cd61d9e3b391848c5f01d426580690c5e397c03a8069099618bc7e5807500d2132c3178d1f0292496c0c88d3905260eec9764d39a5fe132a68fc0f301521cce00387130776064c0ec462f8c5e1cc61168e1c8c5f0f1c31780a9050a07a401080f3045a37ec13781d9029241cc77287179c1e03e473f426f82f6064c0ca8e6b04de3a02382ced9041e4172379c7d51d5a02cc1078e8c8c5f39f411690f4899701a49448e4109963fdc083908489974a2472080690996021c759921d221d132e83b807500d24a24720921d1e2a003c759862f02921bcc84086e309951bce143820f207118be054873f09973dc407f908484df1274089411986f20bd2089c03f050e47e2034c0751a72044c0428069023209bc724808f0126021c7ff90ab1d7a3f0c265903f044e425a265c1e509960a4c0c99299214e42c421885e5005a1cac94f44cb83ca427c2d88f7d212e06446a684ca8b630c043988705041909be03a92fd0233044c0338069010a34e403a8119011e024c043826f1f663f7474e87330b620a4c0c9929924123f6436f802d08623f822d8cfd508163d447e5819119d2132e1e3811525a61cfa205c301016242ec38280e084df044c08c808700d234e413792090dbe00b49348eea84df003c08981191a7201d4317808f00d209bc81592d9087a004c80f426f8126019c034840b1e4e43d403480b3004a07a403392c503260eec149808503b2077c2d885b3024e4b74271806304de1c5a205c2930326482436f82271a3e02cc01684cb2532418c1498193253207a412186f30e7648bc90a92670816111489744cba5be07a42658f9e9a3f064c1498f4125323cfc016842f1e8518be08981190126023c69c81e900ca01a4010862f1e0e409405982430e7648ac91786cb005a485420e840b0bbe353c811462f82260464049806500d2021469c80750c5e347c79380b31b8d3a0e1e683c50d6d371e0f4802104861cec915922f0d9600b490a841d0816177c6a790ea9a3f01a468f824183d209043974d1f810a01a4049862f00ca347c0598dc71f26019c88b8013221610f48474dc783d20084121873b24561d4c91786cb005a1cc490a841d0816177c7cd8d4f895e106a68fcf331a9e3bea317c1e922223d0405982430faa1cec0a487530e62)))) (q (q (ReplayFast.packedGroup 6 0x4bd62a592f381824b6a96fc0c325b70b7c3ae92d98fb61a7a96ac0bd05bd4a8e34992a2a5a715d47fb52d18a324b2e16f875d0f494b161a591868e07128438146dd860e1a7c36e87da9fc31a2c7f052c19eb6146295ec6db0a314aee35a83d8a2ab455434d52b98d7a1a92959c14f1d514ac60568506a55f11ac23785711dc94a9e02084a30f150cfe14c819d06ae0c6c8db839901e20b641008373067e4a7606682fca52b0244049904a81cb03fc072528d81524a2e0c98082a51302a4943c19501054a0e873843721f949a6147826904992d7e308860d16bd2d66303860b0c062d62933c55311f9498e30685d322a7454c34e526183f60bea92dc5790e7f143439f4e8ba29608ca3c8c47508e63a2a24dc6590db21f5a002c7910009104624d842b0de61042926c65300e9491e23a804aa47f17c410c46fd80f20782024d24f0091031621d8515005e1bf4062523d8d1e48ae35d91c4847b09f40f382590479487625485e1081d482e169837905ed48260cc835b05320e62902c35b236d47fe1678774a3f30e2c16b835ea3eb15fc0308178a3d712fc8bd51e7a5d216fa8cac7b70b9d462e1a38724a30b07d417a513d81a20cfc17b513b8d7a1ada897c5750d6d445e2ba8522a22b148c33e85d6a2230a641d0510f8a1e148a885c0a10a0d43e635c86b6a1d71d7416e50db8ade143c29250af88ca044a855c3df08fd429e3db85cca13f0fac23f50978a1e14a2847c33f05f942162b88061210304ec0bb507781da41ce34b853ea0e31a5c19250698d820b2c33350638a1a149a81fc6c30b6940e605485b5032a464a815c6bf0d6d40a601c812aa04b1afc27c85bea04719f480fc5d90032175a7fbc50d0a493f861b886b69fbb0b4c17c4fd987fa176a7eac69701da0c927e1c24923513e9e2e186229f4b073c1e94fa38ae211942b14f9b8ae63e6a7cfc69701da14e27cdc13b0ac93e5e285869e9f270fdc2eb4f8d8d5e19927b8c03908b53d6e3d187d90d3d3d4636082cb07b13d1e14c839e9e8b1a1c35b4f3f8d821ada799c7af1e331e7c28c4f15835a169a783c3df0b993c0606a85289df7150c28c8517016e0f7c0bc84950346130c2d34eed8a1e158a774c13b1dcb14442b242b5856a4a0a76ec36d0d6d3b6634f8ec9928e0eaa756c1cd037a020a752c0d705f53a5606585249d030aac1314e7f8186056273ec34507b139ae33886229c8319c43124e1d849218926fdc5c30bb137be124835e9b8f010401d847c9a9b0af41e84d1f8ed61c7223ec4d108f9319601e803b02af06a40ab476b8fa61a7a3b3c4b10e8b13fc041473f81ae149239ec29906b648f239dc09d01051cc68dd80828e5b15c42b4471381564bca382c093010e0244764470387ba10c420786f3a51600aa317c19501564a522dec091087a00aa2dbc5c50c45132e2bc8178898b1644288856287af065c09f43298aba0502137c07b00f249d42e28646848316f435685b6841f0b5409f41ab832e062608880f0830f0e9c0c0802682d7062c18080e0822714442b685870ac5039e0c7815d027d01d612c81e7240901a603a806901ce41c497e8e49022642bc7ff4113a12e4bf4724816b0226021c0078ebc822705ac05492fd1c923f0c6a6800f1d7a061c7be86e30e7e3c7c78c909f02d20bfc1448227207e079410681130e5a47a424b86ed0dce012c0158471083a131497a90aa830f4bf495c8e4882d74bf43a28e48826705ac35b4113807a0084144818723d5039e03484cb01ce044c047808702663a9400786f31e0d04ce0998189001e3b420c4c1331e4e041487b4133850a07a4099800f25964ac474a4133a51a0a14120411380ea498c08980e7099601a403a81330312019c14281e9045a38a40d5826f1c1e1b8c1078e6a84df08b49684133850a07a468f822d18c9044e0998113031104ce0898fcb0226039c04284cb00d203cc03a925b032238743178e5e825f064c0f0411389960a140f480750e6204bc958807501ce132c14281e900d204bc0c88113045a3b92097c0e700ce0214265828503d201a40798075078e04bc0048e0f016a04cc0c9826e826702d414281e91cd60c04099824284df4b140ec41898012397a099d18b0e7504be097813301f208b473f4133845a383a097c22d1bf5044e04281e901e60f1c0ec8149247d039e03481890266039c9058fb281cf04cc0c4806904de1d9c03a80690996062409980e70e26041c88983290e0601f438981071dd207a4010811303d20a14121873d0ed61cec917922b015a0f5c26786610e0a0b4412b913d044e4854833812f0c0a00aa389c28503d2090c39d922b204e40ac222802a8e0b0e941c3470381e61c0c77481e900421c14089871301f63e8c25584a71f4e3e6c14a929881cf04cc7748069099606246e3819f01cd324e3248c930c8d371e0798dc70e0703c417f82850e051c4e0f482850e263d6a194c32904de1d9e3b386e307af403c08390f686533ba41948dc7033e366c0f4802102260f5c0839139093a44ea6e3cee901cf1c1496d80e68fab17a42f6868281cf07a414282430e761d4c7ad80b50602039a194c0f30ece03c417f83291b351d9e96d8f5b01fe409a382d01901f63e4a137c26f02021bce08290268d9b067418983a087af409424e902884df4b54783420f84861cf43b5838682670624265828500d2) (ReplayFast.packedGroup 6 0x51941bd817728be0a3c12a546588c204e4030837b03ee09e415f9284a8c703044625461858609e289dc6852275517e00a8278a8bb01f40f0450b8a161a82a15c57128563b92a2dc3731e7d516615e8278a8af251c8e6545580321252a29cc291806269ca28c54325bd513e20082050bb551360c78082a897006413c54498c162fc2a23c1f90bb951162a0854316b5510e2a0854316c951060fc85d8a87f1f4434d543d834e233228dc0c30a3550ee1fa8494a86306a40aa542ba85650c2a1cc29b0ccd50de01c8122a86b0f5c29c5433852e0952a18c25500fa04faa17c0c325974b2c28f542d831e077aa15c05f0ae211841b6942b285a02b40fb8278a85b125400c9427857e09e22ccd4270b32167c684542b848a04f404154298536191aa13cd050b3a376aa12c5410a8629029f3c5430a8a22c29c1c60127054d6e2a8935aa77312e49f343ed87b60fb23efc08b0fbd08fe047823e8823024c208440b8316102a2d8c2890b614ec69dc93b0a66715c4999534b8d124d2a5afc60316bd4a36149928ca10b0dbc84252338d7e48ca6bfc09d1afd46be08091ae89bf025c26f47cd812a1f32a0cc5732831117e24c845ea7cb066c9f253d383364f4a9c9c57f272549fe0ce927ea27b0dc489e54238c02173a91fc29f247d50860d090c29dd315cc7744713832a1c4a026c08700994fde16a93f68abb066c2ae472586921c92194c19b0651187630e91bca83f0a5c126541d849e506e040846aa83304ec2b35417827650562b2868106c9504e25f94118536020a8dfd1bf05bd503e26885a0a81b19ec1af540b83de0992a04c6070d39501e3e9869ca80b073c99f5403807e00ec0f7940184ca4ffe3a182cf05b94ff616b8322a7f7161c2da53f9a65a3c7a9fbc36b06bd4fd633f85faa7e704040c353f185aa0dac1b053ef8142018a9e7c4b90536187c32253a9897e06842ca4ae58c1a181c57252b3910221fc2a3888c9f6b4f3c9598fb4a42b15d429251ad815a02a412046098c1e18243098c0e96c32d848d647c196c23a1c3e08e8896c348549d44b598c02183c3068b6096af2d6c5ac8b56a323026c8c853ed8a1e15929f5c19b027d4fa6360866a88bf0f6c239845ea7cf187c9574049810e012493653e5896e157c2ca53e38af20dec8154189861e06229f0c6930be9190e0ce83a08c8319040408642a7bf09241384f0d9e3a37dc1148f0ca2fb0a0404c865522f94f7630193dba69e1a723c7c5e70f1d4f662bf81788f5f1e7c3d785a6a7af1b6c34f53d58f3e145a375c6eb0ef6117a9e9c55f02814f46339866f0a7d4f3e0a8814b1d411dde3d98776a75b19e4340832aa71b1ee49d6417f89424e32071c17f0162038a9e6c2ab075d49ee0c5927aa79705fc01353c98ae2124252dc17f011e296a9e3c67d0a51296e07d8a5b24d94f1612f804c9e1f0f2478753c383ca08329e0c36f02814efe33d853ea77b4ef472e843b21c14ef621784211cb51b6e36d8516a77710b421c8e6ea7634ec4890844522454ec621d93b0a7731094218842f22514856217843108564502142c285242939ee73d84211ce94ece9d98e78a76f31a42168c60a43f487c16f53b582760b5c1b053b39ce6108c74453a7a74e1a829d8c43d22694ebe2bd902ca75b1f5c34d53ab8eaa0b7a9d4d3a90882110c89a53a9a262111489953a78fa21e7c28f53a58af614aa9d1c6db0d354e862e085d8a73f19f433b853aa73b1a2c9b8527b851249ea2fec6c1269917e62fe86770bf14e6e2bd8ff6a73310948725397a69e1a829cac4650c454e4e0308494a7234904350538f86de0e7a9c6c3dd08bd4e2e3e893898eaa0b729bad3871cb91b561b7937487df0fbc36a86e0a70f10ac21b90e0a5731a4419b92b8a70b030428f5383a1d6173a9c0d26b055d4dfe7b78e3f01f63fd29bec50d0a754dee73180fd1c154de607a8e0aa6ef4ddc07d81011ded4dde78280f71eb147d61bd91f4a6eb15cc09d8172a6e703049b9501d860240729b9c2df059e1ec29b8c37922b14dbe2e085faa6db187c31085f4a6d70b5c9b4c36d06c10c6e1ac831b028e04fc16c83790ae605e29b3c1e50f1f0a2c94f477f8afa148a1f6c49908e6117c1f6877f0f1d4d9631e85c50be949fe14e927e8913122423441318166053c098455d8aba051a9b1c36f22b14b1e0c6828d07111f7e13e92c6830b06143ef5361876e0f0c1af535f8abe45e29aec57108c213129adc1ad1d921a829acc4e70b694d5e25c861b08d54d56756933ea6a70ccc1e951f986d247e29a8d35126a622140608974a6a702f406188f8a6a322a44a180bf14ad4d3e85387d0a69b0da435b534b8a1a4d2634b8682a34b1b0c8d253478d220cec352451b8a364d163d293438eba0b829a0c6970a714cfe2bc85baa67b0f9c30885cca6774cec3dc85cea3af475c170533b8eb20b8299cc60f266f0fa48535335868e4ae2999c46509254cc62e085d6a65f1e5c3dd532d8d2e14d2995c2cf05bd4ca6356846309214c9e1bd806104e94c961518658a64707ac2e750eba1d61ef2990c75505c14c7e0fa82fca63b105c2fd531b807208e298cd09b1dae096c85f531786e20bd2928c17d24a14c560f782e0a62707541ec531189da16fa987c3eb0b994c363d18516a61715fc248530987d6145a982c2cb0cd94c0601c92ff882e115a97ec6330ccd)) (q (ReplayFast.packedGroup 6 0x558e20b8458aac30ce48ed555fa5b21a7c3ae87d105ba1e7c0f5851707be1772aaec3351fa9556e20b93e0aab31a5498e5557868a04aaaaac1ad075d554e0769082aaa347e48da93fd87164ff2aa7c00d046555360ff85dcaa972e2c1f28b54aa87550ca9c55498a86151c2a588d8aa8f15fc02e8401293955162a1854716a9550e2a2854916a555065dd854d168d54fe5dd8551120554f65528541152d1b6e36d86a0a84b3c7c8b74a3d947a2904538854114bd28f651e94250a9a28ea51eca3d0a8e2952a9dca9b0a8e2a4aa9cc90f11c6150448052ad85120c0407b809125593e5e7cb85a0aa6f0dbca9783612a6b064c0b95533874e409aa98cff5074e4132a97c17302ee02740f0549da93a124aa96c2ab075154ae147824eaa531d8c28455278afa032c29553fd8d2e4ff2a92c57d2059543e11d950eaa4702dc96d47578eae0b72a68c38b23f21a5ca68552187d62e8aa8fc0c305bd54768df815aaa37030c0d482ab28d554660238c7ca21f15bc8875517855607bc97242b597d2541c15a5515802e148aa89c64b0cd154462bd805d07fe1252a87c37f06c551a60d49468aa1b10fc21c842d223d542e33f835ea483490434f550985ae4d2aa83c56f0a1e148c00b90daaa0b02dc16f5503808e055aa80c6930d0553fe007849494930f7c05b8528936f292402389b6a9fb0b5c1ca835ea9f712b425c8668a9f302dc86d54f78ade143ca7ac019002a14a2982c6c126091b5e36b869ca9e70e841af54f185ae0d9aa67c6690bf2088c22c530d8546533a3ddd30d0f7547662bf91d8966b0fac1f48b34a9df030428c54ed8a820fa428b50a787d6429aa2dc21728b50ad615a8be8a9d7093c1af54e9817e22caa73c66f0ce217d2a66c5772999539627c866897432e843dd433785ae47e41c58691066e46d419154e38352279aa70c2cd0cd9506e20085dca3ab0dfc8ea42b5856a2f4292ec2cb07a1495692a866c964b497433642b5856a506ca708b25134d53861b785710276159434091b0a9bf10042ed548d8cfe46c2592d41b0ae2523459254dd84260c82a6dc2d729af1a541934b25964a30a45a8c6b90f7d2c9654280c3283615c45928b5109de535aa6cc5112659535e1f9849500221772a6ac07d03b12c965928ee9134d52be0f7938ba7161a7aa29c2cd01052d961b7813b295d2c96a0d82b5150a15c4a298b65164a30a4342934d164d2d962b88c15141607bca6a94cd0186535417180c328de0fa45b38c03245206a45b254d58d7230a2592c6c10d722c92a29c571291a1a640a49452a9a346d4a6854d38086056aa68c33327f9533e0d183aea99b13cc2da54cb8d020d9a947c2cd251d532634984170a69531e2778664a83b144429a532f88fe4cbc2e8541b97a2506ca0b941d134d53160ea85b8a98707bc16e54178ae60dbca0b541d950a11ac25684b9296e30a4a0e94510d7e300a5a8cb51258152fe1f5946f05c552de35c86648f4351444fd47958f2a1e8428e54b5a8a22fe2394c4f90cc907c639481f0a95f159433986b6a8eb12e4041546786d20b5c1c58360a8b71a549fe5439849e0a3ca1c541d895a12e4332541b856a5072a06d3430f794efe16082708f5f150c96045618c061a6a15ac7af056a0db4a23941b0ac2529499693bf0a6a0e84a065447858a510a2b0c6810ac246a2a21c1f704e130061f5946697431e8c28f47afa96a2e843d78bd097431ae4a6147afa96a1a1ca5b82b528b62a14a3a8ba1134a030c3d794b9180252fc5924c01a97226940618c01035252bc5b2c2a328d51ebe34394b718021b0459294470352510c5b283e5099a1ebc28f5475a96a51d4a61d4b9058252baa3ac2b5296a2a14a2d9475134d511e1fd9446a98307ac16e54758d5a1b0434394b71dca04b459380c328ea300aa5fc2c5295d52f611c94bb800e09e2a5cc5c1288152de35f856d1db919ae25684b90cd552d65e882b528b6269c60a82b5150a2e8ca56c3eb295952ce256846aa963180c34e54af8cda199c25692a0a95b030ca55c2df28df51bc3ad54a9858219b2a53c3570d05529625a846aa8b70db42b9813b0aca19cca2d8edd08d61afc03d807f00b605dc0ba80c703c150ae0fc8270a77f4efca1554a385ae0e5c1af53bf833206749df8364a8570d7c1b1867b032e14fa15ad42b08c215c41b69415027a0ad4a50c05f04e94fe69fc853ca93f06a40d28906a8b30dcca2c51d7a3ae1a7aa4ec46f095a1252a1ed43d12b9526ea4d8b4f0aa6241aa4dc54d0aa2236aa4cc07f074122260d488889e0315ec1ff8f00a92f0ccc190549581ce16e2a2fc0ad28bd524e0cc839ea92313c4041548f8d0a1aec35b5253a4a61a7aa46c4f329171afc2da548981da14f2a43c2c104f15216306869ca90706e40415481842e17e277dc57f0fa21f643cf87b31df551fe28e87a30f752d462a1854716a151f633e86770a6951ee1929479832e0502a2bd4570d3d51de0558508a8eb150c68f9430a8e71f4434e499b8186266aa38c0c30352056aa37c7a30a394d169a285189e630e5c1924f299e62194c7944349837e0d241e9546d81860304447542ba8562fa25b0c0c328d91f065b087c0a8db06a4a35c2df23fe0ebaa34c3af128f251c34e5283a506398a87cc68521f1519635f85baa8575194a154f5b9eb6147aa33c5430a3d51962b880611dd2) (q (ReplayFast.packedGroup 6 0x1dc63b8962b8baa407aaf1d5d50ad21314863c19b01051dc6b19866b1c260b3400982cb0572408c9d085d90cee08640068017046a1dc432f92792c5a14d23b8c6770ee241dc33190c7233657c4aea50c78f822d9a83bd62d0cca575425685028ee30d34af186af1f1a58b4b1b466bac661ab42b9866b03fe0b3400982b9218e58ccb1a86ad20464e842ec85c32c5a1dc493c932c8ee31ab481186650ee2140c97190772bbd431eb1985730d5a431c335c66b2c12458e0ff93a0a18f0b3400982b92c6658d42b986ad03fe003412693a122c60864b168235069a58e493c864b00fe58ac86356398bb219dc35690230cca58de9718534ac6b1ad435682cb1f2a01e403b81cb07b2489c1ea56338d0e586c7098336aa7b4e2c5354a91952254f2a2ec07928b958c60c78146ac5f00540bc5513abbe465ca8955d780fe577caeb562d9676199425f864aac57045429e5629832605bab13c5030cd157b616b95ecac4b032c0e485b902de157429256238c7617d2b10c19322212dbe2a88b6eac3f154c463561d8b0e4de40b085b8a6f3161c7725377a6ee38949bc8df6ac370dbcaf756199502182c52156178c661892b0ad41f2b91584e3578178a133426485e825b1da958462ca93e52c1f06841b054fba0465754a7d846aa09b1abc3334eaf9d5e424c765825d20993abe757825904be3afa757ceaf04b641029a4c5112691583614782950c49582e147824caafb01dcabe56099f2a57cc33350c7818e575a335d0c70cd611a217bc2d505ed19ae31a866b1f4d581e0cb81469dfb065c0784e138b86407a6ffc199028d1dc62bf85730bba199433380ad0a0601fc00b95d68edf384c7848dff01f63bf2318c6310ee21dba8b1c5c30c4a18a431a84689ebb0b1413c4e13a196384c0808f5ca19703d407b8e2c9faf408473990cb1e76458c7eb56058726562aa9dc29904a92a46a9d854d1521580e0af816502555806150864aabe312ec20d50c78b86431a54bcd4f24f219a2549c1390ac92a465488a930a862a5a7cac66d2be2199a79acf951e6957fe14885f6a18f57dc7d35061a18e418412c90a2abfb01e403b839eabf742f482b8259213157e621484431cb957de31486370499275e4ec854313ad57d64ee89f90a8227b2af9c07900f6192aaf8c4b30a052cee258850291b3236446b8551167523662a5854311b1576e14f8218aaff576ca975543899a169aa9cd5432a7255fc5dc55ef8af240aaaf1c17902ee06e40a35545abc65506aa29540a1074ea42ca819f210557b634b91daabd7018498555e981da0c82af3c0c905f954f6a9e8a9eabc72db45eb854118113e56af18f94abcb437485e83a72025578e07b8e6cabc303bc83955df80f601fc0f05483838a520aaeec193073d576e0ca8172abb315fc24955d7828e05baaeac5730ac551062e19440aba71334aea55d18a8e2982a27c58f01de14faa0ac37b0b860924312944f2ba204ec2b9941506c60a840d092ecaba3574cae855d587ca150489255d384920dec03081f904ed513e2e182490c4a574cae885c3289d574e161837b027615cca0a81f306c5574612485c32b9f18a431284b908d14bae1c692eaab9b15e48d242c386f601541618274868f0d1c354533b83de4cea933c8a50aa628ea44ad2670a8e152c44a526793ae154c44b4b41ab960cda46fcb410a8e152c46f4b41a4ce2d02ae5d5b517d1572634985f6ab8f14ec82985349b130d346c455c5a71a4cf2ae1d5231fed29f6301860d14f9570609d8568ab7f01e403b83a0ab7b08dc00582309843181461053538d86073c1b7838b26a556ce19e8f50ab0b5614ad955bb85260e82adcc1ef22a956de0fd82f4ab5b0facad655b3866e56cc5f395b58b0e3ba2ad9d23d066d56c650681ef150d1e6e779825f20dd1e363c6879aab5f1a3491555ad87d22cda271c4f509c6020aa46c57d0a490cdea4683371829567e2a888f8866f300cacf8681066e56ae2be80d50a490cde19b95ab0a862f42ad5c3372b0b5614a578a0aab531b0415d83d8ab4f04ec1b055a586664972ad1c4ef26094976360925cab430dbc09d8ee90b264442acfcbe92b070dbcac14337866e30a2acec3451ea1566e20b8450ab3310642ff55618d2e5582acbd1b50465565601c8456ab2718bc09552bda57a1a82ac8c0990ca60a0c8f15383859a13f43344b3187d60fa459851bb80ba4f6219bc33717d11bf606082de866f0cdc37e472583de4e0a19bc725066e1af41b7813b0ae63ba428885910b2615a407895912376020c1c68363250a0d1c1e855918d1e529429d46fd8dfa2fa2ac7c3e916f156361559554a3830d2c35347bd87be174237ec13b0ae61bf477485110b2211ac2b446fd8ae604ec1b78ee90b2646c416b805d2382563437e81748e931d243de558d818e01740bb51ff8fc647fc16f552787e2549aa48c4e1292154de09d9536ab1714e429d84bb0b2956260b9800f02e9561e06092caab0b2a145f4836f05aa560e09d91b0ab03134478a557f8a9e2d12abec07f0a0555ee05581e12af301fc283557781a6081c17d5575802605daa46c36f17d204eca46557386761a9aab8c21d0bf544461b2911106c155be15586588df30aa415286f8a91b523480f556d851e0d7aab5c4d11f2d47061d091c0aad312dc23555678986160c2d045c18b82556aab2c6932639) (ReplayFast.packedGroup 6 0x19cc33784170a7603ac01c9563096603cc20e80b70d0a1a24b2696f32dfe25f42aa877d0106139c3728085177249b40d48c4eadff02dc20b84b32c9a5bcc061868513595bce35886b302f25bcc04156fd8572084c11b56fb8d621aacb7d5647ac8e1992b7dc4f9207348cc81c9024adf319bc355867300f6104c27491930a69247e342868b123e030453f56f78c765932b7ac63b0ccd588e35886710cde1aac2dc87670a62588ab79c0a101361162b78c6b10d5613ec0e985beaddf1a5419556ed8b8a1892b75c18f25015ba619e925cadcf1a241bd8d388ab7156c23756e58e5a4fae9f58562adc707bc8ab56e183d6455a98ec21726395b7e2bd83fd0a45591e25f9646a8331194a0c56dd846208cc01c834cac1f066cb0756db8a2211a2b60d6c124d95b663068990adaf14343b856d58d1215bc35b56d38ada15e40a056d18a1a3e7ab67d2d30aea54529e9c24906c60d7c33f93d30c515b3625f937aac2f1714b0b56cb8afa14a2981c32f26055b2631985b6ad8f0a6cb2643ef8c3e093a1edc3db08ee0fbcb33c087005555ce14d82549e130ccc10b82309e070f9c2e64cdf8b6a02ac2dc4c7798ee337c0a88c7498ef053c0a58c769d23088cab9414d9d223c0c0a68f088f8f1f1c32d537b8542191a3a8c7270ea1395e9bd810701f63e3a3a6c74d020e03ec7c3474d9cae3822391c74d0e4538fe71f81072ccd395e07e8e569c7f38fc07e8e04ad8b0dd40ba56c383320d6c09f56c1a4d60ab2b5fc0ad0a091e2e144878a881f0f74250840ead7b01dc03f8504ad77011c44f56b98da61f32ab9c31f062a0f3a348c6912ae55ade0c881e0a2d3067c8b4552faa5e06440b94c0f814607825f8cbf1177a150c60747358bc64d9c39a87ad0c295ad6b5a8b1711aa069c4b156b5ad6a263c0d28910ad6b06b40d4888ead6712ac24f85a08613007c0108308ad63001c11756af88ca1cb2b56c0ed02515aae048938100555aa60e383752b395a9e29a853b033e020c27e803708b15a9615c82cd0442020c31c85f6ad471a3c35356a18cfe1762b4fc3412d295a761b582faa91715d427c948aad3700e4ab1569983fa4e82b4bc60d22a95a560fe91712d27005c17c520b81ae482aaebc67d2bad5a462b990f8ad1f12dc234568d8d0219ec29c568bad1622642a1889693f327b44fc8545113d5a2e2a8854b13cd5a2634a96878b8a17dab42c6b50a495a0e0df8393079d59ee1b8967aad030b2c36093a10cda199c2ec85dd0966170c325829f2a9d59fe19a81c7079d59f619691d0acf70cb4981567986e60b1436083d4a217121c8854e1f8122026470f567786de0d8433a9362aceb18bc2578534ace7092c1228336ace3063c055920282db063c09f413382da04cab37c3db0d9d47de0c991f68d8f0074363440d89420f74206423f8b36060c11f566d832204540ed43b3877e0ecc35b566b8c3e50a2b34c5c30c494fb62b793ecaccf03ec7b7507ba0f60c0486e5665812200aab31c5c51c39598609d965f8d020d82a9bc5732a6d1e3e1b78360895312a40f2878eacbb187c235565b83de508ab2cc5512c91595e04781af245a00ba920c1a30a864902b2ac3450251594e07b80f51c5d579e36082c50ccd37be1b68deeabb33874124950a86931af41a440e381ea038aae0c0612bb156ce1bc95e6a80b0dc4ad953df8ae6570274ac57d1d294f163619404a32306848c8537986da4f7a045c08b278935fe1db8d7e9f7f15b49bc42f786d60bda18dc19706351e3e2f38fbf0f1d5946b0d8336a80f0b040fa8238a30b0ddc8c247c7a80e1f1ab27c3770d6d59360559238ac9707ac2e94ec99d921a72b24c0bd25b5591e14a9288964b2c943325645807203b409356439e56398c07b8f8ea8c30154a30564180fa01fc323416182c255de1bc81fd0bb219fcabb4161ac6a05829d9d3b1276558fe357866cac7b0c9410e832aac7703b47cf96398d0241c2b1bc2b90c7619a2b1ac4012a9958ce15c86370cd158b602b849082c305841bd962b83f20b042ee9609802609e2af1c5732bc553ee201954ca65b19fc33b83248cd7170c20185d68bab47ec3704161aa9a005c0b085d50cd61afc336916322da408ca7d85ad265953ee0b096331c2619ac35f866d09d6199c8b1864b002601f4a7d816e8bdf0ce4af445d58cd61afc0b0866d002613ac33396331c26408c3439609002e0034b13834d046e08e414f85d505b2192c2f78682ac4f0dd40e784caac13005c33586bf02c219b40099633039213fc2758e1302de582403e94fb828e161ca7d5609839205bc2bc86bf0106066c2dc55d78ad255a42b250779c262fa20b0c0170cd60b3400995d7057215e4709902317d241dc75681610b12159283bd07702dd575e35f85791e89544e0898be8a0ef15e409c808309d61624a3247718d2e03b429d466b8ee241dc709866b002607fca8955d58426192aa89d1632c121abc3439635001a005c11c823302f20ce41099512a0ef1dc48b1866b2c66384c00981ff20ed49260d0839ea0ef0ae416682cb2046176433f800d002e41dc19c80ed20e257740905077a0ee197c32593572c5a5754aeb5077a492575caef961320ed492628180831f1a49240bb47718ee219acb1586872c6a4e842ec85c32c12004c00680170d5e08e41198179069a08640e28081053e589ab1ac3751e7d))))) (q (q (q (ReplayFast.packedGroup 6 0x1a24471842d087e111421c8c43168654e427584ff09e610146d48c5f000e353c4d296f3185f5bdc5f58082934b322c05b86b3099626925a1cc43168630ba621cdab001a319a617c0b700621aaca298c5f18c212bc8b6808317e318ec5f5c2b90ccd2d0e3438689006a317c63384f70809269635886ab0d0a16e467e858f0ece054415c86670c6e26924d4c07f0d5612c48c9477d8d0a1a24aa240858efa0214471c68516d902163be88e1010a1a1c34285411836238435886ab0d0a1a2c3078a87180a030c4d481c90b72161c5f548e18d0e1a1434488e28efb1a1c34488e10efa18443098bc091c31a1c2a38b5d0c1a2daa042c687010a2d0c2a3854b11c2183446d4b438d0e1a243be891f8aa6184447c477d8d0e1a2459e860d1685021634386850d121df404288e397862f4c3078b44810b0304042477d8d0e1a1448c89250c1e238a042c6850d1622c42a48a40809f1a1c342868b010a1df44c5804f17e230bc48f4bf18d0e1a143448bca809f013c3be898b0d561a146214a8386660c8a538c6850d122f5a027c77d1316013c5f88a711cfa5384b79866f0ce601fcb53877d0d6219d435986ab24e214c40cd85932c1e0684ac4832b150549c673e94e12de619bc339807f2d4e1df435886750d661aac29c80ef25ba065c1b095891dca2a0e9f385152bee112c9388a82abef00cc33886ab08b619943368b2507ea0b048bc95f6ade719bc3398195032214e2a70d6f901052fc635886ab2df62fc46198ead037a4d662c6935898671ac435585b90b7e163c273498b8d0e30cc2a594e12df6262cb60c9132b3f181c48b54e18a96150c4848603120d30ce343868929c25bec5d986032b3e2ec25d9cbb30aa223ea617cc3314f218045434a838d0a1a2c1a68d78809f2a0c209877d016e1ac434386710cde19d435986ab0d121a2c33982190066013c04180ef0a72066c0ca85932c1e06842c7817320e24d445f882210cda48a4333844b22f2192cafb8257185e4f9c28a8c5f1ac2365c67e8105050202441d396c0a7cf1a14344868b14be240405e897c985f1a243018ad11213150c2a58908809f02dc35886870d6639f45f8804f02f23ab453894e11316152c2a1890694e31a1c342868917961a143458c3327ce29c25f8c6870d0a1a243459351131630bc4468aad92fa03044a5498ba9c21834301898a950719cc33785350a76067c3be8671155a00dc04184bf0b1a12dcb7c8623150653845f890538a86152c4864a838d0e1a14344868b150630cc5e5cbc317a618045e54c338d0e1a1448f80c1124a180448c4aad8ce619bc29a853b033e1df405b86870d0a1a2434580af08b2020cb5384e701565bcc9a88aad185e22344be854513192ab630194e117e2262e2a5891c8efb19c43378673082e17ec29d8535042e414a042c6710cde02143be8417042a17ea3bec08513161df43428c248efb1a1c3be8c110c1a308a3bec6750d661aac3be498b816e591404286ab0d0a262cb78860118662ac415c86670c6e2ab2621c2b90cce18dc6144c35838e555a619c41d0072021413d80f32dfe0dfc616802d0dbe48c4b808c330bc6082c6218243053630d2b80c6710cea1acc14f829706be189457b56ffae02178cb7f570198660a7461d56ff98860a8461d56f18d0a1a1c60d5645867259124c5c6870c06181c4c585432de25bec60c56f18d0e2fe24c5c6750d661aaca70877d8572199c14d82a10c6e0d7c57b4085807202bc05b80850efa105c01c9453015e1a1c04196f11cfa53842a18bf117ea180c4c54bf18d0e1a1434486070c1a2fc2a70c6870d125384ac9c6070c1a2ef2a70c6870d122f265e086031791514e337867301d614e40ca81229cfb1aac73e498b882e00e405786b10cde1aac339898b0a7203ac041935917fa39f627e94e09317105c05786ab0a62048c0ca862f2512020c33696f117f91df601c80af016e19bc34486730a76116407595932d4e139c3be860d1cfa262c2a1897a9cfb1a2c73e8543018629ba73ec68917a91df634386890efa2f14343868b0a86030c536477d8d0e1a244ba8543130d02be3378673082614d42588458810b00e405b86b10d0e1acc34286890d1602145e18a790186265ca418179024603ac0278082810b00e405b866f0ce602143be80af082e14e409181950d0a020ca4193831cf902be3be8413082e03ac29880af01064e0c617477d807202dc338866f0d0a19cc29d853508b203ac258959327c25a9c73e4085810a19bc35586730efa12f4b7f853901d602bc617899f28a619b24cfc4fd010502be33786730a7203ac05b86b10d661a144cf8601010602bc05580a109fa05e44d440af8072116c35586850106004c0579483015219b44d440af8d621acc3428179015e0b344d4499f8cde19cc29c80eb016e1ac43598685133e020ca41804f02f15bfe3be84bd007202dc35586850a62048c0ca964d2512520c3368e7d8aaa30be34286890d1630bc3008bd301862a1a617c6850d121a2c5e580c314fd1df601c866f0ce614d422c84b10ce619bcb5386488aab267c30089a8810b00e405b866f0d0a1a2c33984172ac614ec29a84b301d6564c2aa80852c9a252c2738a71035230ba2aac0b70d0a1a2c2aa8e7d01861df451a5593a9065bca73ec9610efb0d14ac945558d661aac3428689161218bc94b8e7c810b) (ReplayFast.packedGroup 6 0x106c10c82ff01de41c4b1e82251c3e01d40f38e2701ca3dac82e90490a72419c0cd80ff24363eea072c41d02f600ac46686df2462480426e823d1efa388c0728185031e3f1226ed007032a46320f3ce491c1e079c71d4075883a19dc33e817b008237a403a84dd003e079c7278e431c96391424c8099050214e4726917d0dee06540cd859f016a385a0f3c1e70e0a38440c28701243208f4728828704851c160cd918c89bb38247034075808205ec03a8093093200ac36386e90f3a137423a870504fa0a0475c801321391c163828013211a0a1c86047059d6e0a1c762407580ea02443828013219101d60158e1900ea381414390c49c331b9c36986df240205ec70c909121423dfc0ca819b0f9a06147d74e0580561b7c91881e7048537a620e8de9252a38847028f6d20be412c29c906b033603fc90d8fbc9c0b010424c8e049c43388481d82812079388613e8287208938160bd86c69bd301040bd8e331c62381471e8e3904fa007c24c809923c6004c6f44e1f87be116a70cc041212242d4850809109460a043634e119c32387c03a4e099c1238847084e278122024c8684e239ffe23347244e21813201d2461c17b0be20a7c25e864d0c963b84314867d0cfe19dc20d8219083a0bfc07790712c7a088419c8333044a19b48b68539032a066c1b388c31c423fc47138e3a9c4338847248e551c4638a2710c8cd1ffe3d4c81390191f66401c07f921a919b023c01586df246248049328f85047a3df2461c8cd118638847178ffd2e264012717c08f00561b7c918920124ca3e0c11e8f7a9c43411c7f7905b1ed23ee471f921a9187230c7108e271fd63eb47a98ff5012203fc8d14e27811e00ac36f86e724021b4c9328f630f9a3d9a710d03b20823fa47b08fb7012a041c8d148c39c42230c047802b0dbe1b9c90086d324ca3dd43e68f789187400c7aa90010b9603fc4614e2183ce38847a9919f2e263ec2710c08f1c8e01d401788c30dbe172c90090d701ca3e22466c8cd1c42389cb378e591c4638ba713ce531c46389a710ce331c4238fc71b83a7117959be0f385cb1186391c70b8e03233f010400f80b5030a467cb374e478e9a388e04a8074919b393c7188e471c4639147038e431c9a172c1d380fd119953a6691804f194516c60f285b09a8b35142f185e51b8535166a285e11a6951b60278c48a35304f49f8501d8c665a1a4bbd1a903320d7a4a2c1c10481221e44389770182251250cd46d29d225324dfca19137e07bc5514ffb9ebe40747fd571785825c560f593789eaf03dc2054f539eae3d4cb89c09100e921fe9d9887eae2318dc3334fe19fc20dd406d570f83f60be2a35c0bd28d55c3621a9130a03f407c20255018a1a5402b85c44b0bad5c262bc81c920495c1e3568490ae0b085c11b5703808e31cab80c1eb27153ed626885a6829b3ed40a656ff83d64e82b7cc6c31fc137b61fb902c8903011c2404de9adf237a412c8decadf3096c12e8e32a7eb19ec9fa4d4d86e63532a54c6af29515a9e8cd8d4f09214f1e2bd83fd278e3f62b52c36d04d60a4c1b281990105588e23085890ac557de1bb81f504e1567605c82dea9c31ac435585bea6b331b49ac8dd28e93099c3a485d0a8a70a843125275897249d2026d24f00994c76338866f26395116355866ca7cf180c48e53598856370253eca7d14ea181c53b52b3812602446b45289a4fa17da108c1e5042149c609d9466a1d743ac2e95255890e02842568504986730ccb7981cd191539f60e785b89ba309248fc4c8b8d621aac9ac80829887263c0618a72985f1664681859b0b3e37425f8c01308ad2fae34386850d1629e40618996809f013c6204b4f815209e25a1c66f0ce614d259fc1d52b392cf635886ab147707044d2c58f0b71259633786730a71247e4c680c31771238eb79866f0ce659d404148db8d161a143448a3d0d0e57d40f7877d978651145fb442d8a8e10b2042cb4f288a2cf2027c04f010a1df246bc6ab0cca495433786732326020c25e8534885b15345d8408591ae013c04288db085a10fc2228439123e310a46dc8d7009e238c04286b10d0e1aac34488db0a2a2cf430189a5167e25942dc858f17e21d9a4b2c4ff09d61aac0e08c2e91b7236c4d2891f8d0e19bc344867309e610146d48d79123e16b408a8538923f0ce41a2864d016e1ac435585b919fa14c40918ccf045a038c3338d610e0e508436987cd1b2d236e343866f0d661aac3448673080e14ec29a80eb134a13fc27987670b5a101415c959d2c4633f43338d61053e05c46998d970bca0e9c59148d7809e238c042866f0d561a24339891f11b2269446b84070a6a163c2c387670572199c31b8be891af013c471891f010a02dc34386b30d121a2c4d288db0a2a235c59e8a3b0206041430180bd167e25945a184cb000e313a5a1c9a509d61aacb7996f717d63ab24d2c6b10d5616d446ed2550b7e19b42c6928891b7013c471891f010a1a1c34484f3080a36a46bc88db0a96040c59e8cfd0c062d0c59f48db809e238c3448687010a13cc2028d79123e02dc35886ab0d0a1a2c45188db11ae180c06188dd2566269462f802d0dbe48045a185b919fa14c40718cce968719c433786ab2de65bdcb528666934b1ac433886b3000e08940bb81792b92063cb7b491f8d0e1a242a3891e91c7021434386ab0d0a)) (q (ReplayFast.packedGroup 6 0xec00e808723c138fe2598e3ea4731a4c29d52379616030c4b146f7abc6119c04185930ded48b61b7969084e709e4139836d2ae548a6259837324ba3d440558f58a44f005c0079332a43b18a4311829b0c91486eb23866c8a4715ec291521986720cbc06d51df8a1e5b3a8edc5b5284a16e28d1c0a903c1467e34791c0a2fb5034a1150d1853a0862864c50d218b54547fb50c187160b5c7ea50518a223e8a81bc1ef23293d967b0867d2d5d1d9e15d86c11ea51cf681b905106023d92137c2a10342430413786ab0e7a43143b385bea18b12fc15090c10342431486483750e7a56a491b813b244d1cf613782a10342430486290c906ea05e439e90d127ca44be00b8492a1a3138ca70473d84de1aac0f990c121920dd415081a1218a12fc86893e525ce1cf4199830aa1a3068415084bf0b0e051c1ad846925cd09be15081a121824314864826f074604ec84793a88633183c3068b6c86170b241ec426f8542068486090c521920dd40bc838b1bfe07cc79f826f26920c6418580090f89432615081a1218243141cf813b27520dbc864920d0d7e1d9ca7086b69be303ec07e8df0a1930a840d090c1218a0e7c09d93a9097e0dbc0bc835b21921714314846909c6005c24a50c98542068486090c5073e04ec9d4836f097e4decaf7876729c143160ba96c5271d43062b98579275142d607d93caa143143c23296e494b30fcc2ee48ab80f25352443c88714b202fc06188aa94b323ec05e8a58a13b0274031509588ca46cc00993c8a12312542b8846f091d423e361934ca11b45e48b28452a0bf1efc1a6505d887608fc9168e42a0b7005400881768de71bcc2064e2f9c5e525a827c1d123bd412e19c8213072257a2824c58d048212bc29e5047868215d406890458a4a1a04b875043a54258041af504186e65b5281ed3eb256940ee0c78140984315bc5f44c0dad6a07748094b578d26085c8ed95e901da57b434085390a7657f425d81a101060a4c0188faf045d1226314827709721222304cb570c123084308860b181930863048c21182d40662c586f6984317243048c208ba7174c308938ca00f1ae49625005868256ca801c24906da09da32bc4d10cad3ffe35f91509ffb1afc8974ff183ee521a7f7c0d31d6d3faeb64961722f24db27f4c3fb2a993cc607482d71e613ef631996629f771b04162866c9f7318dc9614fb786e2423a7d9c3712cf60054b3e433185a60cc406682f89f63105ca404a3b8d5e1ad451d4faf802a002c0934fad882e4dba7d2c37703ea4c0a7c9d3c106bd25267c980bf018225227c9c97b017a29725d9c29f28e924264848bb29e8312dc9434ecd9e823b3475882591d813e2627681e28fbb0a343ee4f8586d20f4a6fbc2d7028d23a6b2188e91dee041470548e981fe03e46fb48e791ce23a42a188f29f071b0c1ba8fa49eff51e48384e799c2e10dc73c4f7d86ea0da409f4f7b831e076a72bc0ad230537a672b8de89ef31434b6f4f758d16593a7b6c3f127493dae33b8f929d4b0de47524f69adda09c431593248ba718442e94f67849218a27b1c0d929ee3ada7b0c4650c51080610080d905f534e61b786891a713d66150928a9eab03cc06d93769ea70dd41ea4f419e82425412e904e9e83097c12d90429deb1ab4b094ee1833258a25afc2950cc20b425acc48729652d5e5ab8b5f16b22da2762c6410c9212e43144eb9890e018a75bc2d52d391bfe37f80e0847b00ac36f923104791cae72a849284231cac1084e8f8e7a0f3a746c31d043139662e185da9cab14142bb85089ca710c490e4e5183064a9a722c0ad1c890836180820c9c9f1d941c347a78f4e16123c1c78308193936237846b0ae21592725c25526d2093a2f5c5eb0be61a0a724c4b90c364aba723c49f051a483a722c2952471390e0478107005d38fe33085089c7b171430f85f69c77110c71cc093093a1b1a71bc0930d8d1c263ce87089c670ddc8e84e3181524a92717c223079d1cae395802a9c53000c1064e27812600aa2adc4b70ab5388e24194b29c430dbc9ec434f869e0dec8db4e1f86f601540bc4e19859a19b405382389c2f385c739842b2249385e20f84251d0923dea9c88d991b255242a9854d11ed01d603a85f124f101d62f8829f097a192c03a867d0a2218a470b91789107220444185431119385e2778e1187ea3816019845a80eb17c403a81a1247e12f414f864b072e0c640cc8adf0ad63b9430d86b126912ec628685389123152c2a88bb08e0b0b04afb407580ea1c14355865d112203bc91f48918be212f414f864b0c36466c702923f0d2e0c3434188912db5383e1d39000912308944484e0995d62bc49ee8afa9c0f2b5446385450a963022702c5f1233600cc2f8919b053e0864838845b2d1a0fd42c991789bd3404c71280ff1eb12c265858b170a862cb2549c0ff020a041c77a497786da25da44bcc57074e3172382c5f100ea466c3828593112d27e65848961018628d2495d68b13f1233650c8902918714bc29986828e0b01d42f8919b0e0a225e8bc84ef2452088c448c3f508b51e463c88891126203044954891817a02fc4d84791912e21ec06188908e0b48fc288870181de4d0237bc573152513762bf848c83cf1e4479c40e581ca3d0423b8e8e81cb11e42398e8c80eb17c414f84bd0c9a230c32f865d0c9618a433e867f0cee) (q (ReplayFast.packedGroup 6 0x3ed40d4839d15f95dbe2b9976eaeef010c11d8e80aa472db45a6977714865dec5a3850f2a464852bbdcb4d15864b0405b80c3018225a447281c90da95de6a838b46aeef2b0c5a697771ec73d8c5a3577795862d9c5b68b6b2eea384c5ae577586325a5c95e81eb016e3ada38bc36b0e2d5dbe0699774ad871344bb755ad8ae211947b096c30acd2d165a295ad16b55dd675b836b0276416a840c36f210115862b08603269d5dce2b685b88d4b0d0c3525771868a0f3abb7c3eb1b59473e8e785a6ac6358c40bc46ff81221bfa394c6bf0e515db62be868923715dae30696e2a34b15d48d256f98aee5be290bc1eb27113a9606094aa9ccb1b04b874ba18d860dd490b40d781ae3a9434096ca8dbb3894732859d1cc106de06f818d0db906ce2a580bf1741019e0db80670365099e0238266aed3160435b576781ae5b2abb2c56d2055425e2b79096aec748ac33c9214aec307ac6fd575f85aa44429dac36f27695d763408528aeb707d4752575983fa37eababc3df221d1dde1bd806104f10eb63bb83aca0f741ec7c755a785aa569abaac6bf1ee95d4e26187c6aea3183424d574f8aea16d2ba6c3f724dd5d2e9ca867d1f455d2630085ccae8f0dac7ff57458aea4092ba1c0172ae95d061248fc306c619fc16b81a1218638721aec68306ba093289ec1d107b12b2e311862905360932560d13d0d020344ba08526957f2b2c55f84d115812b2e26684d715955d0606880191f6d490e2729242ae7f0fdc8e286ad22295cf62be852aae771aac33357398d561992b9bc64f0caa4362b9ac6af02e55ccea198270ae631b0c2dc572f8d82199ab96c4b52db55c368b782788847108cb865135a25244d420f91409d3b00ec0208e9c9bef37dc7c98146ae570db41af57298aea14aab93c0cf0a4d42f6883865321795c9605483bb05a1337e66f8538ae473d9c25c8e1cae43301c615971f951251445ea571d86024a4c14087530e9d175676385d52d0d5c6e8a58624ae330db41248274a63f0ddc98f4f939f260d9ab2ec4b92cb95c4e0cc8359027d4e0604893810b79142603b807f0a11559e8d995671f455c3e34492f0addb0da41af4eed856a3bb2b08d61123195b962a3854313b1434618f90d0adbf144429c4f218c12441278dcc731e36096c790488b9292222c06188aead9f450c32890d4ad3b3094615860118355a2e5eb85451811281e5038a0d0c022802b43c08f020249b2b41c0ad0a1159f62bb84f32cd559be34081fb1d492e861f58ba1261d59ae248801309193c0e3028f02ac9f5b7c33e8fd8ac8f1abc1395643816e3fdab14c5470d415896268865aac4700e4b56561d81da0ce483852078116481c90943f387e649baa76ca630a86294a9d1c98f0a8625fa77cc611274653b243eca232c8a21f26fcc3f31cb1038e90080e284e707e416085dd0cce37ec00982729be7163c3804a5f9bf203fc77c40fd81fa37ca466ca19119a297c4bf5613848e189ab08d5f1273d337e2dc81150322337aafbc63f0b6d578e515895b01862b523a8c095055a1d440da55158a1a445a8b7d51506da2b7a66fccdf03b216e2556c50d22de445a52fc0bd14c122c64588aad017e02f452f48b19202223406188b0aa2b1abc35a836d2a2a0dec7df858702da16e2ad9c1eb2b532becac8caeb24762bc2a8ad54d06da0dec1bb9591145654545715591aa9a0db41bb8afb2b22436c05b8a2b15c64b6c2a888c6ab231ad40678ff6a86b19fcae44f5f8a223efc2c394349e173c2cb298f5eaa9b1abc3df4b6f8a962dbaaa4cb8b12e251445bc55398a2250b40ef85930ac954564ad8ad528a22beaa80c75b0e1a1ecc08584430b4d21f6a808955018221f2a80c0c3017a22fa4c4c2b312170afc041488991122c4c4c481a51215234648688d10352222aa6ad14b04320a7cb3454cd978a52d44cc54959f7e161ca4a52af8ade4aba7acc0ab1eb1413e1a2904e841b0a2410654a18d1254029e9c36d27a5521e048802ea5af065496b546186ea5182865c579219552062218e269c7f02b471f4e7d8d8639f2820c6c1208108061bb820096bf02b45af52cd8ada588a162c2c5259947de14991f6a21712b48855475897259aaa27c3352d053bb62b78eeca077057481d542b8a1a5b3aa08c4b72c214c4628895e2a10712fc841522f893e564288fc5792c49432e357961c9ebb03e48654e7986e63d72714c697289d2d962bb93108f1b15cc5b244db8c4618a425e941088bf128c239859d08be1e3426d47538ea648bc714816a877b0ec41de86b69cef157c8cc4e6f85360fba70bce6f1c2e10bc21384211ce139be73c8e6f087610cc73b4e6fa23e11047374e799cf244829bad37521d9509635f94cc911322240d381ad12bd222644488ce94931a843e887b725b629242e6540d87d6150c9cb465981a23fda285c5510a164772316c7b726790a9e153862d0cb14fae15184c30cb54f2e20e85011b9d4f061ae94a0a453579c9148fbaa71f02fc28c537b86f643e29b7c0cf07f2149a99fc1ad0a8a168a24dc49b0d39470e2bc91c2a64b12fc32352c5882e1a4c2868534a58702fc95e4e7d8af239f20f8c1f10ddd4abe8878e231dd94a9e0e4933e9eb312cc7ac51dba3b6445a7fec6891ff939e673c9130a52b0dcc15e942aa517337c28285b4a50f43448a5835ea4cb1014009918ea3c3) (ReplayFast.packedGroup 6 0x19f42fb4bc1a5ea2f02966c5890ac64b349e28467296530d601c80cb18695e2e2be8ff6a8b70e2c199945aaf13077467c57819832181cbc08c10af0f14bc34157818c260c64bc08c14af0b07ec1f05501817a540416f433183f60cc2bc1c6130631556610b9558af03085c2e29558abb30db4aec577f89e61ddc00c9392aefb1a04780430b83ae0c2abbdc2d5173307ec5cc50bda17a43f28f6c0b72d9506de0db91ecaeeb0d14989577185aa0cf48c2575b8a964b0a67ac57f19e95d1e16f8a84a9431714a505505aa0a4b4aba0c63320d1476e2ba850d23b64b4ab74c3712dd15cf60ea9770ad63161cb6f56618d263faab18c6bf09e656b62bb85be8e7f15f439f55a78ae63b92ab5c37b00c215fc0ba5535842a0e8aa85c2bd2d6251627a9c6c3039e3d4aa53c0c3243d4c4e3619312a8af15dc7ba54218c7a18fc04145b78c7a4d9425a85b6a7d751e41954c79808e31e29e9c62f24354d6e1a29228a6ab0dfc9ad518185464de2769c1a527993b3e03c918088ef01ec03f81d888e711dc769847508e63b3a769d0e308f23b4223bced321ea11dc872533bac6205da2aec55d27894cbe9f59392a62b0b54bad474d8e9a4022986d1f5261a1dda948cefd2a5d48b60cc9534a23f447c06580132e7944ee1649290a1f3075c0415095813e018a828c68b2e8d395e0f592649b630b541a0918499ff01fcb5e935499eb01848fa93932b8259c40bb4cb38a9630f2646d16f00c209da61ed0a7287d2db60508504863355ac18c474986da5d0237ac3ff07390c665a6950706310d4633f82d72842189218ccb4d0a222d9c18c8b4d06a21194b648b6316ba2b0c1ce83df0dea2d445b695450ac11bd65a68b67215e0d421ced6af027a11948d984f724863ee4125862686b75abc7d1846506b6189c0f984f700a64f221a8cb4716ba2d3420283510dea14441ce46f596720fac5b38b4d15861ad42b989690dea15643a48b6b8492542c7b346f5969a15cc4b486b516ce2b0c9f883631486092406189df28de4c521cecb4716720fac61e8b6715860e7437a896927a61d264ef8047191a003c0088cb31d6e56b237acac306322d9c2fe8b4d06de04ec91695a72c365d045b69545148652bc4ef439d95860c6461e8b670bfa2bf45a68f9b0ac615944b4845d027a0e745aa81a919fe077c04e80a9191a5c6402389de873b0c6456186bf20563b741b589df1486011c0f7932e86a32d342888319169a0d442b68b510de90d461ce8969168e2d7459c83eb169a2b0c3a4836d06d60d444ef8a430ad2011c0f7845d265d1d262028b4716ba2ce41f58c3d063240ac87c86f5880a2d1c5ae8b3907d630f418c8b6715862db4aa2856116c61714b0b8693294d0e762028b4716ba2ce41f58c3d06322d34561922d2c3655146d84319969a541c18c435d8026004472c4319aad62d342888b6b168e1d245ae945720a22b0c5b3839d169a1194b3093d313be25a42c1831906ba17145b186010dea290c061933a8deb2b0c5a68b670e92515c5b58b5516ba41442c18319073a1194b3093d313be25a42b8836b22762bf484a81a905561bd472b8cf486bb5abc34284650c524e54125835d097e1a34324566186de59849ef431996aa2d1c5a68ac316da551418c977527224af452181a3016e030c36a8968a0a32d9c8288b4c8e932d342c38748aedf030c95e474996d655ac3a4526586820f823a4cb4d0ada2d9c5618b5d0e9211947d185670cfa04f4314824b09c63d8e93291b28e932d1c5a68ac316720facbb786bb1ec61e341b4836d06d625a457e89df14860aac02381ef0e915dbe59c8b6d063259a68a9930eab5b030c5215241a41a0d6cb57439d969a541cad681a124822d9c5a68ac32cd2170c1ce857108ca4834bb79394aef312fc95b439d968e49045aa839d16d62ce428084d11b9e15148cf88e4ad871e7c28b83df24dd59a6ad6924116ce2d3456194570ae21194906835b256948362328f610c4e171490655ad969a541c9208ac3169a2d9ca4794572ad7384c5b35523a046158aa47cfa3283219f4ad6545796ba2d1c5aa8b6b1672140420296c29b632d745a38b39080a0fac6d85241969a0e745618f6306a23efa7b1cb4d077f15b4a47439d969a0e7452483bf0b0e2d321dfc39d169a0efc524d5072a890efe5a69779169a15b41ce8b6d16ce2b0c289854b11ca14448578fbf02263e7c59c813d06b6119c94585370d8656fc86185052cd209045ae8405022a0fac6bd439d96da0dfc5b58b67169a2b0ca918b55073a290c1df85831ec62d1c344856f248225a45248b5d28ae2bf41d9934d07724e2c67c81eb25b6054472c8013191129265a6856f0a1e2db418c8a48a4832d345aa85831ec62d1c2878b67158604ecb57956b16713d8e5a68ac3258202dc061896924821b521dfd52316aa2dac5b38b4d077e2d1c2878fa3167214043b5c4d11b9d0efe1ce8a432a462db45a68ac3258202dc06189690f1a1b541df86c4873b548c5b58b4d15860e747b181a10b062b0c5aa8b6d16ce2d343b597750f622d74a0785c3167215c423293951ec25dbe25f835b256d0e76561836b2a462d545b58b67169a0e745a3850f1f462ce428084d12ede081cb6a83e107721b12bb7cb6b16ba0c646ea439d95862d345b3976f12d20b54a918b5516da2dac3b597750f622d742e195ad1672)))) (q (q (ReplayFast.packedGroup 6 0x3ada849c3190c223052829c3412f0923e62a9854711f140e631c84190bf1408ea5d82329fc301642484f9f802258ba707d0a31c1e424a7bed171150922b616d88ad25b50c4611c831104653b56060854b23ad38a62bc86c32371056e08994a529b1029e0538e1322c6056c6f9c607183d056e0ad80a71c26309a5b8d053176e154447f431d83aa4c4c1e991e70b710c36186831d024d2d561bc95ee936f100c88a48eb8a1a37ca0adc0a703fe029c0ad91630d7e17746fd800d11d619b4333823309d65752475c8eb02b61afc05386651bf658d42ec93572a2523ae05382b9059a17740ad9163204613ac8b68e290105056e0ad8fe9014d20f601c833904711dc6481964912fd175e1fb85d6866b4e2c53040e9866a0e4c074832082b7029c326869902c2056c4db877116e23b547be96b511d658647cf88e5107a25a45aa883f0f313e7e3058921134254045ff4f7d814e1a64a7d88f69dab0cbc169969496e31b0416590691f2a384caf94771814e056c8118f9f2be21dc25b1d56905692bf6abe91d2952f004413a42bb85760f522ebc5d70cfa5c9a4f4c4030bb926deb1a80a692eb12fcb0048eb9646182c57e489b80f601fc0ef415ba2c6029e5b1942b2f022d8c54b815b014e5e045b18a9709f25eacaf695591a9a226c19788eb12ea152c5e24975af663b52475cb63152e029caf6891a91374d4406d8c73113623ac97a897513d2011c5b848eb936e250a44dc88511d6011c44d4d4d8026347e003845a814f5e045b18a97014e056e2bc84f90d7e40e2053c0a70c062a5ca6d8bcd29b6180cbc08b632f565564af689a1141224845ce81a5017e152c0238d1f02b52d762a58920814f180c05394db16452a5e54b8d4d0c162d726a6d4db152e30425d8c61128912d8e5d88b6317f1303606790da96c73534606860b1762029cbc0864d164221bc4368b6312361e6479889988f33154434f87db0ef21f643d987d10e3606b48ee85a724a60eac24e8099031a0a048f1879924ae011ca8191fb02b602ce05981349e670b049bc4d4d97622fe45d88b631a9a22447994d4d96c635345d8891b178a4bcc53d832f2f092d8e6a68c0d0c162ec4bc08b6316b9241e4838f338a8623e26a6cbb115d530365d894db18212ec605394db0c062ec46a6892117fe15447998f7d15020cbc9058c0c9efb536c053860317623534799892117fe15447988f51ac922682799cbff164624840d68551179a4bcc540832f05ee02dc799933f0b0633e45f18ee903b93cc628695aa9a9b180ca6d8af097632a5cbc08bb116c70ce401c96fd0d2e5914798899f16c52ec6bc08339152e00e4b7e80a700720ce4b2296ad2bba58ec3178b63802e3dc254bd4db10ff180c3088b628e8b15b435b40a7af02029c18fc369071656920ebc6c10966198427e944d07a9029ebc086c1014e0c7c1c8839306660b2c3a28f5103ae020c275866c8e8b0b2cb1f906909661d1218fc0a72f020ccc165972f2f760f3c25980ab0386020c14f95bc814f5e046a6913d2f86536c34c833305960e4c1c886c110fe19b434b84b30106029c70c823729ee0c7c9d48bb090ff0b2c360866d06660b2c1c983910d825e942598f5911ee020c1ec80a109ee029c35a83751fc2101411b831f0ede3df454b814d10fd353689e97c32f021b0419982cb24ba35341e797bb06ea02ac0ed81950322525cb1c941f00ea578289ec3352f020b2ca2797c301da412cbd6913d0c6a2bdabd6c6c10966593404180a72f5a3862be1d0692f014fe6286902d1fee45b49fc57c183760dd42b981392b115efe0dd83d2af7b0934313513d8d820aec041963f22795eee360963f07a15ee69a881ef0f215ede36082bb2dea020abdac67d0ac55ece4cc8a03008e2e52bd8c6330cc95e961c98391133f13a44cf57a3aa9229421cac395072e020abd0d16f04ed5e7e35f85a90cc957a62bd80cf07fe14aa8d6c6bf235a13fc33655598d7e5562a6dd781042e536c19982cb0462002cb8254db842e5e04bc994db0d2a407454248a38a96151c451555989e6509490d9630a9b75e04bd195e92ab25e04a6d97a50aa25e82af4d5592bd25e7abd7c6ad0ccd57a6bc095e92f47536caac97a128564bd4bd155e9aab25e94bc094db2f424bccbd1850d035a085c34a901d184257a4bd38529002a5ea60048232af4f0064aa755e98546494aaacd781042e105c7d897a927ea18ecaac9083010600dcbc084fd08b1420e2c78593210555667d8863b2ab219f410b97a9082e5784041928f006613f4119801908a9536e10b80ed06725584af497a729b650d4018863b046a5774bd6c01502415e4e10b86952f255eae1609232a04b15e47569024af5318e420a85f8af4f0ccc165970500163c22bc9c2d3065e5e4abd2cbf90c222d52bd1cb470c222f12bd0c91b0c222392bcfcafd0c222c82bc9d78506460c9c0ce924b2b795e06bc9979d2f014dbe286936eaf3b1834611c60318455e4ebc9979c96af0ce45ab579daf025e6e3088318af330a04b5557978b96475aa3dc2d7071651eca33432d865a482aaf6c0ed067200e4b5681d503a60704bcb8213064257b49258236af2f139c041979588264722bc9c417042e55647d885c528fa4c94019829508ae5e4600c8232a9b3161ca6c578f86660b241e74f8587163e122c5c56d0b7e16e42c584e6af1b) (q (ReplayFast.packedGroup 6 0x9ce20b869304e5034668f80d092b3075c09340d181a240140eb895915a65d6c4625005868229d60eb8d9081a31cfc0688fb301a22b0476a412783ba222468640d1a00a411c0688a75024e02acb4d50059daa1a541698217065e0c8c7d896cd258937ceb9b96ce98471b0c73e91c30b1e163427d84e725d60adc7a94aef95de180c5744b99882e1a4c80244158ae6016c84041d783ae105253ac34120511706004950084e748e45cc41d783ae09cc2e08df32541267650c899d0a862f22270c4e12f29081e6118c1881af081c06b45c194ea17049ad94daa7cf4f9c48b5501802e4bfaa69c69f24a61f44151871b29a609e27dbc36b2b6d03360fd80cd1f6d53de1ef8f70a9b70fecacd4995932a181cb6c54d98d8607545b254cf801a558a45bd6ff271522d645b85430aa222d2a54c0071d1526765fa860317f926564ce860313294d6e14f856aa543075c6134f7d83aa555a568c373057a5dd254dc1a70b4d286620b83f52b2915ae2598646882b075c613860d1829075e05384150ad61c140eb42bb87ee17720ebc56b082a09cc05386990582075c7dd94a91431075e13984152f5615ac0eb84fd09d22a6c360976d26b60dcc15d4a9b882a45bc7be865d03ae10542b58ad12daa2a6a861c27f2d553df620a82730ad60b040538699209a28660fb8a189e0b066486147358b961cd254bc60315e1075e20a82c703ad2866b6e8335a29609c2163c37b00b63fc20ebc1d7082a09cc27e82c72c7e01447f841d7882a09cc0eb84e91f760b0456883350cd212f48e441d7882a2b4420a827303ae2a5c19a48ad80be09e219ac273082a5eac2b59497066a0ddc456433584e61054bd5856b292e0b040539443066a452c0fa90228ad709cc20a916f082e00cc2b5433584e61054bd581dd0d320b04053834d01b652f40f583352d6a28647824a9784e61054160803915ee0db49509443048a020c54b864b0cd25ebc7be94bb17d12a5e20a8af706da2a5c13954c797a22a14a8f89a6a97704f49e085670d02583a9e0c13d0ad14a8620a8af706da0b0413984ef0cd252ecb0092a106c64f04b9554bb84e613bcb4d5091ae6608ca54bc039082e15ae5f88ff083af5eac16083732bce3eec914935b0d82568c19e82bb212218ec54b957325d659e40eb819526d20ad434086750ad65da254bc373152e0b125f0c28327010aee15d95e695372f743018be0920f06ec4cf4639859648ca20ac4150c72241a4dbc57d136d22de45b854b1535525e484860311213df6a528e2308ad105613984151efa1afc27c866d0e522c9425e94972be612fc03f82cb03b20902a4bc4f9239151265e2854b12352d765ae8bcc9efb3df448353a997fe1544490533f97f2154448d4907882a241a15dc64b2c0201f415d41278682049a7bed4fb1efa4bce5e88543180549765e6854317fd3df620a869f0fa21e7c4838bd10a2e14644d383df01863df2483cc1f0c063052456c8ad150922464488906a4af00e41a29025859608dc10c829f2e5d0aee36081db05753b962888ee50ac60f5ca52853c827f066409f4f97a3963b5634984170a1a571a3dec1fb212517e62fc94a51f2d18e6343965115ed10563de8ed504e613e4b1b90250c721054a67500586f2401491c80d305f548e634095c6a4172a9c2a18aa0a1270de406982fca1235edc31c90689f5b06840ce853c9f2f158c33c978c9ddb01e403b807b03960e8c3b34ed58f7a353619b8af68f7b1ef413980a715ee347e16a836b2f0a0d0420b91b11dfa48e4194853c824f00e4068812b024e06440ef4c1d8a9625ca605d405067a5ba4165819303f608c41f095348f7b09cc7f487bd15092f1ebd787690cda3d641ec47bd978e305450581ef29862fa43ac87b90f7a443a5e3cbd1178e2a125fdc34526352f1e4d3951f01862f1ca37952118292f1e139876317a22a141398699178e13bc5fd8ed527165564b4d888297f709ccad184ef2d36029c34c834d2f72036c6564bc7950a547c061875b0f462f1c1ef851c978f09cc2778d1f09de125435694c70c72424253ac6931f59266e9f78d4c84e709cc18c470586ee1c140fa82c12296408a47dc0d925a509ce13994fb25e509ce305827321264bcc0fe91710bb20f7c33f969f1336151c2a988fa93371a7c3e8879f0a2e2f1a139c273063126462c391da84e7182c3099093183a09cc97989910aea26da4c8c60b212626442a68bfa932309cc97990930c1626445cb8bfb099a3e5c57685831dda2f824c8cf7904e70c6484986130c1630744cd90930d32302c99f86bf0c16184453a899104e62ef253ac60b0c2209cc53a49918d7e09cc2a3860b0c224b7c4c84c0ba752266c849920b15a3591cb15499b8632424c305899b0a8e2f1a4cdca850c16184c8498c1d0c161844568909324ba1afc4cd857906de3d14605499b9336182c92b499b8c16424c4cd92daa4bb182c5689093066e482caaf8bc695a30c64849860b24ba151c56853a98d324cfe0b092f38c1618448498c0aa4bb424c92e8a290c164e2c34f81eb0fa217743cf83df0a2e495a92ec60b0c22302a92bd093178d482e305861113222ef45d8945114e9136609681588993169c26c84c923c547ee2c791daa3cf57e4730843121d9477686d8bdca3a713fc0f951b981b631ca849d163212544f61b48b3ea22b151c18c50a383f6) (ReplayFast.packedGroup 6 0x75cb7189f291d75b8c4e3465981922a1410183370cb1080e0eb869d0fa21d54a1389c68193035c4ac80c9040623ac0eb8a85243e02dc9cd4949ac86487a101c0d712b2032410188eb83ae1a743e88755298d080e10181d70d3a1f443aa95051509080e06481d70d3a1f443aa94c711d6080c0eb869d0fa21d5454282df016e48840f580c90fb21ecc06b8949181a0c645ec8b7b130206a42a6954292930fdc2ed867d0a4d23ae064865983ae1a743e88755150a0b7c05b94c703ae1a743e887b721b6418c1ef85cd17b9080e06486591292268c10188eb1619252606b89491b622aea4a4cb130192257c542945112922c1232ccaff01ae2c6c32c89a3208e2c141f581d727b5268e064895f150a075c90f80b701862c3486d8b048cb32bfc58d80d703ae2c4ca068b05129219642b78b0c9293075c542921f016e436c586441587ca0c62064c0d703ae1a743e887550192105248ac5730276575a064c0b701925d1a20acaf7082a2fa2390c4d10cae3ed4a07865b2d660a0c0c1872091fb151c61e48ef80c23bea475c56d0b0e23ac1f08ee491d715b47df81130b0e5294772853d03563ada467c1fd24c9232e1ef909691935a7c0fe96a0918b1abc1b7911e82ab07242bc837b00b605e206bc92301ae152c5e880d70aa2154c6018b672a2a0f7c2ba8ed51bda0552444c8891509229e4648543119522964528543114d222605b921e8e1b15b4baa42a7834e273a093c13b2b1104268cc82b481bf4cbc3bb40d7955e049c59380d701be075c34d87db0ef2309c50589a71da6248a06fc0d726b6037c0fa80d1021254541ef89e902ab307c9ee8c148213037c0fa89e9024e2c9c06b916f01be07d4084888903ba03440eb869b0fb21ecc3e887b702aa2b9c57085cd1f6a0f7c9d78ac882ab075c34d87db0ef20eac1bf93f127ee3bf48a58ffa8213222457989a302123ada06fc0d703ae1a6c3e887550d320d3454282df016e491496988892f11035e593812701ae037cae58af681bf075c34d87db0ef20cdc57989c7118a563457040d794ea55dc53a81f501ae2c9c09381d70d361f443db80df17a2305461e8ba30eee0a8c0aa87c709863c1c9c9415595e656d45f240df83ea03440eb869b0fb61de434c80df0eee0a8c0aa88c52aaa2b820aac68b0d8a4d8a06fc1d70d361f643d9815501be24546098bf32b022e3a06fc1d70d361f643d9870d0fae1b643e88c3d11de2e7c5cb8847170a0a9c99c80df016e42820aac8fd179e2dccac08bb481af055406880d715d9055609381d70d361f443aa8699150a0b7c05b92d30d8a5b9a093c94914ea049c46788eb1ffe055457b896d83fa45c400b8eb682ab2bdc0eb869b0fa21e7c38d905112da05540f59157177e4b0c48a415585aa0dac75b91b1016e04b428c8155034a23f2475c8cf14ea3ffc35f899111d6050457b836b2ebd3ffe57b81d70d361f6c3bc81271292233c44483ab06fe077453a93f727e246d477e8ffa919f29d4abb81d70d361f443db894914ea233c6a68fff15ce56d45ee4fff86f21a2cac28fff03ae4c5456948cf83ae035c92d833715ce3c1c8e1412783ae1a6c3e8879f119e50f44af8127271e2c12093d43d03ae1a6c3e894fb0f6e075c58d85cd07be5454093543d94ea2524abb8b1b2b0a2bdaa13d4c315cd29d634c834d14e925b64b6899292932524a135315987a2b22576d1c3262a0f7c57393dd15d9509e0eb86991c730d34882494981a21c12445c88b129223fa084c0b729a5037e0d681090216169c2d180df1c714b761f285168e7722ac39d52d7852208628fdc99f0cd92d563458b54a38759bcbb34cff80fa33fa850ceb715912c461bb8ffc840319fc1004885910a527ca1e8b10a1030204b3a40d78806035a475c8eb23f540f636191c283c713cc0f14f758ae642025b5c36d16d50a4e1499724935301ec4d44e9d81564b5a717c03d1d39122624486248def144437b4db7866638ba605c571214125e6288903c91c702ac47140c5820a03124aec9792be922164ae8885035a261a4ebc36d181525e64eb96e50a9a279a4b6c1d712da30f44bc45c1842a0acc11740d181a217044accdb115ed170606885c103ea0ddc4ac82c111592eae02c942692b303440fa89590b822bdc75b97711f4a1a646db85770ae2005c0048bab25fe23da5d5ceb7016e2eaa6dbc69305aa1a2c7ba86c51b6e017c802c017293936de28885871f7e1a0c77e918c966b0a8cba945c1966a03440fa8af70b823ada59ac95901a252e459a4bab83ae4af45d54b3583ae2cd2605c97729e5256606881f515ee036475b425584f209dc159825481a35a640688c0b280a256419782cb2e0a085c1698695064e40e4191839101464b72605d79312b340140688c0b12b2034457b90512a02075ca678b35880a2f4460a8b351b6d540e2a385531205533e20b84f9299e1142a80d42b12b10e7e1cf83aea4c30fd402e801aa0a7005c930495995ee0cdc4ac439f873e231a46fc0f71f550e7e0d2895a81a3414c1cf80d129b62bdc46f8c152b0a4d6aa6dd1df17d10e7e1cf9053a0a62bda9adc1d725432f444d3975b12450e7e0eb8af72ef60e7a7d8c54d0aa6244268fc01705f92e660fd82fc95b33efc56c439f866e049a068c0d105a61a54197821706460c9c0ce8fb105423eccadb836b073d034606881fb1731))) (q (ReplayFast.packedGroup 6 0x2f0a5e9c56d15bd2f265e48bd29db32bec2a38ad48b2b00e498d8595046938160fd929c9a3f08e496b823497271834a064b5387ca0fa45c942fd87ce0fa45bb42f5a28e2d4a175d7851db21aa457d82eb1db20bd40fa8d1f263e003c7c48033230a5eac06680c90cfe19ec91c8417082648747af908c85eb0bac76c82f503f60bf239cc22908b50bf627c8d1f1c090bd60fd82eb05ea00cc17e867b1db21ce4b588ade8b830dfc2e04ed9819a0774b5a8cf89cb7081cb4e4b15834e069458a4c1f8c0224925d2c60d27cd2e6657d8ad50a96256c57d890b25862b525b9d155257a2f12487c41727c22d7c22a490b95d62a5c57d45c191aa5ad476c45a9921e06a4469459585220b42175cba505d514fe2a98afa8a6f3cdc5b942ebaf0a14fc175918503ea1a0433d85372d1a163cae384bb2be2170448582388a6f3bf418542eb973214fc00b86a9019a37c417592bf0e263f92175cdf10a7e14dc17585a92c621afc3458c1f1cb50bae06695b701e20bac2ca8f0a9cdb4434736843d223514de6f8853f0e7214dc2d4c5a91fcb5a34adb45378e7237c429f868b1fca003cadb868122e614dc2494fe58e7237c429f868b03f656dcb4685ab183e08e27d9d2bd12053d160648c289e6f184c30889169e17032457d4de9aa0e2b7a212c425201914febc2853e8e730334adb80f105d637b411c453f95ee033429f918503ea1a0433d82d5174a501c7858d1f0e7207746f4473981e2571c03f850908361ce447b928306313c2e29f80d9263d3bfe578860515d5385e20d927923360204bde4e15ac2e171431996148a7f07ec29f49e993d238926f4cde9118d37b603e807705a12f3e0a0911093e73bf492c83608a7f0bf417a83e10d0219ec29f80092b8e2f3c11c960b2c2d165603e824d2c2e385229fcd1f05fa002406683e105ea19fc33d86811bda01e403b807b049a03c429f92270a020f8411a8625247e27ca29fc5950c4a14fc91f823493e727cc5614ded9c2e3bfc0408dec9dff020cb0682389c2f01f46f6c2d1047109ce36286b6819b0334139437197aa150c60342079c2e081a19ec107202909ce0fd813f006637b409f8033056e0dc4981833d027e09cc70a4efba4fe0a749114ee5849a2c32769c4b70c4d3a1e2a589109cf724249ee88909ceb45948bc84509ce35a2c4944c79912248ec48444c588ce131253aca11135a29d463c8ba89caf1ab41e696c49c2f181c3068c10827f0cf409f4affa1fe10cc874413f827e002c09f837115fd2b6647b8f20827f07ec19e9093027d0c2e7df8ade827f3ecc0fd833d06160af409f430b86e2396c17e413f867a385c1858e571c2e0cf41f0813f15b12836500860f1419395e1f0813f1f7e4c5c33f96f913d611a4565430b856e0cf41b882fd262e385c185867b0d021b0c1e98f1f038614ec04184191c29385e7d98e16978f1b045e34e179c2e0cf472b4e17867a0dc45cc8e17067a396e00a82389c2f0cf41b88b991cb607ec70b4e5b9cb61064b418df29cb70cf41b895b70d0219ec06695c69c2f0cf470b8dec9caf501416596e92ef6064c11b829d0745385e15b8e14979f57c420d8bcf0a71385610c82349be7005c6f8cbbf063137b619e82389b633bf40ba4c1f8b7e16e405692fb17e712c428248df9e9a237c7444be59e16040407d8efe977f2f945768445087210fc7384abba7664ec49dd8aba83cf14042028bbe81cb03940f38f3697cb2bb45f2843b08663a1a5f2ce750882449a5eec89513da152444f4bcf80fe03c25dfcaed06312ed67448fab20663bc47f280fb24a12e960058afe973f3a5c6f88ea895db2bb45cf8435086e3a225cfce85087a45025a9cb69166e13445a94b9787b23d641e84b8faca638525c2d57d25312dee126862896e7249430789189327264c18c4b678af6124a4d1d3bd13452c9e59385e30bca43ca593d0750bc241fa589d147174a2f4cae98c04961b3b143124b059c2e0c6257fc00905f92bce8198e8901f63eaa576d129224a110c73947df9e9a42dc8198ef12112435c0f481510fbd27a64f4901095cf0244158926b24d91f263e4850495c312bcb4141b5811e06d255dd3b11cf5264e4c98abb088610d472d4abb9cce10dc874430b8d860c2a215d1e7085527ce9ba89f327323982557cdf3228a435c32991408857399c87f842b21e1268e4d190e694eb24a460481a7135913362668ba493e74e1c20f8e5a93d7020491249e9886e402a4e3c0ab0a0d268e731842521dd264e87f8e61087a4392352c68d0d49260634b80ed2d61257e2b98f4492b33ab4ac4415581960552467c2c1042e408a453c8a70aa2152c58146598a8e4b7a101c1eb04c9035e06793c68193080c06b80c9119e2bda064c1d70d3a1f443aa8659298e2a140eb921f016e4b4c064465995ee035c0648a8503ae487c05b81c90daa2fa2064c0c90406232406b40c995ee03240eb869d0fa21d5419b94c703ae1a743e88755150a0324101921f016e0b740f583370cb24f1c4ac898116f6011c2ee80131935256654281d729f2487a32cc9f7126e27cca2890db13d5080e60a80d704062bdc0eb869d0fa2075c72b91948407075c34e87d10eaa032406b8a85243e02dc32c820312b2264ca8f91dd177d25660eb921f016e1a743e887552dc624dca8f92d313d5080e10181d7243e02dc0e486d517ba) (q (ReplayFast.packedGroup 6 0x1c641248221001e005c05b8abb0be65ac481d83292a063eac744903301f63eca3a6c20f0682033418c80170e9a0e6ca818e6c8e9b1a2c06680c9041e0d0400b83430632051417482ef05e21c6411080c926f227cc18c8017177e02dc2cb8abb0bd614445e7800f22ee0ca4a81874d033239b2194c5370c2618442a9832913fd1d36a818e891f5640cc5da8fb3034a296a38cc2e905e203341198719052a2aec5df929916be09244bb47198b8a572238acb7f267a2f7a2d4d2d31d6e3cda194cb9f26fe097c3a642e58a922f5a139d37f173e1d3412f8a1083e324641f4890083cf56fc3de8504828b083c1a08343019a051430481e7000e08b4115822504e6052416d873f11ee41b477890d721124aac12f81e503e109ce1398afb06321824b0f81dd04035ad481941e7841e0d0c34580cd04020de41a0873f0d8a23dc8ac81e68403083c1a18145019a0b9419480d91e8a0c647fb857b0a021f048cd92791c2e0804311432991920b92185c5a911190b96066820f068207741a181450c121a2c47b8f3720663a241b582d5110a1c5475b8f4d03d60404494969711a105161078341068603340a2822d0456089418582e5001a470a172c37904e60c6400386c511ee002417d93f50e324e7420283f705ca41b486b8ef104f2097c4e4430b819a083c1a18341028a08ac1398f37061603341078343028a08b4115822504e60c64003800905f650d457d80c905ca18fc13c88fb139109ce0048eb6828b083c1a180cd065205142be837904e523ee1268ecc85e72f945c78e0085cb184c3088ae8828b0334107834305e60ca40a282e529423c2a352c20f0a7f0d0c7a24145819a083c1a0834305e60ca40ee83190d8a1a2c97886a501b2004c86d814511f614fc46348fb829a256a179c2d50652083c1a180cd05e5232606c90a28d4b14046f84329841e0d0c06686c506821a2c47b81e70d4a07ec1078343019a1b141a088f703ce1a2c9b182d506d63adc00b89f306322aec5768ae10a1212bc1199111234217ac0a083292dbd1c5636288f703ce4d8c00b91c706322bb42848bce8d4b0c649b88abe87ef2c4c17e912486170b94179d4a11e890bae16a94a0841f0c2c1798039041e07f49d08d1e841f0334175830b05e65a8c01c820f06d62bec06483f72b5207ac68f43f786ee0dac1fb42f38616232417942f985724a1433092030c4d0bce06682eb06d60ddc10786a505e61aa42b042f385d61abc3df80cd05d60dac1bb820f0d4a0bcc17c856186322b5457d8ed915d60fa406485611c2a2bc2179c0cd05d60dac1bb820f0d4a02dc1798afb019238546fd88fa8b2b165457d46a585d61a9435a904485f307f42ec867f05f10c2e1858715001a006468f490f802238640314715841e45c438a82eb06d60c2c48783790ba52dee77f8ad515d60fa451dcafb118e2bac2e6855327191a9600482eb05e60c2c68f45958d361f443db8af115d63c0c56643f78c66585cb05904c8617033417586af0d4a0dac1bb820f1c2a3c2a107c1fb05d60dac107830b15ed083e0fd820f019a0fdc17583770b2a4c6c056969a87ef03341fb86a91e8a28ec17583f70d520dacbac95b314760c2e5bd830a94770334175820f06160fdc0068377003208d411c82151bda139cab143f785d61abc8c382eb06d62bdc1fb8a3b05d60dac1bc97590ba50fde175836b061628ec10783df07ee382251dc2eb061628ec1ef837906d6256c56a8afb118e381c05f8f5a94773b54107430b85d61abc8c38fe505d60dac8b8830b2b660c2c51d80090616347a51dca3b05f123ee56a8afb11f6150c571490f85d61ad481648fb95aa242c95e8afa8ba72e64463430b85d60dac57b81fb05d6083c0668377006617141854525ac1a0b42185c90f0471083e18c830b05d6083c0fe852506d61aa40f585d28617149417588fb041f149435480cd06163d141078b7b94765a4a185c0cd1e8a0c2c10782eb06d63e2451d8b7b05f128ee175837706d6033433f8ee500f25834702971b04610c2e17586b501b20c2a47dc2f325a5083e175836b041e2bda185d75d05f1083e0fd82eb06d636b417c975911f614947fd83791e6e0de41b58a3b041e0c2a79bc319157f256c56a8abf16a536b6bac88fb05d60dac2928ffb1e6d2dee05b8b5291f723ec2924ac38b8a57dc5bd452583f61494175836b15ed149617583770a4a2b0c17c836b0cfe36b45654ac385d61abc3df8ac29b5b119456f452585d655342924abf817e231a292c2eb06d62bdc175836b06ee2b0c17c867f0cf61a0435a8abf1c2e3b94b0695c70a4a5354018822e957f0bac9d086b506d62b0c17c86810a4b0c642808aeb0a4a101456a83e915c62afc6d64ac385d60dac57b82eb016e0dac5618dfb01b22d4a212ce25084a402a2e9ced90ba5381670295db04613ffe34d8ac7958e1f427fdc6bb0d491ef6040949885d71ef41754fe5819a3d12563caeb15aa429c5634b7383d602dc5b94f8983fa3962139c68b04e501ee03c807b0c91381614a82d08efb183457c45d395d62bec56a83e90ba510b630f825285d738141754085810a10b43be4f5f806a074c09444278a8e2eba211c60b0c223042210c4232a1a108489384272245108e89a8423224a10a48904421886610848994f37816e0c645a9caeb15f62b5476c861107d24e9a17ec2fd16a6) (ReplayFast.packedGroup 6 0x1ecc2d185a7093a1e9c37c4201841e0d0c0698afb0402083c1a180cd01a60e6c00d834108461cfc47b8379292e3692211c20f019a034c1a08abd15c60e7e34f87db0ef20eac0d688c6865315fc232962d0ded08061078343019a034c00d834104020774194890b0e310ca619483798c66079a194ce1515f60c6456f8aeb0c221654175d50711ed0806069820f06860d0410082eb0ec6174a17ccb15073e06b44c642eb85d608040698c0b01a6083c1a1831906822dea175c0d315bd080600d8e1501a7034c06687330d49034e069820085cb145c5d742d58d3e1f443db87150631034e06990a284030bac06682f905aa5d6410042d585aa0dac17290428403232410042f188460c62100d0a30036080410782f1246613e4116872a85e3083c1a08343019a077419482f1001e29d2178c20f06860ca406682f10036080417c836b05aa18dc28f861f05d6452c34584ef06f2197c8e38bee86530334107834103ba0bc400d820105f20bac16a836b0652525c38c4329816e18dc28f914b06520a8c019823286f308cc33680072e0d0806107834306d6006c175868b04021afc3a28bef06f2109c18c43798632108c6ef4201819a0dac16a820f068217cc1a181dd11ee0de475b822b0ede24a447b81dd0ede246c18c861104010de61078343068203340ee82f906d60b5400d86370a3e187c175914b05e2005c1bc800f14ea02dc47b832905465ea21bcc009046638fc007848e85f325b4066820f06863d140fd83791d6e036401982f886531a7c3e8879f2d6a14649298b0a85f33adc00b801b06f21ca4066820f06860d041b582d505d63adc9438233065202dc9c185f30d16116c26184e905f24becb078581231a46a4311845d0b822f5c60d8ba907d61e5423d45c186fe077431e88a70b8223448108e7301f63e62453c8a7292e5ad476448d183ba17049bf85cb15e518f60ee88851122341a194c0b70e5213bc22d83df0c7a2fbc73d832886f3083c1a180cd1e8a083c00d82eb019a0d041b582d50be61a2c1bc86bf20561994bcf88d086f3083c06682eb05aa0dac1a0837891a3353c29e439f91a62c544b043798be65844311919b0a7a583c9f2911086ef01f4127837885d7083c1a180cd1e8a006c31985c52ab6083c1a1834100360dac34586330b8a572411097af2056087417588f71d6e003c112864d019a3fbc0ee80172d6a3fd4819903520123aa4716902104be2f8200dc0cd00361a920a2d35d08ca487200dd759019a083c1a18f45041e0d0c0a28afb11a2051400d820f068603341cf837715e22bac9ee83df15be143cb6a91170d890e7e0a28af9019a083c1a0801b028a234457886070d3a1f6c3bc89c9157a2bac9ee82ab07be470c1cf48d1828a083c1a18afb11a207d41078343028a006c1a08e5b15e22be434e87d70db2231c56a8aeb0a964f7461e83df159a037c961895a91a3083c1a1814515f6083c1a181450036033472d869d0f831f443eb87b70db22b7c4e48af115f22b5455e8aeb27ba453498783df098646cc56647bd87d651fc98741458e6605123a6c8f512065034488473385aa03340fa824926f20acc4eb4145828a428a2f9cefd222206741b0414585aa0dac00d8145041e03341788033250e08cc2f9872b802e116a38cd6b51a1918f600b91b28037033400d86a485f7406404141e78b8a556a00dc20f0682006c0fa81e706ee0bec0a2867b082e48e229fc693082e48e4a50401b8e3218f431f853f028a006c10783410d26105cae396db049a4b9a00dc1e70b8a05141078693082e17ec0fd822507ea2fc400d47198b8a556c0a245a9815a149229fc1e72145147e1af83a106f30d7c0cc836483cf079c019814483cf005c0f343298d3e1f443cf851f175d07c628c8bae83cf4bfc0a2c20f068607c41a081e70a7e05148e181e7041e0d0c0f8834103f60c6475b8b7a828b083c1a181450682079c18c837904560ca21bcc20f068607c40f38379068214fe0fd83df0632182475b8a3a86533adc1944379863207c4174cbbf1a9e2aea0f3c009041e0bbc17482f1068607c40a280cd0a7e0884007914b0c1209d47668319002e452c1bc85a90f82079c1af89c88b53106c04082188a7f003c10781f105e208cc0a28319002e0de455d8bbf095e5afa1bcc5770926466c55d41f1828a083c1a180cd03e208ac112853f1e8a15e41bc8007001205e417d81bd039a5084a1a453f841e07c411583430682051400485a886534b4c55f41f18a7e07c41bc9053028a07c429f8329041e428c1a0867b0af20de4ba180131dfa5ac499d44cb802645dc26545f3815a1cccab682d08a7f083c066853f03e20c641948bbf03f60de417d85f30cf612bc9b245f3803601745b6432981a607c60a2942b03e10b9604087bd29d509ce13c82211c7907c6107834306522bec85182d506d6033410783410632051400b8df303e21a4c4f98abb2d621064237827306c2050400780770e565af2139d5bf03ce3954007849283e3083c1a18341019a0ca418c80171be60bc416a836b028a1a2c38c822126f207c49bc89f3001e45dc13941f183e22494469889f055614dc866427385ca09ca194c14506524b4c19483192146083c1a18341157d0ca606680c9041e0ba4a50820f05de0ba417880b7019a03241a18319028a0d0400b874d06fe2d4c1b0835f13e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29265288a811e060c62523c699149128ee51d89de91a31b0457582bb11a128ee34d87d10036234c0fe8ed693bf28244ef8f0313c527fea15853e91a323445e248d3a06e234a4dac91b13324b5453d496d9442503452383eb269d1d164b68a4c86830d0462087449363151cbb749af936a26bca0689b093e715cc09349d780b6400a17dc579259a0bea22ec2490ba6034484b84690cfe11747e144699ece5c8c23449d1a30258924bec3eb14c125e61248e1d12ee5084586496d94de503452e4961adc6278a4afd6e31249256e1f58a22924b27ec4f1940d13dd242e45089e3196627ba05fcbc512362664bd994490d3602fc3e84901adc6298247dc3e70631234e4a6804714a123464cc976f14f5232e39992eb1bfd232684a93ef0cd9229e36194c48f8313e481e46f989f215b49fd44038a8e0f9436d40d98bba0fec34c80d90df2100c0b08dfb0d8a35341bd895f17d1100e20187c118424322444c50d2e4d100e20187c0910748dc51b47c19bf6006c28b80d90f81056e19c910481b337ec06c815b17d11f069798a8517a21e9ebb789a68f330b5cb0e43d9838e0f623cac6b507a91cae81e872b1cf91cfe2be80d526751cce0e7857906ea5622395c0ad17e51be637c82bd01b237ec399955115ed1be66fd80d90e560dd437c827104f20ccc39f83cf000e057c117946728651be637c8dfb1a9a1caa39fc38b2a751cce19980d88e57036437c8dfb15ee0b5c1b4838b28ce534413c83331faa0f3c04e8f7a8df337ec06c868706661be457b44038806396238cc1c321f11be6361908f28ce3e140e196d281b337ec5f486f901b237ec57b857306f604ecaeb97430bb51be606c8dfb0df2353238ac6c313211be66fd80d90df20322389c01b14551c362bc836f02765d0a382c54317151be63438e288d4f151c52146a5802639e234ac69d0fa21d54af182de85770da4b6a40d981b20aeca2c929529720af4a544481a35e3f8a15dc2bb1bf6036400d8517150a487c6c8834524890aee06c96810036120415d85171bf6536c34a888921b51a565ec854d169112066fd8c270d2a37ec5d1801b0a2e1a844d387d117d21e4c3aa8a851416300c16f84d1016e232c240469581b21b0c6fd899117d118f607596548b83170418c448986da0924244404d809a4be22e9c013200517062a68bda8b2b11949ca921d096659aa2c0c5431d0d15869f593688a7f540c5a3854b11c905663618744817f02fc38d8159025a3efc5ef45179bf6075a269c56d0ac913263198728898f01dcabc448fa48658fa23dc463010511764bb8140800b0f74002817e87ef2e245bb854511e50f86441855118390e7e33e862286871c4c90d4341958e1a72198d09b1e5e3e4483e8e671eae437a197d26f03ad0c8e276916483f72ee41f58b888037006c34783430d4d006e0fd801a8643138c8c742f7880a0c6428088f707ed087e10f83208037006c57d42eb85fa2d12169c9ed16ee011c4be420fa2ca19920fec011212a001c031823300f208620fac33715e903361fc9096803703347d2801a82cb3f0c0b2900281a3003c80140cd81a245c406881fd019a0cbc00b8fdc819b03440fe80cd01b337ec06440d183ea0bdc06c80d1041e1a5410b901c81b303640fdc1f52f09036657b81fb01b104667dc862481b30bdc00d81f501b21a5c1f093031fba0334191834105a6046435a801729fd0b4e10986250c4e3e3427b84ef2406385c077939e8233002422e40d9803607d47ee80d900361a5c198930305a607d408c83e11fba0bdc066868b06462b7c1a0800f0d6a02dc9a48979098a186c175432385a60c9c92f832285d71ad428880a70d32084c7c6839f20e20f5c07785651f7e4a3c4cf8e9d05d63abcaf2836b13a111765af82388683507cb058340873f524c924856485ef07d400d82f70a1a0364b4291d086470b4c19180cd1fba0f84925834085ef006c16981f51f6e2bdc0fa978503f62b7c00d93030d6a1abc0fa8fdd016e0b4c08c80a705ee0cc41cf949506d62242198c33100350dae56687bd15a90d06004822e85ef006c16982f7068203442e2934a868307d4bc2834081a706b406942f780360b4c0fa80cd05ee1a5410b94d701a20c8cadb819d0b8a0dacafe8f4708475084312439f88ca2b2c33e96af1f460f5c1cf932c85ef006c05381f508460f845b982f6884f12fc90e44238036029c0668af70f821a821cfd1b724190d060fa8d9115ca2bba177c55117f908061ef93da83eb0cbc00d40d3834a24d200dc20f0686033400d81fd1bf63d1200dc20101a6006c0fa820f06862bec5758341118e1afc3868b112f56515c56a83190a9218447ff4201819a034c00d81f5041e0d0c57d80c916aa256c5758341118e38544858af105de069434e93dd0fb60f7c3bc83af054648cc2b08ffd04022b7a177c0d3019a2af2100c2ef212d07d6066820f06863d141078343019a034c00d864d068208040fa82c1073e2bec4638abd15c606b42a88257106e20d454683810706458492987d90f66108c4ad8777159a169c26984c723c5108e0d6855109921e621cfc39f01a62b8a1cfc20f0686034c57d82010036083c06680d306820e7c2a8854d0a860c64481853f0e090e7e1cf8abc8403083c1a180cd01a60d0410089c915c6231c57d8551157a06b45468837106a0e0c34f92530fb2) (ReplayFast.packedGroup 6 0x277ca394341959a0d04bd5831907ce4f6a1a0c03500360df47fe803500360df435f80d906811ef62a695c48d4b3b545b8433595ae425c56742d58c06183453e94af140906ce44380bfa21e289201ac01b017e03640d982d5066a2fe453d89992cb2246c01a8c190c262b9219ac0bf01b20b540d98bf913320cd42a8854d15ca246a19ac0d9003629ecb24899112350b5619a81d70c1a180c16a8ba72e822e7216ac33503ae180c3068a6d0c220c6416a899b03661a94ba08abe8d4b180c34dc9a1158e282216ac3350c220c6405381b30f7a0d1476a82d4866b1a6c0d980bf0d4a0cd44728b8b0aa2153447a8b3917f64b14b4d84b12561239619a81b311ca0af44928bfb1e123b52492c8e5017e1a6c0d98925057a300c9bc8de891cb02fc34d899111c924962a6831891cb006c7d889250aa223944594335817e1a6c00d89b514a22e2c2a8854d11ea2ce44b0803915d20af41a2822f06e60cd2574d6451537003ca2c49b58d3626d42a68a9b03662b969b78318958f07bca8c4abf9356283c5f681ef008e443c0098c7c936b02fc0d9801b14e626d44c789fb03de011c63e8013221e2f6a54dc0bf0d3606cc00d89250aa224849ee83df221e2412492c98f14e6244405e921e8d4b1a9405f869b157e24941658b8b0aa2153447a8a9b26362ce255fc0bf0d3624941658a770aa2153454d88e526360c62472c8a111ca223c0f7804713363ac254dc3452dc6228253bd6e313f52496165801b14e615442a688b317f6290a352ce7903661a9400790628d371a6c0eb860d0c0618445368a7713560c644929649057a2fec4934a7783ae02fc01a97411ea22482536c01b15125d04540491780362934ba08a4a8d37245c0d9869b269e0f7c8878adf14cb11745f449b595c611746014917922e45540f7893b2c9222844c8c3451b2124beb71892e922f06cc00d8a6b0d365d5c9a741b3817e03640d994cd0d4d1ef61b982bd29791a9e00d8a7a836702fc35381b3068a245c3de860d0c220c6401c8239057a0dc44b6c60d124b52bc50747bd817e24944c8891727461ef4382c70516f11ef615e896d01861ef24c8ca57122d249648b80bf124a0af44929549187a25b65e8937915a924968aa81ef1249245e353801b122e250e3068a88922f006c05f88a994e6222e530940d14a11a9e05f81b3006b0d14165931b0d8200d47ca41b383661a9c0538916910f25b451141b381b2006c35380a7036629ea353c0bf0036036444386a71152222c30688911321222e5b8888b25b522a648b86a7910e006c06c86a71512183453d4887803602fc06c88a91286075c834863305aa07f4a4b888713234d4496d488781b6180c4438c732a9226d402389a0928722a448bc01b119a487a454c2cb0d82006c05f80d90d4e075c3369069098618cca4b869f0fb21ecc4518a6d11522a6c4a148a38c062a02353c01b01b21d4453d463b83de011c755436b9146499a05fc0bf06d650ac05f83332cf6163e06d88cd19590dae0ea833300625ab2162ca6114a21a9c61e41b394c229444a681b3116502fe00d942b017e03641b586990c76163c1a281d5058a245c60c42c5868a0b1430449178c261e5418c458f8c7602fc06c836b03ae036c9a8899114ca171434989170c26163c18c49179782245a532d6c114ca181c97a8bbc94cb2f04b60499194fa29dc34986130632299420b8587283918ee1b58611063218ec1a281d5058a1e568148017260118ee05f80d906d6184418c860d03ae036c445863b13221714349858f83ce105c31f85fb195a105c36182250442558c27381c30b1e3eb43ca85b89323183434c8b8d132a2e945e483eb0a9650ba31dc60d1116036c31d8cbc86d71b0c1b592d3016e264490f8abd803629aa546c69d269e29d61ef890ba21e29aa1b5c0d906d62b444858a57178a529c4cc4a57adc6243e90f89ef018624ea485c01b14f62984b348a5086d74a8400d80d906d622be9a8921f14ae22a42a592bc86d722bc00d8719119a0af49bc836a915f006c3a8c8b314c232cc5284719adc6242a31dca5d0a9622ba16ac2bd06e65164a548270858b00e468f4035806a0b2411c4251adc629aa05fc0d9059602fc0eb923314ea41a205fc2cb058a02fc1b98e791f76579c00384ff09d618cc31d80830e320e3c84840bf858a0b2c3618597074a0b54319863b017e03cc1a281d5227a5cf485f9015121e09441d19319213605ec13e8750817f0b2c919801b017d1c66361871907a90b56165801b29ca413459f80bfa85602fa162c2cb05aa0b14a548e7894eb18cc17840bf81b2036c46680bf080a3c4479e890b03de23ec5284a498672588a523c37b19e91d4e18087528df31afc37c4a3b9ed65cfa4ffc01b2db9234e34485ea86af4b149fc435186ae0d421adc35b2482523a468c5431df11d4e1448752847b024411e45c1813e5a9216ac0d905aa234446992570b82234c92b8a4691a7006c0fe89b511a64cfa4dac93b137627ecb2c88a091a7234ca3948d1a0d20b2c36088d12e7a5dd40ea86b50b7e474c2dc48d185aa0b2c91989fe85ab036446889b524ae0b524dac69b0fa21d5400d89b503fa2922468c01b01b229d41a2925711a21a6c3e887b7147529d600d80d911a207f434d87d10eaa006c524ca4911a7234c64d4a49914224ec96a89ba93bf1edc524903713bd)) (q (ReplayFast.packedGroup 6 0x48ec5254207840e14ac2d285c1008a07ac8ab86110c1a4e2c34a83190d4a0b743ac87b907c6174234ac1eb27160e9406483790d291a6e8b384568d2b1a64aa295072cc1170602281eb24764e2c16e87590f7217441ef925d221e2f8a2d2c04503d614ac8ab86110b4a07ac8ab860d0d360b743ac87b90ba20f7c8878bec8b4b011418c923309f208a400c845a8a57081c1d283410a56250a26ac03903ce558c259850701561e52103c34109aa01142e082070b4a07ac34c938b162e2c245879659181a23522d2c6031646075c3068b2b05771afc2d242078b820d0430886030c1a01140f5869505760c64103938b0d4a4dbc1b842bb83ae1b04ba0938b17c62bc415d925c8d2b0d0430684d50c22170434a94ad28562f5234ac639063117061a0860d0b8214ac51945c18682180c3068a6d03ad169697e86330b8a086cae444d586821834301896303ae0e064d0974113550d06b708045866a03640228b94866b006c02280d906820cd40eb8381243e02dc8ee4381950a0cd61a084d507020cd422e804501b22baa19ac335008a03644cc8a03008e2fe40d4951d016e436c5ef44d5a8560d0223cc0a7243d0e0606c804514f50d061a080d9008a0e0453d94b517890e0606c804513310d0606c804507020d021c1c2d703650e061c0899914f60e0c5e292df0186547c2a3946f06320f8e1ef86992602396a1c1cbc525be151c18c86f917bd0e064cc8a7b294e2f121a0c04501b200d434c935101b60d04053834d19590d0606c8045115d0cd601a80d9008a2c82184d16f06f90c1600782548173267c7b84045803602e45d1830501720114053830908ba2322184c0b915990c1600d830501725e8a182c30501720114053897115090c1605c8045014e0c1416b8309066a2944b71921f0186278219ac92f12790c268018fc31bde4de42e0819902825b4cb91858908ce5ed2182c0a712a6288490f80c3158906ce6f791d526f102e600d80b8817f13443e340b9808a02e405380bf151a0114053921f27b602dc1ef909714ca055e9ed83df243e02dc84b96e313e902fe02280a70366029c90f93db016e0c1205cc157017e011405393db07d60f9c1f183190612029c9ed83df243e02dcb94909722ae07b419a80bd0172230456b882b105a51a419c80390d92316c3709486866b487c05b909712ad0c2618c8045014e487c05b887c860b23ec104d645119902fe02280a70412029c9ed83df017d08264ad93da83fb5b8c4e441b392fa4f6a0abc035008a287c4a880a727b6487c1f380b7017a2accb2288bc826b029cb34404583fa0114472804506820822022c035068207f400d80c9008a18344a1813502ae221c50741578c1a095c55f41358c1a1a64b9089aa808b00d41a081fd003603249ed915707be0fac1f183050d3a1f5c3e786d90ebe0c240d996e3243e07b405b8695066a011426a9097126611744ab40458d3a1f6c3bc87d90f661f5c36c87d10eaa1c6cace9469035231948e686d10d9e1b2c1c183810da647c409a8157008a484c23c920f0cae12ac2d244d5926225544e8897a866b5b8c34e87d10eaa0cd426a909708ba27c226acbb712e621344f3959d26f21b2c15197510f8e1b5c26a83831c8d1a5634a8745212e2adc22e89cc8e8b2c1c55a89d113951a565818ab908ba273a0d9c0350d3a1f6c3bc80c90d2a06cc4cd893f03520ebc15193790e8a443c53393cd13651d163a293cd135d24fe4a0910f127d266e52a910f14c51a56518910f145d0c169ed83eb07be1a5490f830515411a5600d8a15221e285a0fec03503fa032434a86030c2226465ce837916712586525837914711a561a081fd0413006c52889612a9107f61048611006a0324295831906f200d430181fd019114ae30880c90632180c00d8379150108261a0852b006a4f6c90f83df016e418c1044305816e418a104d3db07ce0facb71864d0036032434c88fb15421a746c887cf0fb60d343af8779007231bc34a89910412088418297991ae5264600d8d91069a00e4637864d1a8627fc86182c1075e538c4984695956a3ccc4e5452b80364f6c1ef890b11510d061a086950a5623963068ba68a572394295899092c300d40648acd08ba2582295c575243e02dc9ed83df0a55264634a899091cb239434ac01b0d2a183401a80c90d36250c55f888788ba2be234dc60d15122f54a5689aa8d2b4f6c1ef951527b61a6c00d899b07be0fac01a80c90d3a1f5c36c88870d2a0db41248f6917a9266e9ed801b12f91a6e06c86990d362e3400d899b0aea4f6c1ef8a51243e02dc295499b81b21a6434d8b8d132323944b8d21f16f2030c4b848e58036294234dc0d90d32396c00d88e50d36487c05b899104025ca24c8d3db124b0fac5e6469ba7b60fac34d48e5803600d4064869d27ba1f6c1ef83eb0ef2221c472921f016e5ca4585869504924de415182b307520dfc5b595d926ae3b12472c3df0036239422e80be91cb006c53048878d36487c05b972914ad1a6e5468a60868300d406483410c06184434d8b9d09922ce234dc611006a032434d84c906311a6e30180350192221c0feca971e6607f434d488780362a021a0c03501920d047998887003623264b08a50910f00d406486bf110e171431995c925fa08846c84887806a032479986bf0036221c27c88c927b6326c23c8dd4910f) (q (ReplayFast.packedGroup 6 0xcc19842318c525b1c8a584dd003208c21dec1bb0afe0dd41e586b70cea4d843c796c728ea0ee60af930a84a307f400f83410afe0dd4128867f0ce2456c2e292870e0a0ee41de8f9f04611c161ba805d0d92005c9ec46c98cfe15fcb76805d0c42124a32bc46527bd17e634c892b2dc61686452854b0aa22952128c2fb06820dd400f81fd0aba09444fa447b8c4a188cb39847a84a30bec00f834106ea07f4128855d8afe11949ca9419027652ecbbc452b8afe119409c8566828f4ccc0a343d9803e0bec1a0857f06ea3cfcad195411bb90bee1a0801f0afe0bec03081cf071b0dd4b17945885f7007c1a082fb207a13b418c83038a8e2984b7189ee85f70d0400f86c306ea15fc6ee86b6858723c40608b74853b0b0c97541578d322dbc473409586ea0d141ec401f85f6055c00f829d012a1c1214ec341053a30d476a952507be4f749d4429d8632472c7d840958d32551434e87d1071a1d342a88cb31775007e0ab83410d421f443db801f159a14ac5d1401f853a0bec35087d90f661f3c3af87d70db21f443c9815704ae0e942ae85a10bf2503c7da96251b8e195c25581830506025415691e50e96007c01088250eca0e1c18145f986821a843e887b70a56300a2d0c29d02ae157435087d90f661f5c36c87d10f26095c1d285a1281e3ed4b128dc70cae12ac0c18283012a20d48f245a185f62b8a2aec6a10fa21edc1a08af9184e14ae99189d6871b0f8c0f59194836f1f643d987d70db21f443c98dc70e41055e1a0838d23960e3414e82fb06820dd41d2852b0d3a1f5c3ec86d90f6615740ab83a30bf25b8c4098a0f102a278c450865709a258942a882832d6616840db85a68bf309444dd415782ae28aa2aeca7714e50e8e2be813b01aa5d0c84b438d8f420bee1c6834118460bec1a082bd1ea615740d083a305320a8457b8e412b99157673e8340871b0d0417d82bd0d860e3469c829d068215747a9438d853a0c641a082fb057a3d4c56885f9071a14fc35087d10d921cae99b8bd08d93573412486750ce20b0c4bc45f9853a0d042aec5f90b0e2b7a17dc3410d865db42ae8341184615741a082fb0ea115761a0829d0e560d0436183752eea5db436442fb85920adc39982fb0e32066c73e42fb8e665f0417d84e70ab91d461a083752eea1b2238cc1470e651b2638c87508bf327ac36193c519fe1f22295c52b14390a761a0829d0d120dd42be8f3e853b0a74163834087e33bb412482c2853b1b2414e83f109e222a21f8c7c106810a763d086c906825aa416585791ea614fcac28eed13d61ccc0cc88cb01060a8414e83f10b0e17e2364c6c90c721e864af88a88d9f0b2c3608375120e0f52364d74106825aa41f8c9df0a7e50fa1c0c4ef07e10c76361831c8683006c1c086c9068218345f643418702184436483190682183406482070ec626ac85786ce8e8b07dc3ca46c98682032436483792f360e02364c3810c06081c3648a812ab226845ff94510ec62f321f8c3f11ee11b2643f83808b4b143c680438187020d0406482070d921694b71922103d61e540ab890e8b4b2a2451b87450b4a26ea3a2c69d0fae1b643e887b704a245342b8846509863c1c24646f583d606ca364c3410192081c515921f0d92578a0fec1fd14550e061c086f514d61d141a087a0905707ac91047a181925c5c910479580be400a3a2cadf0deb0d04064820707021bd402cc4650ae214449ae92b51f46066c3a2849100b2020c7dc96128e8b1974b0992428deb0d040648207070245bc2e046d180be124228fc2490a3d1b2e35087d1266e27921c0c3410192081c1c086cb02ae26ea365c2511816143c37a438186820324103838109de1b2c10091b287030e0434e87d10da227ec4f7872d927651444dd46d192024cdc18c43818682081c064838109e61b4436bc25113e91b461ff91b287030d04064820707021b2e34e87d10eaa09444f7893b2a3e26ea1c0c4652cf90d0600d83410c22081c36583810d2b1d8c18c43818682075c30186110c1a081c1c086950d9f5c7c60346cb8682075c30682070b921b2c5f686c303ae13ccbd895a305e11b2e85782068683006c1a046c998162b7a1a0c341040e455c0f5805f28b117062b88465238e19cc33885630e5a4e540cd86371f72490c7f045a586b629aa1a0c34102ae0d04542820727b60f7c5358595a666003c84b44f1adc6282a1a0ca570b82169454286c906d21b241038a7314c21a742a193db07d21f641ef831914d61ecc1a0857108ca46cc9ca8595297613c4a1046c9840e4f6c1ef869d0fb2289451187b3144e11942a195670cfa2b2a2e0c5c106d21b0c103857718821ada2e0ca571455169610385c10d925b8c2d2893a8d9329845398543272e0fa434ad5a30631170610384f30aee1b0446e903e8b4b1e844f7452badc6270a26ad195144a07bc4e243e3857a2fea1adc4651ece2dac33e835a868319f41fa9566840f172410342bb8492598c31f851e840f006c10383410c1a2e9c10382bb0682180c308899101910aee15d83e3040e1a641a081d70c1a180c308852b17222e1c4b783192cb223c41a284d48a57075cba08b8312d62cccb2c925711d90aee1038045068218345d3860303ae0aec5ce43e3840e0f8c06483410c1a180c308896114990f8e10383e30bbe0d040eb860d122d0f8e103804503d6) (ReplayFast.packedGroup 6 0x6c34c8e39068200a414982510cba37749b1425186820b540648029052613cc17d84f709ca13bc20d825105ca0edc1b7867f282251f2128c36f0c4e59cca41825085cb0b940dc847a83fb0b5406480290526385427b834103fa1194194863726210ca623297bd0c4e0ae48a5805d2f4e4cca17dd6172d920b94b39846329050b961b78250852700a4aac83412a220a4c01482d501921a642e482fb05ca23dc1bc949685f70a4c00d85f905c90bbe00b91ba85cb0a4c34c82d500363622149c2e50c220c6414982e505aa0324014860306f24972172c2d501920a4c00d8029068258cc19483b885270a4cbcd8dde852700a416a80c9068258cc7b883df0d3e1f443cf832905c9032e2bf805d28a900a6014834101960dec17d834101960184149802908e20b5406482ef06d613b418c86110a8e154c1d988be86d74e4caf58463060606f41c74303802e47d2177c0290682032c1bd839a81970a4c014834101960bbc18184ed0632154c1b5836f118d0dae0148689068215fc8bb91732a2a2ab40098db086070fc4177c0cb00360a4c014830309da0a4c00d80cb05de0c0a0fec01b03f90c0e18c889506d61844b7142ef868215fc02e943a83fb0bbc34e40cb80520d040fe83030d12032c9d288c509950c0e01481fd09da006c14983190c220c0a0fec341005207240fe95ac85f71a2417d91772a210bee1bd82fa85270d04149806106f6006c014859705aa032434c83cb069a361c8af83e3037a45dc994838e87c701841bd857f029247d40ba901300123bf47318a5b1f1d0f2e1a0829306f600a41cdc1c904a10e3e7568989048e4c9a149c029071e109c14985ad0b66476a149c38f06820a4c1b782fa85270b54064869900520a4c1e583190c220f8c2e2842709ea149400d834d073657944e496e3143d109e1c783f1aa220d021c7c2d500360f2c18c8611019200a4857838e87c7006c1a685c91e410f2e01484ed1c21079ea1081e680af463c311862900ae504a149c29300520b5485780c8866311947b142938682472c14983190c22006c1c7429380520d040e48b6503fb1abc1284033884e188a014c5c90682006c0fe86110632183401483cb133a2dc2014c02905aa1a641a0801b069a00cc3628d8722bd00a61a0803300c2095c34c82d5003607f43088319029203cc01c80290d8a457a019c01b03fa184418c860d00660cc400d829303f900ce2e48341003607f430883190c1a549c4ce801b006607f21e5c0d51ed90ef6927966683fb0b5434c81fd069a36421d9c2572e32400c1138229071907f61a091cb03fa550401c834122a655042e781eb07650ee61dc96e329d90ee64f2854313e107f616a83410d321b140fe8ddd22bd07f616a80c906821b5c0fe83b786de195c33e855c8767031c930438f8d421f4499b86cb2dc6294a1c6ce67009a3b5a177c4d50fa10b5600d801e85871604a9f4231a546262a00fc341003e184411881cf0d860dd418c8e7d207a12c427d873303360edc2c388ca8463007c0eb860306820b5411895e707e218cc7dc81bb071a59e2118c2d5003e180c308860d0b920c6411882ef03ee0f8a118c38f003e08c4161861106323b54bce42c38d3e1f443cf860d058629349848a5c85871a7c3e8879f07664c2434f87d10f3e183447882c32f2e4e121d9c60d17a90e3e1a081c7003e184418c82d5046218341f18345186a07ac81480b70d3e1f443cf91d7149a29746008a6e85ab007c0eb86030c220d0416a86c12d520b2c83497412eda19b431b890907665d044cf86cf071b0e3c57842d5803e180c308860d0b920c641c682d505df1a9417793e6871b007c306834123960dc416a42318682007c11886c3039e18445b283188463007c0eb834104620184a2c857f06ea0ee4b17423184620e3400f81d70c221b041a083752e1e180cad1974111b20ece4ed94af147d0e36118801f0c22183418c82d506631d8c5b842d5803e0a4e306896d151108c600f86110462536418c42318682071c1c683412d520d0400f86110c1a0c64a938371003e00ce2e482d50c22286418c401f8682007c019868904620ef48d28341003e15fc019868904621a743e887b709ba0a4c1ef8e832c961dda149c34109ba007c01982312b824e4c256876328ed08c60198341003e0dd4732834109ba00cc344801f06622d049b183cb046219f478042318d1215fc0e783b31d06072c0dd847b052608c4a3a977d2dd90cc6019801f07fe007c01993a5003e0d0426e81cf039600cc2bf816706622d9c24a84632a5113761a08375003e0bec01943d99dfa14e21dec3751cc90ede89d83d485f703548dd40338682007c17d8033076e0ee41ba857f038e06ec03082bd28b24c9c0f583bd0d3a1f445429321016e05dc1ec813b2ce6291c1ef926317d90f66542932128c62b4a1decfbb2d8e579a1dcc1cb0376018415e9459264e091c0418463003257021dbc341003e00cc1c6c0610afe0e32014cc690052325a019c2fb068200cc6a6433191d62a12149d42108f5094606391ba80671a6417d83d9003e0d042bf85c903fa09440e385f9006619c48ad85c507660f2c36483f51e4100ce0e581bb08f6508401983b7052649d411840338376072c23d9421077a3c8401983cd22763914b3b8463077100ce0e381bb01e2072ca10837504622ecc9e7836302ba)))) (q (q (ReplayFast.packedGroup 6 0x29c19990ff05ae05040e38dd123f24ae41c5831f28b60ccc065946702ba057c12581cb289a41c405384750c3a4d2c1e6447b8b422244b71892a88eb3e9c23a84c1082614bc790948d11b111d6296948d07990fb686f91091dae42fc3ee9058879b11d40ab910482830b5c18f80cb0666516c8fc824b28ce0e2c1e683cf0ed2131423d8035014e155c3118019002a0504005862f21f643fc79790e9220a2efc28a83ec8aaf0ccc1e7818f0aad11d687d84751dad155e03d955d03b511ee95c8dd106660e2c1e683cf0ed2131484e847a898b032c199945b063e47e412584c50c460504317966a898b1924b3543cd86660f346c6836905ae0ccca33838b2c1e3dfc89d855709890f36199874d05ae519c1c583cd2aba5baa265c4cb137111ee64489ad1422011c5d443cd8b06032c199836928b60c7c8fc824b1ba20e2c95c83d30d5a050431186492cd6425401a8d811b0a322423a8ba8828319f433b856328f5032e3a8946705ae050436193e523f20c7ca3a86210666092c1c592b9019659fc1e7967126960ba417f9107217a440c31890dc8197519c8fc82d7026e0b241b4831f28ea0504361862108f60f3493880cb0d5a516c1c592b91bf61d7c3b7c0130ecf005c0bc475f866655749a5875e8197050435683690ea2032c1e68f9e819747e4a338751003249c40a086c30c420ccc16b945b063e092c1c592b92cfe0f3cb38934b019607fc3afce7515b11d4616b8333071641c40a086ab23f2188416b9467269251e23a6c21b27f905068fc8369063e51d4199824b28ce0e2c1e983d12ce20b247a0814106d20ccc1c583d328ce0bfc0b1934d1b26362c6c18d771b1e193c318414187160da419983d328ce0f440c7913b08ce0502318c28d095618c4963474b8ece1c860e580828dff01f42ec40b181621bfa349d1bb00ba44ba190d3c90642469a334c579039e3d4c90296c48803100472c95468c6b15e408985872196040c2da45d38ba639622aec1a528d514fe5e385fc8a07284c0f789bc89ab545429f425383fe094c2ec80d91bf64d5ca5b8c28869f1c8445a8a9f0a8a2a92174c2c31ce1094e70994b2841f00240bc41e3839a075c05386110d26078c0148fea83c7033418c41cd840254920dec1eb0171051e16a80c88173029c8ab407d80fa02e427780ca8173002c00c807d017213e422d40b98032549400a8011039a01f43a69673028e2d4405c41478d82051c0b79205026e1d9c4cf86350cc9051e36081bb0396157205cc01500220734b39836f0016006403e80b90d5a3bd41a7905a81731d340e69673002a004403e81e3039a59cc3a6807d028e0ba405c4147838a135205cc01b03461d340de8015002207347ba820f2d92094cb39800b003201f40f58219017208dc15182cd09aa577c63c8147289a1a7c3c787d10cfe1d543118b5f08e6494c16e8a2c89ab520c0dc84e909a90ba60e682e905ae59cc1b7800b003201f4aef814706c20d3e0c7899f08b5051e008801500fa051c770928d0d5a47ea174c1cd0e9a59cc00a801103c601f205cc01b069a06e405c4253802a00440e68f7517dd078e77a816f026e267c8fd82cd09a907363a581bd00fa094c35c81eb15f60de4ac841bd8d0e06f435f961b0e9506f63a6807d07f649ba0a3d205069e416a03ec07d0af21afc3a5836f003200540088f9f1eea078c0e681bd028e3dd45f441478d7e40ac1078fb91cd501f63a682e9049a49a43a5807900fa020431b9633209a1ab428180190022051c82d42e98e9a59cc3a88019002a00440058f750cd21ab410796c905d20c62334c74d002200547ba800b003259cc3a8836f1f3e416c0c7875f0cd218cc93c8b048cd3002c33482270032264a3afd165232e5934311867d0cee42023a8c36f0afe032c921813720b51d3619b8252841f187c107474b849a49a4b8882528caf3f0c33f8f6680af0dbc2b984650cae5064a5d86730cfa45cc02b45d183de174239fc6c30e671a1c8a84485890a0b0a390c8b5117512162c3856d2e61040e24286b681fb1dbc54980fd1eba040c70140fd952603f46fa4105848e09da07ccf3514be041407c8e0c89eb05e427a81768e3358849b44705abbe51da36bc07925ed1b3e30490148d973ca478e46c98d5e1ab477a8177031e303a324c4b30c911a9652c80d88cbb593c06c4601a78e03622ffc7c30bf31ab495d45c1a53217fa2c0c205283513d60c791a287e31aa427a43298d86073c1f88f8506521c62031c89f11e6036c45880632e0622322aec99f09a914962e18b0c81af035c06c44fb8802396227ac68715f62fbc61482d70b864d2226ec99914f6030c5e243cb89f21afc1e544d59f721992266cafb24e22fba265c9ed018624e21e5c3cb2e890e6e1f4839a895b07dc4eb446381aa0fe4b654427a8425662194c6c317420fc4194913a88370fd402e933287e30dd41c997be819b035406643e38a924e121e5d21b29150ee6543860114fd074601c904b2c8a29240df81d10106005c20994890c5e114a02cd16f00b217021d9c2d71bdd0e6e3dd85d0871f23ecac742f585ea30142668b68865315e428892cc85f7119456542e580b61cfa163cbe91ba22b7a0fec579039216fa014c34103fa0b1c01442938c3e19a20fec029052613bcbcd8029052613bc27983410afe07f4aa0825187fe40b20fec2d503fa) (ReplayFast.packedGroup 6 0x12a62c083b0891f07e42e9447b9bf2036223ac6870b020e4c71480c905ae560a22dc5c32a11081e02281bd040d00d601a8a8488a31db41c4443f86e6071c2bf806102ea0d1415e8e8f264d10ae97a8bc481d329f4074407980f20a54944442781b230a2207d4791c42581a1edc5cb07b51036206959f123110363018c1e880f11c419a43f18f061bba1f6c6eb01150f3665f86b683a701849998465272a189c33e82472d5e074ca2543b983ae48820e8c13b049207421d8c1f901b10e4e1db8336872317dc2fd84bd28510d5e1bd805b04f10d260f58516867b4a3c24740238d1a4712002c02300820012194c0f7009909be079804c83a715fcaf592a90ac507463a4941680ab1ab41bd8055169e387a0e5d4912bd5069e05e81a72a3906be15e827082fb2bec0148aea8283190414f914b1619039600d806381ca018c18c40e58d7e16d42bc942501ca011400c94250d7e16d42bc80e5008a05f45df40e581ca050435f866d044e1aa20bec2290cd9050635f85b50ada29a435f974f00c616d42b6942502822eb45be83e51695050607286bf0b6a15b42bc974f175a260c061812982521e9428e412983d64d0a072c06301ca17649d0927928f9039691e86bf0b6a15e4a128241259e0b0484e80632e9e10142b682eb025212f48bc928f128a036c4588f3d1e763ce4072843f166d04a621085dd14822d6c59b896713ba0bac31d40638482018c0e9894524660ae40a040638d7e16d42bc9425025201142b6974f0482036c03192332f56114422d909d22f208b435488b101ca2df2031c6bf0b6a15e4ba780db284a04a4022841d048248cc16682cb054607640c8819300c611640128223045a1aa44588f251e1a3c4c7968f2f1e463bdc25381e50bca0c046b3406384821afc2da857924660b3416581d903260644bd594252e9e036c0948045089a1efc03188e9069a08849d69340825300640944141a39212f404141298e7248ca074c3b914f1032e2a986950b4102d616a8a7a810b1a6405382d50699007e01880cb068a0b2c00f841d085612c49748f832d05007e0e3834505920adc165801f255212c49748f832306141c01c80e90e61007e00f8085038e0d1405a8e24803f02141a2801f016a032c72e4067a32209ba00fc01f010a0d1416482b705960f740948067080e05041118229164e416483e84a92211050673485e11ccd019e16582b705920d1400f8129010a03cc0a483a5081e1e143c3872723d2019c0a0859f016a398a0a0ce612202088c114907926ce4152094c1f323d6071c1ba83d3264a1ab4a10819b2b11032e0e383450976072a00fc085003e0d1472f80b580720c62042c01f038e0d140798149074a021401786e50e4e02d403380cb21ea167c87b40cb81e60d140e38085005e1b9439383a5029202d403381af02fa1b8437686df0f02032c20683450a6243b40128149248e167c77196031fb502d61a281c7003e403c05a8129028212fc89d4141838e0d1480b4129868a071c05a80850252403425d913a825303cc01786df0f02071c1a283dd1ca64052065c345038e00940a040b5804a071c1a280e8810b023c0499010803f071c1a284b72276067c00f80250251007e0e38375096e44ec0cd834503420f4c7c182cb1cae442c15e801300360d248e5819f02f603cc0a483a5019602d40e880390452177400f80852232421c7d48fe30b6241aa042ca91010a257451e81ef0e79007e194801f20f602144ae81ef1479007e4df801f09ae140c54a401f9562007c55443298e7a2a4482b41d1838e0d1425b81cba27603a60cf8128816b03cc1118e251cc2386c7058097016a1c8c0d740cb838e0d140748db70436032c71a416380ba0cda065c1eb038e5aa41ba814906660e9410b80cb02c60f4c35e85dd0396399c0e88608839703cc85a8027030203b47c541638666071c10b816281970ccc0e382170196058e8688141818e0482065c1c70666085c0f596a906ea0f4c35e85dd03a21b3a01ac3330036017406583910726058c35481cb05960b248fb913b0652163419e942b01b600d4466814109ce090201ac0cb0726072c164913b067a0ccc19483b105960e44361805d07e21ccc292926900690cf634b85c5042e109a0e5c33302c6006c5d0942b0b1d058e0ea8ad101960e4c1c886c3066601740e581630bf216fcbde84b3010613fc561807a82c7032c1c9913b0396075456883910d860174bde8bd302c5072e07680cb0726072c0ea83330bf21b0c1c885bf209e480a0e5c0cb072644ec25a84b72911058e72284bf0b75032e06583331f0650ac00d858e8283182479740cb866603b40ea8db7025101761c58333019601747c18697022651ea02ec0cb28b60c7c8fc824b28ce4ae40a0813702c6072c70986092922017498541cb8282058c2bf94670292032c199945b063e47e4125838b074a072c1e7815f0922124c324801907d9072e0a081630afe032c19983691b1e3a0c3494163863e0b5c8fc824b28b60da419980cb0282519c09b838b02c65e3c1e983a525721ab404181cb029241c49fe8e911cce437c80a8181004e0cf488241cb839619247d38e5a83971dbc9378609171a11cc003841308a9058e0a092b9099a47e4125946702820ccc0e3801b02c649c495c831f0196516c6e880a7039619248b5850106ae3e9c23d91048397)) (q (ReplayFast.packedGroup 6 0x5b5c25d80ed0a4645bc28680cf2be2234c009800d2aa609e4946812281cb1434231408d8a1a431404680e529f6148c27b85750ade14849a585c70a1a4a8c20b92c522d2002422940e587f2418a046c305079e1434072808d0a525b2c9d280450b1d023618285df22de0394969852905fe0f6c2bd857d03ba011417c8013001a233c10b850105ea023481790311c563fcc7fc844504210f6e8b7960922de1a2435b80e525a614a42c64305a9f6148c27b85c726950396a7d852309ee1a5c8b7850d0d120394007827904aa54242e383050bd6106419582bf07290c16072869726f9039600b84f722de0c14a92951501de45bc29484f701ca00240078279250240b4356857b0ade3e14022846d05f2402c7128fed202a3a8c807842507b5039634b8315246a443c072458f89ee425c5f345298b1e4322212c9e9084a1b5c5c2452389ee0b5c57b421f8456087a27bc52321b613dc16b8ade89ef13dc294852325a64d2ca50916f0a1a52348318d011fee1ab400c804507f2004c7f881dd0b8614049a382f90c12167a27bc523269603b4b2284f68a53148c96986970a1a14a407690db2c0a5572294c52320c60064291850d06660af4a2c8051002617fc294459f85ea40c2291c5ad0a1a005c00a80d50a46443c2cf85a08b5b092400780152f4116860228adc8b3f40b42c7c6ad268d163616086c4861701145f742f985f20c2a2b0c33d0abf32ac35b43e5a5d60d821f1c3e507c50086010878a8ab7004c831455583de45f223bc1eb0d49103600d8a7286130a9c00d80e901820c2405e80b7081a5e2c4ca440daf1615544cb43099792564c5e542a7881a2474489860d1849034e069887b112606a444c40d381a60a9c496408d8612024c0468de6861338ac0438ea6837f06fc31e415f8612057c23b434d80360d322abc0a70d390d2616787d305ba0d2434e453f83d60ad2296c1eb03b514962a78549177503de07b8fa88a3f151c9cb451d8d762b8a184c18f061104260848b6288eb015c23a42e586f60b9227fc05d2aa113de2e2961087470dbc1d144eb81423ae2272c43b1c85015e02b83b687ef151c96e415782ae0fda24ac41d17b912460f580b70c01109e4d88bba87cf0e541d943d186da147a0b0d74d02c10cd60de8334879f0ccc10b950a83b70af41b9946707160ccc1e883cf28b21b0c0af809d031e43040ed43679e9a435c7448ef122360d9c81943c5866648a21e1c75b0f4653ba1cec3e70c224f6a1b3c15127e50d5605380e906aa0d9c6124377913e26e406089ec86cf03042064355814e2f2a19ec8b106824d42184c15f0e750bb63058318856b3f6406c410980a60422089c05d05a9018e83b811320ee15b4b1a80631c2655a4a59946483830f9428d40e585ae1582031c6bf00c616b490d406381ca0cf40318f5901ca0cf403184eb0d7e4a3433340e58d7e03943324063a84a46b470986bf0d6a16d427583770382018c0e481d5056a006cb23943906fa53c4a26947929b90ad6031923d1c2607547a240638382384c35a86bf0b6a13ac031800b056a070c1e2866705da5bdc81242edadfa5c1432542b580c607e415a86bf0d6a16d427c82ed00360df2176d23d02c10ad603186bf0d6a16d48d6800b038213ac0089425247a384c343961b0e2e3b7445581d9287251340c8836729e21a0400a80c9242a23a415a84b483831afc35a85b509d613e48d6923d00c6384c17683c303820d34b23816128720df4455944d29e107061e1806305da384ca1286b50d7e16d41bb81c9038204548b783092d1a50e47c94063a47a006c35f83550cca0e741aa8062873b0d5435f921a86ef52cca9143559c2613cc213433d8d0e1afc8ba42b591e65aec446405389fe0cf4357801b073a0d5416b91b100a6157c15a4053873a0cf435784ff06aa0b5c1bb857100a6123424986632486001c008959729f90e76029851107390d5619e86b90d823d12125c00f00223ada029c24b0026014a125c33d0d721b042b886af049652ec1aa801309221474921435589fe46d400c800d2a5608ca125c01b09fe0cf435786b90d820ad473b84952361014e2b8833d0d5e119402994bb0922092c921433d86aa15c419e846509c9125616b8f44867b14b429f835509fe15c438b8e7708c250e429286b70bfa0cf40088019092a13dc2ab80c9238a30a22abc39529e114fe1aa857109c914b61aa85710e2e0ad4272c0190022124a1aad63506aa014c27243218d6e19d41af40538ae211947b286290c4e04f433e86371f72490c2b180530641139627285710a5a0ae4b359243027a4ad2296c3550ae21394333866d0a5a14fc921829f0466001caa784928a7f04f4a6593c08a5b13dc2b881f30542159c09e924289cb0d542b8871708c20ad42af85250d6e139419ec2b50cf60d9c0d0928f067a25d433344e58ae20d5438b82b50abe149435b846109ca164c19ec33d251e5bd2292c6b30cea0d92272c5c70ae21c5c15a855b0d060b5c2ad84610ae2164c592928f09de13dc24386672d4e2ecc11980312b8d0d5627f835508ca50e21aac57109ca1adc1aa92b489cb19cc2b885632782149427284f7250a504c33345258ae259aa28ed4fd1e89140e5968c09035226b227fc2c103ee139e1b688ac899b0da434382cb0a7d13162c88ee889835084b3144b5916246e2107c007041d) (q (ReplayFast.packedGroup 6 0x213a037c00b0fa2170c15a85db08f60f7c42b911527a901b600588590b86145c15a85db08f6212c1ef883b0a8e1b6a032c00b05aa1f443a0803b007e207c10185c30c9a002c06c93a1028a2072000c00b1072029c09c800101965b8c00d8034800320e4000883700ba49c442d4001907204e40a9806506660002032c00b014e14b48ab4001907204e40a981d30016029c01e8001118e0194037806d01ea09b4070804481eb00f401f8fc107ae3dda070c05f00c901be326800b008200fc78b8f2704d609b4a3a8045090e1b2a036c0f5202a05b47e840658016029c01d8ed6800320e409c815305fe0194000806d00de00ec079830307ae050c74980e10e0e1b4c15e82ad1d85050e15e830306e6513c989800b014e010487d81430016029c01f93e52136002c326826d28ea0114ba5883086070dcc326803d008200ec01f8fcb1f823a6ca3a826b1fa63f1c989865322163f320e9c0151535054e005880f0226200209cc153027106960fc81da82eb1a1c2c08e29104e371c571415382a6384c418415380ba21d209cc82f00ba21a205ec55700170fe40058838813b006c3ff400b801605d440a400b827200ec01f81d300163a043a3871f18ca219a005c879017a074c005900710c9002e09c81a910f202f41a581d300160fe401e803b19f23224672809d285902f60e9801b027202f445987e518ca1c74167940305ba1fa4bb087e6817b006c4118139007a00ec0d280bd02a61c7416792d483a748f443c417590be033409c83f91072074c0ba886683a7319438e82cf05be547c05b90db10ad05d641b836d077e21e209cc00b0ff9039e00d881a819b006c41140c7904e123c422400b90f20fe491e800b10bd03160608bba801720dc005833700ae20e41b78867102a010401d803f2d2221dc74087470f2e1082005c85f00b60dec2b9800b02763dd40e88175018e577c09d8e2f007a00fc01d8e99048a033409d8e2f2ad20312066c57306f604ec0ba8f7508c203140ca862f0106005c8ec40c58ae60dec09d81751eea159400a868104f24a349b4400b8016016c062813910ea0dec020803b007e119499981d326163af4b638302818b38bc2328874801715cc9bd805b06f6219c005817510ee2124717803d007620c42688467138e3a7a005c40d00b60dec0a4803b019a1bdc08282470016005400c80c518e503362b9868522ba109407382bf019910960fb805484ef0dec13b8275002a13d2210c47d1091103609d8830818b0194000803b007e37ac75f80c51d750a76124829c87f3462c43c43e5808200ec3788eb286af04ec2b98375007a010401d803f0d8217f43c6867519c233a463a84b707ca597404f80a127d10c2e2e4869905aa00a419680cf0616032c05f8357073a27621abc35706150f6e1248b6b0cae3c1431342e58cfa143c23482e4865b00a41968bbb017e2cc418c83718c22147a196c0bf0632234405f8029028e032c1ab8b2f0c220dc41ed81eb24420cb21edc9e11e662b121b8c357017e00a4597861116ea140426b8dd486af0d5c30887bc86af02fc18c432d8036291205fc14706160cb41ed835706f2051c05f801b07f102fe0658371177627bc5ea860d017e4884151971515a90dc61f593db0c1a0dc49eb43f994e62a245c98a6087b70b540a3834101964f741f583cf93de2b540e88bae86af0cb41858925179a49749eb432d9e620d02185c2d5028e00a41a080cb13c6082656681d116fd03361bd85731f3e0d5a065c30b019a00a4053820901960cb4b718a750052029c9ed40cb84120c2c8e580cd0052029cb7182090616006c53988b3146e032c0d686a10fb61de49e68a8903c62a0453a93dc8413033401480a704125b8c00d894c819b081c18583cf07b60fe45ce840d0fa218b418c80cd17c510368e5916112410fe618581e307f21a7405386111f2e0c621fcc01b0fa21d541fc860d29862a221fcc7d70db2006c1ed82572dc62944544962514560aac19b8113146d0f6e1e7830b17fe078c603860d2dc610321e7c30b27ba0f7ca92430b8616029c10496e3003629cc445894d150a29ac02b8a2a86170c2c1e7801b2f361a64aa295b914e600a4445430b861600a430696e3003622a21e7c14706f200a41ed923b00360f3c92e938a87b700a40f7801b079f29cc451888a8617006c54481ef06e24e2a104c1490682029cb71801b14e605241a080a727b60f7c4858a610a860fa495e8319016e082205cc0b906810c1665c8ca90ca63302117d41f00e9084634488f71b0d043e63287ee819f0c1400b80d1060a033c004822f1e620234a8a8afd03ba046c8878bef06820c64087928308e615345c040cf8422023418280cf06990846182801706160c14798808d2a2a033c108410fa2f2268c087853d234e2cec210430b860a034418583192022005c805843520290c2e117830501a245bc185900d2856517c971430b860a034480980091c4a10bc18c4305a0c63cc486d8019061508be007855a84230be41a0888481a30fe48318015205a1ab43df808d26de1d8ca92951501a201140ee834d05f233e2068c2bd22de40b4a928763008a418c356808d26de3b54887827104f2452c003822f0422462c18280d115b90c16022918b185108463df834c811b07dc0464123844e09d2046c08d04224dbc091421191120232091c08d2da2) (ReplayFast.packedGroup 6 0xb747988341091e207a020c041017900f63aa80c68077019401f87930e3621d400083a5007a00ec42f806d00de0744102809d028a207c73f87f6813b00f401d88191cfe1fca037c06500da1e4c037882f028a209a037c06503f200fa036c175007d019601f806500da01bc42f406d807e1e4c43a8001074a002c0228139028a05b2032c04100c900fe3a0801b00da07ac01f80410f26215c032809d028a21ba032c8750016145c23d9629107d00fe00d80d500ca01043a0800b01c200fc4089485101500fe000803b007e3a0441081ef10d503863a0806c81ab1d0443a800b0b860ad40f5801b00db01b43aa8142818f0b7440b406590ea1c6c06a80410036038400580c7019604242e182b503d61d5416e8064821300044308c650fed038643a8001074a3ff41be80e110e2585c1a994a081c3002c34e860b07960c6206ac0d5008221bc00594b103c621c206ac87500161a640b040c78002202463287ec8083006c020882280cb1ffc000800b14e6032c08789b7103d0106063874110ea002c01d803f01aa0104400940b105e170c03282b48083010406a80c710ea4e240f580e1105e0ff472c40e1818e010443a800b09ee00a2020c75505ba0354063882701c22004005879310ea010401d81eb008a0b94855877e81c31d0443a800b007600fca05806d105e07ac2e182b481ab1d54a60817302a6038400580c70e8200ec01f80d9008a042406a909682e7054c070800b0f261d04020803b007e0f7c90b80d902e6502c23f880282e71e4c020803b08fe21120a9c7552982031c43a80e107fe39640a984650e8200ec01f810882a70ffc3a0803b007e2d9c007909702132164a05880681c31d5443a80e129821e52070c8750eaa000400583a501c20744a60804481c3000400580c70fb61de43aa8875271207ac0d980450d0219fc16f848923d9031e43a80e10212031c420882906b6212c063c0e102121f6c3bc871b10ea002c01e803b007e031c0a9817302ea216400d881d105a39fc12480290fea029c0308ec082eb07ac43a835b2712006c40b4173807a1c6c43a8001074a00ec421801b103239fc41381d10fe5054e43a8001074a002c0a9804502db210c0e8882682a701bc42c8875001600044168383005101be43a800b008200ec232835b003620bc40b806f005201840538eea818f04242c085c9018e21d2084c09d01cf07fc084409d8e8200ec01f886f01ce21bc3a088750002002c01d803f013a032ca058e8104c60a8c00d8819103a2a24279923306610276401809d007a201c38d8875007639fc40080570fd904266fd887481c3002c23880e10212054c06c886e82a71d543a081eb00da006c0a1c2dd0ffd0426238813903d6042209cc87500020e9400580d9008a21640e8882e82131d5400d82dd040a207a07ac2dd1035039e402940b01cd03863c9814510ad000600088390016042416a886e800304e4000800b01c203d4350814303d61a9432e83190a8e214a0a1c01b02720384410800b244203d600d88210016145c0f581f902862042070c0e11072002c982906901ea075c053832f2e82459c8b6801310e2576c1f24143807600fca0040e1801620e408482d501c204e4435814322c621c20a1c00b0212038409c883905aa21ac343883706d200040ac886522c21a7c34e87eb0a860bb42eb88528273002c0008139281221c209cc00b1072042416a916310dd042600080bc81eb000407a40e1801620e40708001063203d40eb860b2e8221c2070c8392b4620e40058109014e1be409c886f01c2036209cc00b01960ccc91488148213000441c800b05aa3fa407a81d70c725d04430925722c21f9a07ac69d00150386020803b0022094c775400190721f4400080e101ea042400d81390d1241042b781430bfa20ba0a1c741001600ec01f82d502a6032ca05803482731c6c09c8143106d0516020803b213d01be38d803d007601ba0a1c00b05aa00f401d927102261fe45428e7f10a104e601e803b103e20bc42780531cfe0d5c3fb4109905a002c42c831f05a903d6005886b10e6044c41940e1803620dc3e887550e36002c07080f509521d54084813900a62074bb082dc8273170c34386c1269a00f401d803f06ba04e40a195cf0ab23a620a1c1390c3e41a209cc35d0b865b2431188712bb60f94982970b24f1042636081092872002c0eb8041007e42c207ac369001600f401d882105be02dc16e887303d60364300873f10a639fc42e83b70ff50386709831f10e501964008741007600fc10140019072000400582d510de006c41180e10d0e01943e88793008200ec07a858102ea38a4a0a886308fa211a07ac7d10eaa1c6c005803d007603d43fc8e7f05ba14fc42840f58fa203d43aa94c10ba503d63aa871b001600f401d87f105ba39fc0f582b5105103862e1887480df39fc3f8406d807600fc132406580160b543e887550e8200ec01f806510d2203c00d8a8505be099405b81eb01b201b49e3885080db00f442d871b001600ec54288311cfe11d43fc4065902a01b400d806480db002c16a87d10e8200ec01f826503d601b40378741007e00ec13281eb00160b543c98755008a03641ba8573105e211416f813b1b8e02dc0b981cf10c101be3e88741007e00ec13281eb00160b543aa871b007a01bc41782df00ae02dc3fb8e7f0b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x177c2f685f11f563dcc29c813900561b7c8fe828502020a6c7c04139887a5cb42418f9882030a141f78f80817b022424e8fa90946129c24e84ab04ae160c87e9143227244c46e6852f0a6604e40808f49017a10748cd87d5061e031c77e8481205d04066e6801520d6050c341830f03564ee4080414384ae1874080d0b304ba003c77740bd893a373425191390956450c0358583017a40bc06386830c3a39248598efd0f6a0bfc9649086817b1274035807100e6040401786df0eca48d405e4139894e127489885330a5e373425191390956450c87e806b00e201cc24b80f3022a04448178f49028600bcb2b81390dbe05240a587d50d061d947f193570c3611bc1eb80530c8a0e1c1509118828712747a48025177e039c0098eee82731274035807100e600bcb2b86df0292052c3b28fe32e2602f61c39118811312742558089228602241d284a3094e12ac0398497017a378489f9107226e04e48cd91a10a5e050c7a7814500223bcc0739035015604540c880c703b2078434185b30b8a11bc31a94a4828b0e948cd91a102863d3c8378145217209747798b592c2e49520a2c52f1bc205142f587b504420cfc81a90d9074e44720a2d06f0bbe009484581e5253e47f436f9687206a02ac0c892850465050e12b800f002a3bcc837825f04ba436485c80ad051e0884168901d2a5504e62559107074a01ac0398257083a00ac36f91fd027204440078ef3002a41bc12f825d21b242e4056828f00360884168908b0cc64f0c17f905e827312ac2539137228a112c251913f220e0e947a7813900223bcc0739035015604540c881e109f216cc27687bf29660d3493787b52d120c2209cc4ab00d610742539137089644ac01586e70f564514012906f0b9604e486c82ab04b2185430c90b90bbe029c7454139895641bc7a7806b083a129c89b844b00561b7c8fe9145094644fc88383a500e6125c00d8221211607949e1929f05fe177c29785270a6604e408a919f01d640d494780e71cb63bcc72c8b5882733bf41a688cd238a48f435686af2a5d02f604484ab19b902262518257011202f47c38fa101ab39bc7c0825b04b23a5c0088f6e817b022425180bd04ae43dc7379099002257ea05ec0bd0112128c24b80d521a604dc856829b027202ac05090271dce0e9c07391130dc63d0a09cc171254a54cc889413784b6096477381318022419a06ac0d51ad9043e06388c281cf040401040d5894e128c07082ab01ce03545ac8e23294a3bc476f81d7087a16f437387ab0c2e177c084d19b09de190206ac2571cde0e94035861b0212121c7b08ebf1d5e04c406a8edb074e3aa4055819103c2108c191919a8213186c12b8e6f00e245e40878259021204dc757413181e649b436f821d026104de7788019002a3b7c63985bd0dbe1c440598339247e04c68ce8eb48167325c02480b31d410426050801102e2348c83081092a61043e6a98ebf014205c47078109818e4d2439740e784ae39bc12d8d548087010c757825b214a16f436f871101ce03d600a8f1a81cf354c0988fc5009203cc08a80212001038e0218eaf04b611c42418f61214a16f437086ed00960524a3c80151f8a053c78d40e184ae44b486780e11dc6096c73790a881c32d64008861f20ca096485440d585421b32066c14909d502f604484a3094e127424b85831f5202f489883a50a5e44e429990fd21aa3734066902f074e446415086e3062606741cc8f492d0e1b7c3888ec71fc60d6434193570c3611bc0298644819b373412b8115018e1a0c30e8e492166057c12d8eee818f0c3c39740bda1fa43548988dcd074a14bc3ea830f0e5e40bc1d391190542190a04fc43d0631022612b83a516be12747d4914104ae0e945af849d21fa160c2519139052a125c7188241205e0224053801b044e0ce419d906b125206b453981ef17ee506c6fd846a8113127412b8b5f094644e487e829500d6125c113906b01120b4404f8eef04ba42cc30f952a81130a54718902f0cbe4a3c3df8197069a3f8c079811124da4b847a440499dfa0c3c9a44021817a060c0a880892d0e1b9439381b10b3a08fc36f8027074a012412b85d5018e061c0108d6d16be373a010d23104ae36546ba8ced0042356412e82871a52090c10d81e91a8d00860008dd9015a0a3c1108d47004249ec24b80cd032e020a063c5d5017a0544b4386e50e4e08fc0c180890dbe012412b8027003a031c12d82a51ca2355406a8ced240a369a06ace6f1b36481467540c7817a060c0a880892d0e1b9439381b10b3a012401383a504ae031c6c28d5d16be3652063c18302a20224b4386e50e4e06c4024802707521dd43b087730e8202f42ce823f0dbe1ea48fe83a5018e038c18390bb04c24c1c0398584819b33745af8cd2818f095c06382211ad9031e6968d3d16be351a05ec1832d0e1b7c3d487ca813b22c4053833c80df12c4863406d86ea04dcac440658a920c6201fd0351e9e0544779403d85d632c201dca4f1296011c4dc400baba2290a000c0e70002002c01d87d10d3a18344374001801600ec3e8800110e252c4073886e800321dc43a85c50016000441b8fbd2c2e2054066940310de018c37f834910ce1ff438e8c648077006c43a803b03d600fc41b9003001600f4020c05b008900f63ca8874807700f43aa803b008203d443a803f0016) (ReplayFast.packedGroup 6 0x555411d81a9120a0d7c4c286811d2901c60248bef00d22d340258a3b17be006c53595af17c648acbb18679016e445c16f83df0eb21ee4ba485d117da5eac4fa404b80922fbc91e804917de012c5ed8baf003629ac37e80c10a8a01ca035c0490d222fba024cabd00d22d340248bdf00d648841fd832e80d701a423b8b4c809301244fa80cb2dc601a45a681d70c1a180c5f684c917c501260248bdf0b0201241d88bde809301a45a6869900d62c3c02480d1175d01ae16382d480d301a4044801b14d601ac038860b0c222f8c45b8bde80e301a4038807b86723642038c01b14d601ec587869900d2032403892212ec22f7a03dc06900d601ec06680c701aa07ac16a80b317bd035600d953c818f1a843e88755003629ac06382dc819b2b7c02e8be8818f006c53589852ede2ebc0f580d7008a2f7c01481ef058e27d203dc61303ae182c5f6974117c501a600d8a6b00d22fbc482806b0d3e1f443aa807b25aa261203dc07b018e26dc5ef40c780d22fbc03d8611039902ce20080d880f701a45f7801b120a29ac97a8bae80d348f4482868f003629ac0358bdb00d2462c58786a317da01ec26b939b016e4cac3d88f1480d302cc5ef868f175e01a499a8b0e817b03049d540b38d1e4cd4587923d17b606b400d8a6b00d62d445f684d700f63de45d793730b4d01ee5ed8bed09ae4f2c035c07b120a154c2a7806b17dd01ee03d8089a33e2fba03dc5470a9a2ebca158bda80e301a45d78bef0c220c2c1a096e302aa27d2034c069009301c45f7804916fe0fac1b893dd169a2f8c1bc8be88093144c34c807b0036012203dc029014e01ec5ed80cb0a8627d4350837b11dd01ee0388029014e006c53596e313ea0b04bbf4071803601a45f78bed0c1a144c53580492dc6455c4fa81eb27b6487c4a383eb016e4c345bf4069957a01c44c280690182012a034c6850a2652ac1f58adf16fe4d8c35d8bdb00d20b7c039c75b0f4607c2038c0c32a3e1d6c3d1851900d201ae91e8bda80d31514025d19f120901265d7898514d6030c5f78479068100fe01f825d04be352201fcd1304b63452013c04f1955008625184a7092e160c04480bd01aa00840138049015a0a5401290ef1b0e43dc9018e31032e404c7e78e49235e00fc3e28f2a8093198412b8b5f078e0f241e083b5044e0ccc1a28efd009219d43588dc91a460d842dc842d2216354c12e8c9680932d7c0568661052a088419983451dfa0124649917b028601a429794c9049a0404b4140499dfa0f041e480ad004a19e4024814302064ac428284d30d350126299912c80871aac35983d524e5009e251802721a6010c0248ee7014201ac0b88f43222601c4813804b215a0964098407180e201ccb438e4f0dbd01ae024800f1dcd012612b825b237a42b2021c4a3094e038401390d3092e095c02180491dce097c833804b204e039c00a8f4280970644b6340498536187405084db254a065c8138fdf235e003c7a14043826e42b2013c4a7094603840358071004e35ac021861f1aa61f8412d8d230022325a021cddd1ad6361c338825717362d647118c971cde010a013c4a7094603842c1802700920424a52404997364abc12b8b59092e00942f485ed00961a0472681971cde426475780c70312012418782e705b23c6c18d8f9b06ce47041a281d713f1012e2f485ed2f0d009e25384a301c214bc02584a70946038430d803f004e1f5431f861f2c2e009407580ed082e593492a90991d5e044417382d91e36006444483450fbe01ec8b2840f02de05347eb843d12d101ee36a88828097129c25180e10c3600fc013861f004a45b4937853300960a8431b91f32132045408883672382396a025c0eb2336480c4cf807a807f0a7c2f88e8d1185009e30d861f094e128c0708583007e42640598027009502ce30d810e80973b2c757900901ce03d201fc61b0c3e095c2758487002245e4afd80492b4d009e0388583213200fc0138465021e3aa40258ea1032e48d46fb8efc80973abc8d780f4804f3bc4757917900924fb40138edf0b7a005436f8f1b0e2202ca01fc06b00e2160c12d90b701c645e4024804327da009e225901e8043035405e80890946129c255806b04ae160c2678de1007e012c89b90d9027212ac88385830946133c03880f3022a044481a8f4f00423bcc06680268273441c09c9035018e1cbc3da82ff028904e609c82ff062a0c3c0a2c317211614bc34185c50c42466c85c841d259104e677e8fe7235e3d3c00780150f35012e25584a7226e00fc25580bd01aa160c25184cf1bc2022424b91070096089c09c4143878e0f241e0810322f25dcc9584139a0de37ec8a280ad02720f1c15b83c907823c3c89d81031caa131c2c591788273095c2d485c50c4245b485c912b04ba172c7798b19163a13ac243910b0c0e45e486583bf163d012e05684ab092e198c3df906905724a3c9528197206a3f9c8d78f4f022203bc1a6403f895602f406a85830946133c0448b59007e42e4779825d04b641bc86c8227220d00fe2c1849700e601c403584ab0946133c8838257049e0a64a958e2316b211ac2388ef32256436488e914504be16f483786df0dc200543b286ed070a012c17f872f007d035625580d519b9040672a908e81ab128c7d084a71f3a02f424b825702024bbc06a8f86820302f403582570b06)) (q (ReplayFast.packedGroup 6 0x8440039626815b1ac434386b30d561a14344868b01b61582052c2cb00f30004337868501d601e461c8221203a3d1203cc0c71bda00042ef8671015a01e416880a501de105cab282211b0631642088d7c81df031c0008ded00f20b44052917f015a03ac18c94e101de374c63684411bb903be342868906321a2c0778161065a56c460288e10a820e6a0b0c687183103be34386850c1e184c5fb84d7187d03366c78d830886316203cc6710cde01e2056cded0ce219bc0568e452bfe0b42063c0c701d603340d0819d12c9033615983a0818f031c07580010d0e19c433786750d0a088493995c90bf610644c49641167a37bc57d830b15d5031e00080eb0566095c35886710cea1acc355868501de2bec15d832104d6321c53896f1019a058462c80c72ab6105c2b58458818f1a1c3428689018e0844238826e82c319c433782230721033600080eb0d6619d415d8161000219c4aad96410199058618c83e91af2005c01340ef8d0e19d43428689019237bc0be8aeb15aa0cb41a08c33063210141f48d7881d703ac07780010cde19d433982172dde068429c40eb800219c433780eb00f3020403c40eb81d6000410b9039251d03ae00086710cde03ac05482170106054620c85fa81d700043448217263a0c6407580a702a253840818ddc82a319c43378e450b8103ae33a8001042e558498e86b10d5603ac2dc92970b7d03ae18c80010d0e19c433786b30d0a1a2410888f705ee08b468285fb05f24a641778bbe81af1ac435596f31349033615f82b3191502be35886b30639024e01c81bf015e44ea000c0010d0e1a1472d8c40800300041168c3880ff1a24308832d068230cc18c407d8012009a000c1510cde19d434280eb059601f46128929019a07ac11a927301263504636800100fe03bc66c832b01f64a34685400198da0ae41608673251e125c4d48de302da370483985e7062637946d18b5f051206349ac80011ba5024e16580eb02a21a1403e8c25125203340f5823524e60ae406b8c5301260584947816da53212f4b9c41618cde19d403f80ef0656331c94680fb19e1024e16086750ce634d46a2843116be34ec04986f31a6e12e494790832bc1035e16580eb02a21a1403e8c25125203340f5823524e60b3415c82c10bca178c0b080ef06264a3c4d4816d02de370c6cc8dbf16be0a240c680d71b7505be94c88d682db318425e8c7082c31a1403e8c250bc617940a880eb05960b3449480cd03d608d493982ff0582193433786750d560cac0b6816118e2312c5af81f3097a319c6358b25251e0e5494681991c2e313c626841d09be1c240c2416d9b8607cc9e8416182a219d433782cb01d61a1403e8c25125203340f5823524e60cac16682c10c9a058466d8b5f03e612f46688cd7251a110ca408cc30dd21e7426f416182a219d433782cb01d61a1403e8c25125203340f5823524e60cac15c86ab01f605843328d0f03264a620b0c1510cea19bc16580eb0d0a01f46128929019a07ac11a927306560b34339815583e614e2066c66f0cea05840669273044e314468885e50bc6346c69384bd251e03bc662832b01f6064c67740cd846a0054013407d82a21a1407582cb05720b0434386710cea1acc344868b02aa058403e80a703ae19841a686251b2608d4697816d049a03342f187290be607741a08f55122501f634482cd05721a1416086b10d0e19c435986ab0d165ce40b080a703ae0d347dc8235002a157c19e807d0dee48b4ae7832102f9058669282271b1d055616580eb02a207ac11a9273014e31020a9c161063103ae165815302aa19840b782b90d0a13bc338866f0ce6267c07585390b265a3c3118f4482df054c0aa866102a20ae418c80f302de35046368de5051605d46da843b1bb905d63438689080a120c24592431b9632640bd84a523c105be18c86870ce21a14344817302de1014241916d0c4635140648c2482e710f4616416f863219c43428c5f1b7234cc21885e31b5230948cd8623019105b618c82351b1e316421e84311a9e0064870415582a60b34342816d184a5ce4b78816f02aa235a0b7c3190c0a05820b6d7390d0e03247dc815506320bc40b0d27926b105560758f712de6005ca1b415382a219d4ab041518446086c14882c104420b3410c8d8718b2363c0a884452df60c620a8c6750ce6345c6c780a711b602bc041870101de0684838414f848e583413a414da442124490f414b8a4a0c620a2ca73084e261a087c1ff021d038e0718a848207151c0814143ae02011209cd587125104de6ff96c4812b0064b04401f803e0252098c1932b7501be037819b232504861b68ecf113651340ef8719072e0d82066c26900f9026604c849d0199043ea6f80d882132a142788c14820715345dd40978302127c04b83890eda0332080cbf9019627ea07ac1eb01c7029c91040e180324c02000c0011c6d035e0008e3a81ab000436340d3800248ba066c0010df5009e0138d86818f140420282f505d64392059d377024224a2044c0d301962212025c2ab25ca543c02540738ada161c45340718a22104c2c8853480d3011ca38404ba7fe4522011c069169a01245f7804b16a203445f689f500922fbc8c58b0f00e22f6c0348b4d009628ec5ef801b14d61c9415581ef2986545c5f187590eaa0dfc0118adf0e6e1dcc3579149279a) (q (ReplayFast.packedGroup 6 0x1a14343868b01d207bc60b8655186d01fe0008d711a4a09646ab401d987204dc000803d00761a1c35986850d121a2c03f914b06220ce418a801d00f20d541538279011600043448ca9199248640b380fb19e5022e22186552d560a0461d401d800200c4959801d1ae2368c66c82810316034c6f293cf02a6372c20e849901a901fe09b8001006200f4959803b0d6609c403c8d711a4a355c03f841d02a649346f2407f800200ec359813704e201e46b88d57007a08f469240798d0e1a1403e8a06807b00f410e8c58807b00ec636807d0d0a1a1c0008c570062319c32a8c170d161acc628817d2c1256c201dcc41000230dc2ef8031007a01e432886551bae17c46c180311b7610c418c845500024acc359821d010e00ac38186e11b8a1bb425c8013192a09e404592ab08e2052400b803b08d501e601e85df0062085c03c841d00fe029400092b30f5a1ba4015407f807a00c403c841d042e08546c1807f0f5a1ba4713407f883a177c30a807f0c2d029630b861501431aac344868b06820cb40fe8084810f348410e8d8280f31a1c344831900f210c42218dbb1b5617c420280130032375c2388c95010e348201ec0310d0e1a246338655007a0c6403c842918be318420280130be211c4622801918e23144043c283240d00f6ab18031988200f401886870d0a4bfc72d407d8ce2029c0eb81412e3500ee0228172806300c401e844b17e100c601d803100fa033401e844b010e028406380a51a35031e04380010d6609e4344841d0d0a1a2cb3286e10dda0294647825f2556052400b8045099632d2052c41d0de5028601e841d0002028201dc03100fa033401e844b083a0004238848b010e00ec050c6f31ac500ee043803b0de6346a01dd6650dbe1b843bd86ed011605fc647403180fa00f420e80cd000200c42388483091634746b2816f192100c601e844b17e21a2403e80cd188200f42258161014a107400086b30d0a1a2c13c80a1002e01140638e2302da34546418ca905a600ec01884ca82db033402280010d6609e40b0803d083a19bc34286890d16060463d84b502da20f49b6914a830331040668045007a1074a7481738d0e19bc34286890d1608f412f84cb140e4db465340c780021acc13c86850d121a2c68e8d65192232dc12f84ca8143021c0008149014234746b28c910056493c95540a18d621acc00b80c680fb0334620803d0896058405286b10d6601f463180130906005c05080c7ae8659c40bc40a58ce219bc14f85f5018d01f601e844b17e201f401e844b18c20334628800118ae107462280a102920fc495540a198a2000462b8c4504be1acc13c86890d0a1a2c00b80450996312203ec03d089631841ee84a1019a31440008c5708e2122c1f68c44807b310406680010d0e19c434283190c1208cc01e80f3014211c40b981850906122c05286230be201f40c093b6830b317c2228dae8143310406680010d0a1a1c11c803d068a08cc304821706321ac433886750d661aac3448501080a5af455d84af0be24a2c28280a104f202943128623283e4d7c88840a580021acc13c86870d0a075c8da8184807b310434386850c1203340008233042e08e418c86890d1649cc0528501080a2aec25785f10a0a061c022809d01b600f2052c0cd0002310434286870466182410b83190a6e19bc33980a50be2571a052cc410632033400086b3032e23840c4854904f231a400980a4832f19c42a981d718d2188c24180a483130c6462080cd00021a1c34288e1141a15246918c691ad6097c052848b192d061e00086870ce21a1405094610cd2189401f81d71419061601f8a0c83030004218804d1ac6097c68d417d98a2172c62f403f800200fc6418c7b04b23202063c671052e084c31281d7018d0586066816082f70c64344810311b502b635886b30d560c64056801702eb013c1e6416f877a022a0b6cc45047a3202043c0010122021c6414161800208ca066c019019904de10e8c38819b033434281370d0e396a075c1d703e903360668c39082e03aa0a8c5e5184904de35886b30d5603bc00a83cc81df013c6ee40eb8ce219bcab840cd8632033463680d7815a0292066c0cd02e60c62066c31918be02b46d740c78ce21a148a58625185102be00086b30d562e5a056c445087636d2052cdaf012710f46ee407d9932323c2188c4480f310f421a8c6680db0c646e98c6d083e00346da403183de2faa000c0790cde19d4018806d150601e41da800100fa3162000c03100f20e2c1dd83b5000203b467b86b10d0a1a243458d87004e041c06d800f1252121409b400180da00c403c80010cde19d419383b52ddd01b60188217000100c603c80010d66029415b82c90062031c1108c591b1e035c93e80cd00da105c57083192d7a070c057843d015a0bbc6bc406d818e01e416482211b1e000405282b70062316406b927d0d6219bc35986ab0ce635f42188319012602b40dd806d1df60f4a066cc590bbe03346c183190822105c6be40d78bbe19c433784190b6e35f49f084110ad6360a063c0010ce219bc0a88079227619c40009565063200c40528079018e0d1405785090199031e33880012aca031c06b86850d1223dc6ee40c78062029400086710d0a1a24ab2831901ae142447b8dcd088631a2018c079000219c43428223045a55940188009015a) (ReplayFast.packedGroup 6 0xdc0f34067807a30e401d8075197619cc1188066807b30e401d8075007a000a033cc39007601d435886b30d560f3201dcc39000600ec08b811d286d00ee016800300ce30e400086b10d661aac02180a700120f32016c02d00061ac4359820e805b000c3378673007647bc016403d822e50da016cc3900ea00ec01686890d1600f403780791b9a16646218bba80f31a2428a8c2f177501be03a8003007232ec35886870d661aac344868b112202141e6403d807a01bc0278cb080eb000c344868b023a036a037c0030cde19cc94d403d80021a1c3558d6b1b9a16643368ddd0caa029c0508bf4807700b43448319020630e4001866f0ce6002401d81170a7100ee34386850d121a2c6ee809d197500b635886ab0b7100ae01c8002803b0034001c01d00025e4401e800308ad0086000973a803b00f400e803b09fa00842588003000219bc35586730a76067c041829f0ccd000e000800318ae008425d803d003a193433786750d561a14344866d0cce48cc27e807d235631a46258c5d0056314c1958301069e03cc11b87530e9e1f3462781952d8e046c03c8c548057000c63680210976007401e80010d5619b427e8667235601f401586870cde19d43598685053e267c9e98075189e0f548a788972c7a029c0be8b1e805700f400e800108965112001c021097600f420e801d0c9a0004355807d007613f42258667010e46ac0018d971ac2333c04880ff24f600bc69986e7053e1b4c9e987cd19f9000e03e803b007a112c04380010056332407f80210976007427e86ab0cce46ac6af841d005a1b7c90091fd00de34ac0b58003041901be01e803b000201f4664801d0d56199c27e8021053e267c9e9806f00ea33cc671914f05fe4622015c0210976007401e803b09fa0004355866723561074048802b0dce1b4c36f9201012201f401d803d0896021c045808f0502024c07f8ccc811f0074326808f055d024e00e80010d5600f401d8667053e13f403e8021050209f46668d4b229e01bc17f8fc919cd023e00e80010d5600f4333829f09fa008425d82570106008400e86750d66583c117408b8da6007400086ab0cce00f427c84fd00421934342808b1a82331c69880ff05021f34573938119e20e9412b808e811719d4337832b0da6024401e801d083a193413f90c305620e9404580f301fe49cc665408b8122022c66c927b1b45022e369801d0c9a024413f82b1074a095c00086ab0cce00f427c84fd00421a1404587cd24f6330c047c19506863ee4075408b800208cc0278015195d021e00e80010d56199c01e84fd004219346d78d6b19aa37742de80910dce07cc3698d9f05021f341588d05074a18bc74e829f01e649ec69f407d8a62008201ec03d063202b4616403d807a31a203cc40b189100f601080010d0e1a2401e80791ad636bc20280130a6211c464b80170032335465d80871a4501e60498318807b36f418c84311bb90086010831900fa00ec00e86870d1200f4279840501ad00f603e80210632035c03c803d004201f401d801d0c9a000434386b30d1210142458471002e006404a94e902f6325c65d920701ce09ec4718d0480f3008418c807d000235ac2228d70807b376c010831900fa11146f140218ce619bc29a866f0ce614e400e80010d5600ec333844b09f213f4045807d0c9a05c40108d6f1b66378c6d08091050216f437386d305621f341d28d09022a5ada010c01d0c9a00ec03e808b09fa13e400086ab0cce00f422584e90042365c6af8cfb1b4602442de8115032259b437381e10e961b4c1d2827b0561008600e864d007601f404584fd09f200043558667007a037420e818d00f235ac04882812d56008406a4079803a00ec27c808b01ba023c0278078811f1a1434482e8807b112c20e8001011e00f46b08daf020e05c40178d972d721b9a01ec001007a35ac6ee85bd02e21b9cb5c8d9e807b0004344868b0b36041c272905d177629cc372814901861c9c01e80a519520e9c0b88cae814b1a24345811101b5022e03e803b003a193400086ab12ca356c0458cf7014a13f46c38b43089635e433384e50dce05c436987cd1aed029618c808b00fa1ac435586851b0e16e421d82111af2005c095408b803a00ec03e89650116361c0528319015b111405640a5832202ac27c81e1021a009a045c0010d5602bc333408784be0ca203ec66f0ce614e401d807d18d2000462b801d0d661a14344804f1892003c00a8c4504f2314412f892b092a13e418c407d98b20444a368c6880f301e408d8111198501e664f8115193900f60c181b4807700740009444803b000400e80cd046500c634386850d122fac5e1401d807600c400086870d0a1a2c00e8d691ba603a403e808b010e00f40f78259182e3544155914b06662c7a01ec001006200f4959803b0d0e1a1400e8dd30c121074045802b0dce1b4c10e8d690d661a24345807904f209c48a5831106720d546ce8cb92526036c0b38d02811700c46c1801d800200f401d86b10cea1acc35581371872007412b808b2296507c17f833306220ce418a8361014a35c46928da319b2097c0c58c99001e057c1e682f30161029600086870d0a1a24345807d06aa0a9c0528cc9195203ec06d815d19e5029634386850d121a2c32a8c17165256c468c8ca3074e036c0ae8cee811701fc618800100fa)))) (q (q (ReplayFast.packedGroup 6 0x196454e403181922bac018869f0fa21e7c5e283f7172a015c5ef40318a8e2f1200cc031003200ec16a80418856246a01dc2d517be0b5400c80310e2a526c96d856f016e425c01d801f06ea55d409d82d515d500ee05b85a4803f143c2b794f50089006601d801f003215c4128401f80760c6400f80730205007e018813f05aa007c26e92da80770b545ef401f8032010416a83192d523064309801f17be0e4c575401985aa0c6400c91cb2d522e545e28c190c26100a00cc019008a07ac01882d5063250ac01d4019808a07ac018938b05aa011400c83190206443c5ef404180620b5418c803d0082010c02281eb02861534910861303ae2ec4ba08bf48087010401e803105aa533416a803d00620c642bd804300922fd4309894880930dcc73240438af60c642a695c300610106018803d05aa0af4020843f0eee526cb804041863200c401e814905aa0e945fc886d172a153434f87d10f3e010407996a91832184c0db4041972a0c6448d83e31e622f1201fc0012b9900f6000837302b2008a01dc999178a2e542a381c0806304fc05a402f80024f8a001c1eb0005007e1a286c31742007c59a92a6805b0fa418c402b80d60d0200ec2ff0682007459040218556099a00ec01d05fe0d0434c899900422e5402281eb0056280c0088047003629ec91082dd0c161d6439b826704ca322415282a9069a087411580f318fe311c1059277005d00ae0f585df0d3200ac00d8a7b24420bc4160923317f251440678bc480571a6472d92210d4d008600e85df0d3200ac72d869d0fa2006c010402b85fe0d044cc801d0bbe006c53d80210fa21a74178955917f25144b2c8bc50702246a010c2ff068229ec01080c90eaa0b740f5879515d5008602482ff0682032400e85df140600840298aea80431a6460c8e5b05561a743e3849b0fa2130c31587410092119431397772791007617f8341019200740108999005600b450180311832184c155801b063229ec2ae8a19123500c6b64846517bd00b601582ff068203243a28aea805701140fb804503d60bfc1a08999172a03240108a0300561d0c16782dd0d4d00ae023826704ca0aac11d96171831009e64482271909008617f83411821007600e82ff244207ac022921f016e0b6c1a084dd0b4a2f7a00ec2ff00360d0453d400d8036286a001c0c90f2a010480140018d0a1aac35986b10006003401680210072000422794e70055000600180090006008400e841d005a003400086b10d661aac0278027198232c4182822b044a328c6528735079900ae0278009198232d41e6898b005500860108031001a000c34386710cde1a1401e803b0c1100f60018009005a1ac435986ab02e900ee11285f680630c64016801d1af210e46c7402d801a00043558667001a000c34386710cde1a140168ddd007200246c38cbb044a17dc184402d801a000c34386710cde1a146ee86090bee08946c34021801a0082015c5e118490096015810a801b000c61c822b004a013c6ee802d1872000c006803b044a00c201dc04f00490036012800d005a000c227844d009e0004355866d0d0e1a146b5803b1a450096006802d1872000c00086870d561a1401282251ad6348c6ee8031089e1134336803b9b9a36bc32a85cb182d00c669f8ddd0ce219bc3428dbd0bf60542015c0bd0e15009601280090005009600086b3005609e4012800d005a30e400186b10d0e19c435586850d120f34021892b044a48ccab28a068057001c00140258056003661c80030d621acc3558319007604740068cbb079a10e400e8cb0801b00ec61c800300620004359800d04f2089404d8257022e03cc012866f0ce6013c6828d6b19aa34fcb8e81551b3d00c61158002801b000c0038003187200ec08e8025005a1ac43598179001a00fc0218031009e348a018c6b3000630e401d811d004a1ac40bc802d00620034342868b03de0ce41a2894b146a31dc904804f0079010e0008ca31952097c639400d8632000c34386850d121a2c50089ed09960fa40068cb0807700940168c390006000435886b30d0a1a24345822b000e083c4588075044a553c01d4025863200b461c8003004a000435886870ce21acc34286890d16028c08f822b0012001c006827900760ddc458803f24220a6c127861f031e136c2498fb92842593417e860900da36a201dc0010d6609e435886870d561a141e68ca3195232c463985cb04be2802016cc390006000435886b30d561a24345802d0346047c115804300ce00240038279193235c469283cd04be00ea033c68900060094343868b010a019c5e2891b14f60304085870f25b1019e00186b10d0e19bc344868b0ce6029c0429273112223e481f91ef0631010e00086b31872000c016822b01460654a098271023e1a24343868b00865124042807f1142152c4f7404380021acc61c8003005a08ac0518195282609c408f86870d1635ac6918d5304b2280c0428ddc807722844f780c1137500b601d802d01dd00f60008d9f1ad60e9c682402d807a00b461c80030002029c01b81f30072010a01ec687063200f430981d70c220bc43198c18807b03bc01dcc3900760c6400180010d621acc35580070456083c2038075195231cc6518225079a3294309827f240d00ee0168c390d621acc355803b00ea32ec01e8067079a067c00181d71316) (q (ReplayFast.packedGroup 6 0x1402c8ad500de0b5c011891500e501be256802a80b3001419a4019814e5b84011805900560014022837b00fe0c6408185c9080a029c8948005003201660158005008a0dec02c80912f560b0413c809300e22ebc0378ad480e3029cb34806b0056001402c804506f60b0413c8093159a01be1bd82d7276a27cc6bf953680b30f1401540298036038a002c059000a022418c80290aae1f44053872a800b00a405396e1000a0166014804d811a00aa002c02b0f2a0164079802900de0ce456a84c301120c6403880290aae1f5c3c487d10eaa029c238802b04ae151c1f49389088e112401181ed009a119403c800501760b7a03cd0e309163b42037c02900de15c4035406f80562b7c23286d080b3016403c90af00450166015805901321a642bf837b00c2000425681050d8a01bc1b584e30b5614ac56d405980560164011409980520ccc0148093814e3642044c0290112172404d4091858220f2044c0710052155c3e8802b0112018404882d7012602dc99081eb02ca32343bb824501324dacab58397251a072c2308022813315fc09d90048127421401140918112008c20d8af68113022401485570fa24eac03840898ec601c416d88cc80f301c416d88cd00e200a405380791776529c34c83e1258101e603887af05861dc2038c01b150a006c5158745005501be01485570fae1b643e887b7014e1934015807900c20dec2bf86990d8a173c0f5877701be0414151865b09864ca47568766806b158c011402b806a00ac16a85c90036029c08440358056044c4e4802b00360b542ab80a70fa240dc01a80ca80570224037802b00e25dac57c408fa7da008a044c02b139101be044806f0b2e023a044c08f00562d54044809301222722049c5c90fa2155c001814706165c2426480930d3e52c45ae40938af21afc036974502d23fda048c7552985023e0158090811300ac515407180561c4a037c071005601bc05c81ef139101be1a085570fa21edc05385cd040e00ac00d83df14520df401182fb236619f40378fa280e32b8c015c08f00560c2c2ab80a70b92032c038934f22ae0f7c0f5802301124ed445089fb26aa2752044c023011207740229333001e092c84b87911941023e015830b0aae1f6c3bc87d90f66029c17f85c9019601c419b8089126e22744e9880d13ee0eac1d785510a163c54140818d012500ae047802b0682029c03891df040e42bc950407b8b2a005c2d2407180e20d04053807a80e3472c03880990af2027204cc0cb13dd01c600d8071014a02641a040a58b92032c396810080e301c4051c573004502760e4802306de049a038c36f0b92008c09d80712b110206040809b0a020ce405390ff06720c6407680a7009e056c0928433002e43a204dc04f14910206053804f0d3250ac076904906722d5c5248f5f1e420c64282840515fd013e027808101332604035404f810201c404c809b11360274027916f03ee2eac022409d810201ac038809b1d9e0274aee809922de02040518045175615c4a9c40a38d2e03b419c8325002a087c186409d813601c476795dd0bde020204dc09900e207dc15e804500be5c3204cc01b0102027404c809a8143533453d409b88e2068c03880810136028418c85570fb21ecc05380f30672591401c80b7001e02945e280a3243e29ca052c0a701960e32051c5430b4502860538103272229cc2138145019624d204ec08101da01c402283391f5d026e04080ed0d2e5b442868195181a562a040c08103aa01c41a0803a810301c4040800d80061d8c02281eb06821a6400680e11556007491092571cb500361a0800d068200745608a7a810301c41a0801b14f601c41a094cc80eb0d0400e8a8e80e301c400181c9017e01d41b78aea80eb071c34c80710006072406480750afe01b436284ef09c258cca41407580e2000c0e480bf00ea19fc57581c700e25684011407580e2000c0e480bf15d602040e3869900e2000c0e480bf0192472c0e281b9290659cc08c86c50a0e01d40808bc518322e542a1876a80eb01d40a74081838e01c406481c501021bdc01140718392472c0e2809d0136150c56a91cb02060c64027869700e2008a04ec09d0142131401140a1838a013c04ec1c915c5026e05381a3272202662c180ed0d2e5b7c035409388a20262048c0cb1391023eada802281170184043c1f720050006000915c810b000479f407f80025d9203ec001211d01e6000915e80eb0004099407380024d22037c00122e501b600086b680cf00043414057803a22e2029c3b304920f9c0f98ed2809f0e543cc4049808607fc00140438092000c06c80430b0235340008e29019101266fd80028087000c6fd80030086006c28b814d1509010e5e880030a2e0c642a3801b0f4e2a12018c5710045000e00d800280330e3c18c4003808600c40018029080a006418583190c220d0406484d50d421f440248a612dc60f3a024c755214e23d437e8a508007010c00c80310632000c05b80310052010c18c86110d3a1f443aa82df0589000e18583410392032402491f50006013c10440038c222b54001915680930c2c1a081c900520e74024404f8c2223f2024c6110d3a1f4401186d5144240dc4f1404380620c2c18c861104025452018c01900622aac00e8aeb0746008a01dc01d155500c600c8319003600c400e894f1436) (ReplayFast.packedGroup 6 0x2c03c807b010200d404c8023017e1362051c00d0052546c00c404d814601b402680430016193416d807d003202f402e8091a4de37ec1ef8128809b0244051806d00fa00ac00c804d00ba07bc170875b28de1e8c1ef802d0a324c04174404d80324e84b1a8fe903d6008420a804c814701b403e82db013b02ec00c409180f6031a041c1ef005501de6fe8f49014e3d2a020c03b003d000e0518bbb00060104a55406d8036001201fd5690146008a01dc07f06de028c036803b007e01dc340836106ca0a644ac407786de028c01185af2b1100fe0518091016900ee1b780a300da000419b803f0076025c04e809b097e0e7a01fc36f2ce60d941b1867f28a500ee051836f2b12028c01d86c5007e02740ca92b6807f00ec051836f007e02a4055807700020cdc1b7808305264bb2041c29306c500fe0418f410326597c011403b83761c82000c07f000215e405a8001007e1d2400540018016028c03f836f0492195c0008363012e00ec14e86c4819301e40118089011a020a04ec07f01460272063c6c300da0da41a3801e817f0084023802a817b00140158555004d02ee00280c3001901f6286807d218902e60188099013902d603c8022816710dc18c40b188860c62057c431063102b626b8318814f111418c40a58a820c62050c60f0631008e2b28022813b159c011409b8ad2008a04cc4650045025e2338022812704f401140918b12008a046c591004502262c980228103161c011407f8276008a03ec56f004501ee2b6802280f31444011407596a20062039c3bb026101c61b68718809b0034aa2851a805f00bc026892b25950116008845c807701cc1b693bf003601c41bf800b00de07ac01d800500521d5c0e8804480e70924005407186da01fc011406f80de002c124801e80df0dcca23406b83ee262427340038006247a02ec00318350166001813880af000c059404f800624a2026c00306ed012600184b4808b000c281404380063092020c00303f500ee0018bee8073000c4c6402f800627b2015c003142100a60018b2c804f000c615402180062ea200fc00315f500760018c088033000c5eb400d800626b2005c0031851001654580038006007c00680452c9e001400f8003001a57a402240058006007c0068045001601340ee8005110a00640538d0c801b003401080630056008400183cb00910036021801f0016000c00d8005004e00740148019129e27045518a991436011c0d3800d00ad00a60158027a9f6000a010c0270042013c001845b004e000c7bc80270042007c0144027804e002c0028023007200ec58d8027007200140178c128077009c00280230072010c4fe403980f6000a017c003004e0064002886d0081009e00f8045004e00ae2ab87d10eaa07ac00d800505ba29ea013c01f008a010c008800b000a007403a894f1552270454c82ab008e009a014c04503d600a200fc01f0076000c335802a803f00bc00f806b009100be1d18002805700bc001865d003607ac00f80e30091007e07280028017002c027801f00920ccc0d284fe803f002c001974d0d4a07ac00d802a8017007c00180390016007e027801b003e029c02e8108803f001402c8bdf0006006400f40598006013c02c80e5009101669a98162809f001457b8e1315d50136a1580028087000c005803981a20122005c08d0007002c2548002805f001460a400b8006002c17f802183fe00e2005c02f0042029c005875d0fb6482c34f400b800600bc28b81eb05ba002a017c02f0aae1f443aa800b2982000c02184fb01b1010e02180210016487c0618af7066e269a021cbd10016000c07a8dfa805f013c00140218042000c005802f009a075c01180430d4a036418c84751362269a021c04d0085013e005882b0071013600185c3021d010e0f583b9001500be0018e1315ed008656a800b13de000c0318bd510aa00840178b0b008200e406481eb24420fccbc1404185fe029c2ab87d70fb61b643bc956f229a4f34a96828d012d008600180d903d62de400589ef00c62f541a492210e860cbc011856d0e1a01f44bf8021161500e63528042800700145e28039000600ec2bc800b000a0274020403b800a2baa01cc039000a1ebc5fc40398016030401c8005016e000c027803b0daa2baa01dc00517bd00e6002891a8007006c00280a1000600ec96040038016030c01d804d016e000c053815a800700144a78003003a00e47be403b809a002c00285470a860c6401c803b016e030c03796451efa00744a7403b809a151c18c80390a86002c0028059008a07ac17180150eba01bc3ed8f7d0aae00ea02cc00500360164050406f80720014027964502562a8c1a2801c80b3151c18c804d001613b4a7b94aa809b0014a24800500364d44960400b80362a14005801b14c21a7c3e880052d861a9a005c0050d4e006c7f4800a805f15dc03e402b83ae488454240198ec60122002c0051e620d040268005805e00641a0802b028e00142568acc805f00641a0802b028e12b456a83eb27b600641a0802b061600bc3be4019814e0164b34807100de155c3ed8779014e0014566801905ae00ac37a915680e301640028135174501be02c80a72cd201bc002802b037a076c564406f80b2155c3e880a7000a044c8538acc8033006402c80a7000a17245808cb30102235202cc00516f2))) (q (ReplayFast.packedGroup 6 0x1e0108a73000e01f40a58a8914e602b48e780328007007c50e4001803600040018a84801b19443278014800f06b40194003803600045158019003e03cc1248011001a0acc0038067200619fc586800f000600e492c80fc802300649bc80112e31006600c801b00fa00045308021000229cc2a289bb00660aacaaa8f190ee5006600d8a89000301f40008021003e2a8400c8aa6800301f4000803d004200c400cc54525a1001601786ad00f2001403f808d0112016404d806b007d001603c802f0d5a0072000c2df0046001403285450eb21ee40108c07005e1ab407982ff00f2007475280011806022404880f117f24a8c1f58bff1716596c03989fa800b01f45ea807d05be1d543b980f3008600840238bbb0d5e06b48ff93cd06fe2b544f78bd1003201fc002402380fa008c16f87550ee61d6c3d98bd500422eecaaa8f150caa377a011c3c305bd007602183d90045005e03e801c802b06b41d68f1480271514005400d845a009a003c227004d001612483628007009c0168027000a006c0038041008e011401d801f0052014403d86af0d5a0124006801702ce000c00980150c8e00ac33f806d1c96048c12a402b804e01042fb81f7044209e200ac0410b8a2dac16c80148027009c020846b03ee09cc00940178082011c00280450076014403d86af0d5a07dc02a944d00b605da006c04500761abc35680612726005c03a8094800f009c0208047008a00ec00f802900a201ec00286af009201bc03880ab00c251340fb8279191a08841fa95c128ea38f4a1a8e4a800b01f40208047003e001401280070013011401d86af0d5a0202003c417010500160138041008e01140248005005a01ba002c0270082011c0168005008a00ec003800900d10016013801f0082011c0228049005a00ec00d86af0d5a068c002800d0056052c8a08e85013e449400b805d01ee01da015c027005a249a006c027009201040238045003e00b403d805f0056052c48180a5001900ae0138041008e011401491411d0a2abc04f80af224a44c400b923f0e5e00aa002c041008e01140428049124e01240208047008a014c045800517a9022e0208047008a1abc35680b1016644a400b805d11bd00160028a8880a7052c029890c803f007c01340878d5a5cd2039c09900e50216056800c8107010c03c853a81033c7c02e4053815a029447f402980a600a2009c01304ed01ee009945c80eb004c27a407380260f6a000c51d000101c6009957a80df004c382406d802601c2034c0130d91019e00983d080c7004c782405f802645fa02ec01325210166009874880af004cb5a4053802656fa028c0132bbd013e009957e809b2d44000404988120002023d1c50001011635d800080871a3c00040418d1a000201ec013161500ee00981dc806b004c46a4033802628da018c013162d00be3df8000805b0d2c000401d803a2202001c013000500ae88c90d5210e3d2474292ad1f5100a6009812e804f5a8c000400d80022d4400d807d004e2eec015802907be552c2bf933115c6300c03f800c805300045dd8a731d4a00a2015c0011776009c5398c0717f200b40508ea521d6300c48881ef13f60d2c6bd840501162b8a013ca73131e01f400e80c3004e2fe401694aa804f030ca55802b07be07ac013402b8002030c9a280650053467c48840279cb2300a012d19f0001008691e8000803b00745dd800100261aa434786bb00f601e40408cde803f0cec000401d8026000458581a90b2e467c00cc0130036077406d88cd1941005603c80668027462c000400b818a29ca002c0c10049000e0ae81dc800301f4036801f000a00ac00c800b0002010416d8013003a027400181eb05c21d643ad946f0f721e8c1ef8519014a0ba4247930100ba508c021400584ae0012000c001007a0012009c01f004e0004037802880030004002400d813202e404d867d00650016014801e8003000400f400380020db40058249035d0006005800106da092416094428003002c043800b001a0b5c7e1824906da53f4a5183b3005e01740008015001e38cc002800700be004c0288395008a014c4bc80970cfa189c01a84b32da6000c09086dd1b1a35ec67c8d8508be360200ac00f00160034000836d0492528c1d98313000e014419c804f03b203f2006c015000200bc005803100ba006c00880050f2a003400c94ad0041005601d800b20065c6403995bb033a08a4113801500ad00ee005824906da2dacaec83630972011c01cc24906da0d8c0288093049257645b584b906da13048bd9442806309241b6803100760d8c01c82490cfe1894b918047ae3245ec15f8093098100ee018971306a2023a01cc05f008900c6124836d1bde25dcadd9442805f123c0054029807601f4036804d005200bc27982db00320274a5583df0146002a017c04d0052018c02e806d00fa00e2014c04d00da01f40148031005e017401cc0210032020c16d809d297d00be005968100ea004416d926f099a0f7c1a2802f00b2013c024854502ae011c01c4031809a00a41b48031010900a603682db00fa0274036807d05be1d6c38f802b0032029c0068029003a01a4a1880790016008409680990135029e006802905be1d6c38f8031004201a400e404d809a009a051c03101321232026c02b00da0b6c026807d001a028c00e809d237e) (q (ReplayFast.packedGroup 3 0x12a003c001124d000e000801b000601f445980db002e030c010803b00ae3282001c88f0003006c00f807d0002000c06080f3119a00241bf8ad506de00840038000801301f40008003018200f4010800b035a03cc46687e30eae1dcc0f5875517a237ec5e294c313de001456a400380fa000c00f8a2b01e60004466837f00420dbc003c0b701e600bc356805d00fe0dbc3c7804f2d19000e006800701e6000c17f8001016e0084017802900f60144356800901f200dca2680c8801b01f40008021001a004c530400d805e0084539800305fe000405b800f010e2a2401981ad2066406c00680632069003e03e80f31199) (ReplayFast.packedGroup 2 0x13401280210002249c000801b0006001400394411245001e459807d11420aac488890316c2231c447836f066e37ec0f58008800b000401a4003800200d400088c7000e007c0028002800f001c0018001003622cc46388a1123607bc1b7800980fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36283 : (runProg 6 (evenMask 217) (s36283,get4 s36283 0) p36283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h66 h69 h84 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s36283 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4199 u29 29),(R Z7430 u108 108),(R u1 Z12 1)⟩,⟨(R u66 Z907 66),Z5301,(R u66 Z907 66),(R u66 Z907 66)⟩,⟨(R u66 Z1757 66),(R Z5848 u53 53),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2667,(R Z6746 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z332 71),Z4741,Z7599,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6054,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6871,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,Z4866,(R Z7762 u28 28),Z557⟩,⟨Z1358,(R (R Z5607 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2077,(R u61 Z6327 61),Z2077,Z2077⟩,⟨Z3424,Z7062,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5032 u45 45) u53 53),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1558,Z5732,Z1558,Z1558⟩,⟨Z2396,(R u61 (R Z6547 u28 28) 61),Z2396,Z2396⟩,⟨Z3642,(R Z7234 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4303,(R Z7464 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5329 u29 29),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1820,Z5866,Z1820,Z1820⟩,⟨Z2764,Z6779,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4783 u63 63) u127 127),Z7655,(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),(R u61 Z6111 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6928 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4897 u63 63) u127 127),(R Z7799 u108 108),Z593⟩,⟨Z1388,(R (R Z5642 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2180,Z6382,Z2180,Z2180⟩,⟨Z3469,(R Z7124 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5050 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1604 u127 127),(R Z5748 u53 53),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6590,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3710,(R Z7279 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4515,(R Z7508 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1047 u29 29) u53 53),Z5361,(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨Z1836,(R (R u61 Z5947 61) u116 116),Z1836,Z1836⟩,⟨(R Z2872 u127 127),Z6812,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z456,(R (R Z4818 u29 29) u45 45),Z7697,Z456⟩,⟨(R u84 Z1221 84),(R Z5529 u29 29),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2024,Z6166,Z2024,Z2024⟩,⟨(R u126 Z3305 126),(R Z6980 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4944 u45 45),(R (R Z7844 u108 108) u116 116),(R (R Z647 u69 69) u73 73)⟩,⟨(R u84 Z1434 84),(R Z5668 u53 53),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2253,(R Z6442 u116 116),Z2253,Z2253⟩,⟨Z3528,Z7158,Z3528,Z3528⟩⟩,⟨⟨Z791,Z5216,Z791,Z791⟩,⟨Z1643,Z5776,Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6646 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3800,(R Z7333 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z293,Z4651,(R Z7535 u108 108),Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5381 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1899,Z6002,Z1899,Z1899⟩,⟨Z2914,(R Z6843 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z514,Z4846,(R Z7741 u28 28),Z514⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5568 u29 29) u53 53),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2057,Z6246,Z2057,Z2057⟩,⟨Z3352,Z7016,Z3352,Z3352⟩⟩,⟨⟨Z681,Z4989,Z681,Z681⟩,⟨(R Z1496 u125 125),Z5700,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2339,Z6502,Z2339,Z2339⟩,⟨Z3575,Z7203,Z3575,Z3575⟩⟩,⟨⟨Z809,Z5258,Z809,Z809⟩,⟨Z1713,(R (R Z5828 u45 45) u53 53),Z1713,Z1713⟩,⟨Z2619,(R Z6698 u108 108),Z2619,Z2619⟩,⟨Z3875,(R Z7386 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4227,(R Z7440 u108 108),(R u66 (R u65 Z63 65) 66)⟩,⟨Z917,(R (R Z5306 u63 63) u127 127),Z917,Z917⟩,⟨Z1766,(R (R Z5852 u63 63) u127 127),Z1766,Z1766⟩,⟨Z2672,Z6753,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z336 7),(R Z4747 u53 53),(R (R Z7628 u108 108) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R u61 (R Z6063 u28 28) 61),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6879 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4884,(R (R Z7768 u28 28) u116 116),(R Z569 u28 28)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5615,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2081,Z6338,Z2081,Z2081⟩,⟨Z3430,(R Z7078 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R Z5038 u53 53),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5736,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2429,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z2429,Z2429⟩,⟨Z3656,(R Z7246 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4383 u29 29),Z7476,(R Z163 u2 2)⟩,⟨(R u84 Z1008 84),(R (R Z5336 u29 29) u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1824,(R (R (R Z5871 u53 53) u63 63) u127 127),Z1824,Z1824⟩,⟨(R (R Z2770 u118 118) u125 125),Z6787,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4793,(R Z7669 u108 108),(R u71 Z368 71)⟩,⟨Z1196,Z5496,Z1196,Z1196⟩,⟨(R u7 Z1996 7),Z6126,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6942 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4903 u63 63) u127 127),(R (R Z7813 u108 108) u116 116),(R Z597 u108 108)⟩,⟨Z1392,Z5650,Z1392,Z1392⟩,⟨Z2187,(R u61 Z6399 61),Z2187,Z2187⟩,⟨Z3491,(R Z7132 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z774,Z5054,Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5752 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6602,Z2482,Z2482⟩,⟨Z3750,(R Z7283 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z4551 u63 63) u127 127),Z7516,(R Z268 u2 2)⟩,⟨Z1058,Z5367,Z1058,Z1058⟩,⟨Z1844,Z5958,Z1844,Z1844⟩,⟨(R Z2876 u127 127),Z6823,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z478,Z4828,Z7707,Z478⟩,⟨(R u84 Z1225 84),(R (R Z5538 u29 29) u53 53),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2035,Z6190,Z2035,Z2035⟩,⟨Z3319,Z6987,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4949,Z652,Z652⟩,⟨Z1439,(R (R Z5683 u45 45) u53 53),Z1439,Z1439⟩,⟨Z2257,Z6450,Z2257,Z2257⟩,⟨Z3534,(R Z7163 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z797,(R (R (R Z5234 u29 29) u63 63) u127 127),Z797,Z797⟩,⟨Z1650,Z5780,Z1650,Z1650⟩,⟨Z2560,(R Z6658 u108 108),Z2560,Z2560⟩,⟨Z3829,Z7347,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4679 u53 53),(R Z7555 u116 116),(R u7 Z305 7)⟩,⟨Z1103,(R Z5395 u45 45),Z1103,Z1103⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6014 u108 108),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6847 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z525,Z4852,(R (R Z7746 u28 28) u116 116),Z525⟩,⟨Z1317,(R Z5574 u29 29),Z1317,Z1317⟩,⟨Z2062,Z6270,Z2062,Z2062⟩,⟨Z3359,Z7024,Z3359,Z3359⟩⟩,⟨⟨Z690,(R (R Z5001 u63 63) u127 127),Z690,Z690⟩,⟨(R u126 Z1530 126),Z5705,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2346 u125 125),Z6514,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3609,Z7207,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),Z5271,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),Z1726,Z1726⟩,⟨Z2651,Z6717,Z2651,Z2651⟩,⟨(R Z4035 u53 53),Z7399,(R Z4035 u53 53),(R Z4035 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4243,(R Z7448 u28 28),(R u66 (R u65 Z67 65) 66)⟩,⟨(R Z941 u20 20),(R (R Z5312 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1790 u43 43),(R (R Z5856 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2680,Z6759,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z340 7),Z4768,Z7638,(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u118 118),Z6078,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3048 121),(R Z6897 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z575,(R (R Z4888 u63 63) u127 127),Z7782,Z575⟩,⟨Z1372,Z5632,Z1372,Z1372⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6350,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3441,(R Z7093 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),Z5042,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,Z5740,Z1584,Z1584⟩,⟨(R u107 Z2438 107),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3670,(R (R Z7255 u28 28) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 (R u66 Z181 66) 84),(R (R Z4407 u29 29) u53 53),(R Z7481 u116 116),(R u84 (R u66 Z181 66) 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5344 u45 45),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1828,(R u61 Z5899 61),Z1828,Z1828⟩,⟨(R (R Z2849 u53 53) u63 63),Z6794,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4797,(R Z7676 u116 116),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5506,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2012 71),Z6138,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3205 126),(R Z6957 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z621 u45 45),Z4927,(R Z7823 u108 108),(R Z621 u45 45)⟩,⟨Z1423,Z5656,Z1423,Z1423⟩,⟨(R u107 Z2233 107),Z6414,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3503,(R Z7136 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z780,Z5198,Z780,Z780⟩,⟨Z1634,Z5768,Z1634,Z1634⟩,⟨Z2495,(R (R u61 Z6615 61) u108 108),Z2495,Z2495⟩,⟨Z3760,Z7296,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),(R Z4575 u53 53),(R Z7522 u28 28),(R u66 Z285 66)⟩,⟨(R Z1073 u69 69),(R (R Z5372 u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5974,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2885,Z6830,Z2885,Z2885⟩⟩,⟨⟨Z482,Z4835,Z7718,Z482⟩,⟨Z1232,(R Z5546 u29 29),Z1232,Z1232⟩,⟨Z2044,Z6214,Z2044,Z2044⟩,⟨Z3325,(R Z6995 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z663,(R Z4966 u29 29),Z663,Z663⟩,⟨Z1476,(R Z5689 u53 53),Z1476,Z1476⟩,⟨Z2261,Z6474,Z2261,Z2261⟩,⟨Z3548,Z7182,Z3548,Z3548⟩⟩,⟨⟨Z801,Z5241,Z801,Z801⟩,⟨Z1654,(R (R (R Z5785 u53 53) u63 63) u127 127),Z1654,Z1654⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6678,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3859,(R (R Z7360 u28 28) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4707 u63 63) u127 127),Z7572,(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),Z5401,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1924,Z6026,Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z6858,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4856,(R (R Z7752 u28 28) u116 116),(R (R Z540 u67 67) u73 73)⟩,⟨Z1328,(R (R (R Z5580 u29 29) u63 63) u127 127),Z1328,Z1328⟩,⟨Z2069,Z6298,Z2069,Z2069⟩,⟨Z3378,(R (R Z7032 u108 108) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z700,(R (R Z5011 u63 63) u127 127),Z700,Z700⟩,⟨(R u126 Z1539 126),Z5711,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),(R Z6526 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,Z7221,Z3613,Z3613⟩⟩,⟨⟨(R (R Z885 u2 2) u20 20),(R Z5285 u45 45),(R (R Z885 u2 2) u20 20),(R (R Z885 u2 2) u20 20)⟩,⟨Z1749,Z5838,Z1749,Z1749⟩,⟨Z2658,(R Z6727 u108 108),Z2658,Z2658⟩,⟨(R Z4067 u29 29),Z7405,(R Z4067 u29 29),(R Z4067 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4271,Z7455,(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z969 u67 67) u81 81),Z5320,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u107 Z1808 107),(R (R Z5861 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2692 u20 20),Z6768,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z344 7),Z4777,(R (R Z7648 u28 28) u108 108),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5458,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),(R Z6094 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z6920,Z3071,Z3071⟩⟩,⟨⟨Z583,Z4892,(R Z7787 u108 108),Z583⟩,⟨Z1378,Z5638,Z1378,Z1378⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6366,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3447,Z7112,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5046 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,Z5744,Z1600,Z1600⟩,⟨Z2459,Z6574,Z2459,Z2459⟩,⟨Z3689,(R Z7268 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4467 u63 63) u127 127),Z7495,(R u84 Z187 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5352,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1832,(R u61 (R Z5915 u28 28) 61),Z1832,Z1832⟩,⟨Z2857,Z6798,Z2857,Z2857⟩⟩,⟨⟨Z446,Z4807,(R Z7684 u108 108),Z446⟩,⟨(R u84 Z1215 84),(R Z5514 u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2019 71),Z6150,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3301 126),Z6973,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z629,Z4935,(R Z7833 u108 108),Z629⟩,⟨(R u84 Z1428 84),(R (R Z5662 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R u61 Z6427 61),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3519,Z7147,Z3519,Z3519⟩⟩,⟨⟨Z785,Z5206,Z785,Z785⟩,⟨Z1639,Z5772,Z1639,Z1639⟩,⟨(R Z2503 u108 108),Z6626,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3780,Z7312,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z289,(R Z4627 u45 45),(R (R Z7529 u28 28) u116 116),Z289⟩,⟨Z1077,Z5377,Z1077,Z1077⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5990 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6837 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u66 Z486 66),Z4842,(R Z7729 u108 108),(R u66 Z486 66)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R (R Z5562 u29 29) u45 45) u53 53),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2048,(R Z6226 u116 116),Z2048,Z2048⟩,⟨Z3335,Z7003,Z3335,Z3335⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4975 u29 29) u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,Z5695,Z1485,Z1485⟩,⟨Z2330,(R u61 Z6491 61),Z2330,Z2330⟩,⟨Z3568,(R Z7192 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z805,Z5251,Z805,Z805⟩,⟨Z1658,(R (R Z5819 u45 45) u53 53),Z1658,Z1658⟩,⟨(R (R Z2608 u116 116) u118 118),(R u61 Z6687 61),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3863,Z7377,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4731 u63 63) u127 127),(R Z7592 u28 28),(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),Z5406,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1937,(R u61 Z6043 61),Z1937,Z1937⟩,⟨(R u121 Z2956 121),(R Z6865 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z550,Z4862,(R Z7756 u28 28),Z550⟩,⟨Z1338,(R (R (R Z5585 u29 29) u63 63) u127 127),Z1338,Z1338⟩,⟨Z2073,(R u61 (R Z6311 u28 28) 61),Z2073,Z2073⟩,⟨Z3386,Z7044,Z3386,Z3386⟩⟩,⟨⟨Z704,(R Z5017 u53 53),Z704,Z704⟩,⟨(R u126 Z1545 126),(R (R Z5716 u63 63) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2390 126),(R Z6538 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3619,Z7229,Z3619,Z3619⟩⟩,⟨⟨(R u84 Z903 84),Z5296,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u66 Z1753 66),(R (R Z5842 u63 63) u127 127),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R Z2662 u116 116),Z6739,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4107 u53 53),Z7418,(R Z4107 u53 53),(R Z4107 u53 53)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4211,(R Z7432 u116 116),(R u1 Z15 1)⟩,⟨Z908,(R (R Z5302 u63 63) u127 127),Z908,Z908⟩,⟨(R u66 Z1758 66),(R (R (R Z5849 u53 53) u63 63) u127 127),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2668,Z6749,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4744,Z7618,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1139 7),(R Z5413 u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,Z6058,Z1951,Z1951⟩,⟨(R (R u121 Z2964 121) u125 125),Z6873,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z559,(R (R Z4867 u63 63) u127 127),(R (R Z7763 u28 28) u108 108),Z559⟩,⟨(R (R Z1362 u25 25) u28 28),Z5610,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2078,Z6330,Z2078,Z2078⟩,⟨Z3425,(R Z7064 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z5034 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1559,Z5733,Z1559,Z1559⟩,⟨Z2401,(R Z6550 u28 28),Z2401,Z2401⟩,⟨Z3645,Z7240,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4311 u63 63) u127 127),Z7468,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5330 u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1821,(R (R Z5867 u63 63) u127 127),Z1821,Z1821⟩,⟨(R (R Z2766 u118 118) u125 125),Z6781,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4787,(R Z7656 u108 108),(R u71 Z365 71)⟩,⟨Z1182,Z5488,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6936 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4900 u53 53) u63 63) u127 127),(R Z7801 u116 116),(R Z594 u108 108)⟩,⟨Z1389,(R (R Z5646 u63 63) u127 127),Z1389,Z1389⟩,⟨(R Z2183 u108 108),(R Z6386 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3470,(R Z7128 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z758,(R Z5051 u53 53),Z758,Z758⟩,⟨(R Z1605 u127 127),(R (R (R Z5749 u53 53) u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6594 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3713,Z7280,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z247,(R Z4523 u45 45),(R Z7510 u116 116),Z247⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5362 u63 63) u127 127),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1837,(R u61 Z5951 61),Z1837,Z1837⟩,⟨(R Z2873 u127 127),Z6818,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z459,(R Z4820 u29 29),Z7699,Z459⟩,⟨Z1222,(R (R (R Z5531 u29 29) u63 63) u127 127),Z1222,Z1222⟩,⟨Z2030,Z6174,Z2030,Z2030⟩,⟨(R u126 Z3306 126),(R Z6982 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4946,(R Z7845 u108 108),(R Z649 u69 69)⟩,⟨(R u84 Z1435 84),Z5669,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2254,(R (R u61 Z6443 61) u116 116),Z2254,Z2254⟩,⟨Z3530,(R Z7159 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z794,(R (R Z5221 u63 63) u127 127),Z794,Z794⟩,⟨Z1644,Z5777,Z1644,Z1644⟩,⟨(R u121 Z2538 121),Z6650,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3823,Z7337,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4659 u53 53),Z7546,(R Z297 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5390 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1900,Z6006,Z1900,Z1900⟩,⟨Z2924,(R (R Z6844 u28 28) u108 108),Z2924,Z2924⟩⟩,⟨⟨(R Z515 u43 43),Z4847,(R Z7742 u28 28),(R Z515 u43 43)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5571 u29 29) u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2058,Z6250,Z2058,Z2058⟩,⟨Z3353,(R Z7018 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z682,(R (R Z4990 u63 63) u127 127),Z682,Z682⟩,⟨(R Z1497 u125 125),(R (R Z5701 u63 63) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2342 u125 125),Z6506,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3579,Z7204,Z3579,Z3579⟩⟩,⟨⟨Z810,(R (R Z5267 u63 63) u127 127),Z810,Z810⟩,⟨Z1718,(R (R (R Z5831 u45 45) u63 63) u127 127),Z1718,Z1718⟩,⟨Z2620,(R Z6702 u116 116),Z2620,Z2620⟩,⟨Z3881,(R Z7388 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4231,(R Z7445 u28 28),(R u66 (R u65 Z64 65) 66)⟩,⟨Z932,(R (R (R Z5309 u53 53) u63 63) u127 127),Z932,Z932⟩,⟨Z1768,(R Z5853 u53 53),Z1768,Z1768⟩,⟨Z2674,(R Z6754 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z337 7),Z4748,(R Z7629 u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,Z6070,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6893,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4885 u53 53),Z7770,(R Z572 u28 28)⟩,⟨Z1368,(R (R Z5616 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2082,(R Z6342 u116 116),Z2082,Z2082⟩,⟨Z3433,(R Z7080 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),Z5039,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,(R (R Z5737 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2431,(R Z6558 u28 28),Z2431,Z2431⟩,⟨Z3661,(R Z7248 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R (R Z4389 u29 29) u45 45),(R Z7477 u116 116),(R (R Z164 u2 2) u20 20)⟩,⟨(R u84 Z1010 84),(R (R (R Z5339 u29 29) u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,(R (R Z5872 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2825,Z6788,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4794,Z7673,(R u71 Z369 71)⟩,⟨Z1197,(R (R Z5498 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u7 Z1997 7),(R Z6130 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),Z6951,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4921,(R Z7814 u108 108),(R Z598 u108 108)⟩,⟨Z1393,(R (R Z5651 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2188 u108 108),Z6406,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3498,(R (R Z7133 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z775,(R (R Z5055 u63 63) u127 127),Z775,Z775⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5764 u45 45) u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6610,Z2488,Z2488⟩,⟨Z3754,(R (R Z7288 u108 108) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4559 u45 45),Z7517,(R Z269 u2 2)⟩,⟨Z1064,Z5368,Z1064,Z1064⟩,⟨Z1845,Z5962,Z1845,Z1845⟩,⟨(R Z2877 u127 127),Z6824,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z479,Z4831,(R Z7708 u108 108),Z479⟩,⟨(R u84 Z1226 84),(R Z5539 u29 29),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2036,(R Z6194 u28 28),Z2036,Z2036⟩,⟨Z3321,(R Z6988 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z653,Z4950,Z653,Z653⟩,⟨(R u84 Z1440 84),(R Z5685 u45 45),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2258,Z6458,Z2258,Z2258⟩,⟨Z3545,(R Z7165 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z798,Z5237,Z798,Z798⟩,⟨Z1651,Z5781,Z1651,Z1651⟩,⟨Z2576,(R Z6666 u116 116),Z2576,Z2576⟩,⟨Z3830,(R Z7356 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4683,(R Z7557 u108 108),(R u7 Z306 7)⟩,⟨Z1105,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1105,Z1105⟩,⟨(R (R Z1920 u69 69) u97 97),Z6018,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2928 u118 118),Z6850,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u107 Z526 107),Z4853,(R Z7748 u28 28),(R u107 Z526 107)⟩,⟨Z1322,(R (R (R Z5576 u29 29) u63 63) u127 127),Z1322,Z1322⟩,⟨Z2064,(R u61 Z6271 61),Z2064,Z2064⟩,⟨Z3372,(R Z7025 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z692,Z5007,Z692,Z692⟩,⟨(R u126 Z1533 126),(R (R Z5706 u63 63) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2347 u125 125),(R Z6518 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3610,Z7209,Z3610,Z3610⟩⟩,⟨⟨Z864,(R Z5273 u53 53),Z864,Z864⟩,⟨Z1729,(R Z5835 u45 45),Z1729,Z1729⟩,⟨Z2655,Z6719,Z2655,Z2655⟩,⟨Z4039,Z7400,Z4039,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z4249 u63 63) u127 127),(R (R Z7449 u28 28) u108 108),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u84 Z948 84),Z5315,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1796 107),(R Z5857 u53 53),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2683,(R Z6760 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z341 7),Z4771,(R Z7639 u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5447,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1975 u118 118),(R u61 Z6079 61),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6907 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z577,Z4889,(R Z7783 u108 108),Z577⟩,⟨Z1373,(R Z5634 u53 53),Z1373,Z1373⟩,⟨Z2136,Z6354,Z2136,Z2136⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),(R Z5043 u53 53),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,Z5741,Z1585,Z1585⟩,⟨(R u107 Z2440 107),(R Z6566 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3672,Z7259,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u84 (R u66 Z183 66) 84),(R Z4411 u29 29),(R (R Z7484 u108 108) u116 116),(R u84 (R u66 Z183 66) 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5349,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1829,(R u61 Z5903 61),Z1829,Z1829⟩,⟨Z2852,Z6795,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4798 u63 63) u127 127),(R Z7678 u108 108),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R Z5509 u29 29),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),(R u61 Z6139 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3206 126),Z6965,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R Z4929 u45 45),(R Z7825 u116 116),(R (R Z623 u29 29) u45 45)⟩,⟨(R u84 Z1425 84),Z5658,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2235 107),Z6418,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3505,Z7139,Z3505,Z3505⟩⟩,⟨⟨Z781,(R Z5200 u45 45),Z781,Z781⟩,⟨Z1635,Z5769,Z1635,Z1635⟩,⟨Z2500,Z6618,Z2500,Z2500⟩,⟨Z3762,Z7301,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4579,(R Z7525 u28 28),(R u66 Z286 66)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z5374 u45 45),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z1866 u108 108),Z5978,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2888,Z6831,Z2888,Z2888⟩⟩,⟨⟨(R u66 Z483 66),Z4836,(R Z7719 u108 108),(R u66 Z483 66)⟩,⟨(R u121 Z1265 121),(R (R Z5547 u29 29) u53 53),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2045,(R u61 Z6215 61),Z2045,Z2045⟩,⟨Z3326,(R Z6996 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z673 u30 30),(R Z4968 u29 29),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1478,Z5691,Z1478,Z1478⟩,⟨Z2262,(R Z6478 u108 108),Z2262,Z2262⟩,⟨Z3550,Z7188,Z3550,Z3550⟩⟩,⟨⟨Z802,(R Z5243 u53 53),Z802,Z802⟩,⟨Z1655,Z5786,Z1655,Z1655⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6682 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3860,(R Z7361 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4711 u53 53),Z7582,(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),(R (R Z5402 u63 63) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1925,(R u61 Z6031 61),Z1925,Z1925⟩,⟨(R u121 Z2952 121),(R Z6859 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z546,Z4857,(R Z7753 u28 28),Z546⟩,⟨Z1331,(R (R Z5581 u29 29) u53 53),Z1331,Z1331⟩,⟨Z2070,Z6306,Z2070,Z2070⟩,⟨Z3382,(R Z7033 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z701,Z5014,Z701,Z701⟩,⟨(R u126 Z1541 126),(R Z5713 u53 53),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2384 126),(R (R u61 Z6527 61) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3615,(R Z7223 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R (R Z887 u2 2) u20 20),(R (R Z5288 u45 45) u53 53),(R (R Z887 u2 2) u20 20),(R (R Z887 u2 2) u20 20)⟩,⟨Z1750,(R Z5839 u53 53),Z1750,Z1750⟩,⟨Z2659,Z6731,Z2659,Z2659⟩,⟨Z4079,Z7406,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4275,(R Z7457 u108 108),(R u66 Z87 66)⟩,⟨(R u84 Z997 84),Z5321,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z5862 u63 63) u127 127),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2757,(R Z6769 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z361 71),Z4778,(R (R Z7650 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5466,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),(R (R u61 Z6095 61) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z6922 u28 28),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z584,(R (R Z4893 u63 63) u127 127),(R (R Z7792 u108 108) u116 116),Z584⟩,⟨Z1379,(R Z5639 u53 53),Z1379,Z1379⟩,⟨(R (R Z2160 u41 41) u58 58),Z6374,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3452,(R Z7114 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z746 71),(R Z5047 u53 53),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1601 u127 127),Z5745,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2461,(R u61 Z6579 61),Z2461,Z2461⟩,⟨Z3690,Z7272,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4483 u45 45),Z7501,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5353,Z1023,Z1023⟩,⟨Z1833,(R u61 Z5919 61),Z1833,Z1833⟩,⟨Z2858,Z6800,Z2858,Z2858⟩⟩,⟨⟨Z450,Z4811,(R Z7691 u28 28),Z450⟩,⟨Z1217,(R (R Z5517 u29 29) u53 53),Z1217,Z1217⟩,⟨(R u71 Z2021 71),(R Z6154 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3302 126),Z6974,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,(R (R Z4936 u63 63) u127 127),(R Z7837 u108 108),Z635⟩,⟨(R u84 Z1429 84),Z5665,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6430,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3521,(R Z7148 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z787,(R (R Z5207 u63 63) u127 127),Z787,Z787⟩,⟨Z1640,(R (R Z5773 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2504,Z6634,Z2504,Z2504⟩,⟨Z3782,Z7314,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R Z4635 u45 45) u53 53),Z7531,(R u66 Z290 66)⟩,⟨Z1079,(R Z5378 u53 53),Z1079,Z1079⟩,⟨(R (R Z1870 u108 108) u116 116),(R u61 (R Z5991 u28 28) 61),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6840 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z489 u73 73),Z4843,(R Z7735 u28 28),(R Z489 u73 73)⟩,⟨Z1288,(R (R Z5563 u29 29) u45 45),Z1288,Z1288⟩,⟨Z2052,Z6230,Z2052,Z2052⟩,⟨Z3337,(R Z7005 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4978 u29 29) u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,Z5696,Z1487,Z1487⟩,⟨Z2332,(R Z6494 u28 28),Z2332,Z2332⟩,⟨Z3569,Z7196,Z3569,Z3569⟩⟩,⟨⟨Z806,Z5253,Z806,Z806⟩,⟨(R u1 Z1666 1),(R (R (R Z5822 u45 45) u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R Z6690 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3864,(R Z7379 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4734,(R (R Z7593 u28 28) u108 108),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5407 u63 63) u127 127),Z1129,Z1129⟩,⟨(R (R Z1945 u46 46) u54 54),Z6046,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z6867 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,Z4863,(R (R Z7757 u28 28) u116 116),Z551⟩,⟨Z1339,(R (R (R Z5586 u29 29) u63 63) u127 127),Z1339,Z1339⟩,⟨Z2074,Z6314,Z2074,Z2074⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨Z705,Z5018,Z705,Z705⟩,⟨(R u126 Z1546 126),(R (R Z5728 u45 45) u53 53),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2391 126),(R u61 (R Z6539 u28 28) 61),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,Z7230,Z3620,Z3620⟩⟩,⟨⟨(R u84 (R u66 Z904 66) 84),(R (R Z5297 u63 63) u127 127),(R u84 (R u66 Z904 66) 84),(R u84 (R u66 Z904 66) 84)⟩,⟨(R u66 Z1754 66),(R Z5843 u53 53),(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R Z2663 u116 116),Z6742,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4111,(R Z7421 u116 116),Z4111,Z4111⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4215,Z7436,(R (R u1 Z18 1) u2 2)⟩,⟨(R u66 Z909 66),Z5304,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨(R Z1759 u97 97),Z5850,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2669,Z6750,Z2669,Z2669⟩⟩,⟨⟨Z334,Z4745,(R Z7619 u108 108),Z334⟩,⟨(R u7 Z1141 7),(R (R (R Z5414 u53 53) u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,(R u61 Z6059 61),Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6874 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z561,(R (R (R Z4882 u45 45) u63 63) u127 127),(R (R (R Z7764 u28 28) u108 108) u116 116),Z561⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5613 u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2079,(R Z6334 u108 108),Z2079,Z2079⟩,⟨Z3427,(R Z7072 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5035 u45 45) u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1574 u29 29),(R Z5734 u53 53),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R u61 (R Z6551 u28 28) 61),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,⟨Z3647,Z7242,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4365 u63 63) u127 127),Z7474,Z141⟩,⟨(R u84 Z1004 84),(R (R Z5332 u29 29) u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1822,(R (R Z5868 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6783 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4789,(R Z7663 u108 108),(R u71 Z366 71)⟩,⟨Z1184,Z5492,Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z6118,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u108 108),Z6940,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z595 u108 108),Z4901,(R Z7808 u108 108),(R Z595 u108 108)⟩,⟨Z1390,(R Z5648 u53 53),Z1390,Z1390⟩,⟨(R Z2185 u108 108),(R Z6394 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3471,(R Z7130 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z770,(R Z5052 u53 53),Z770,Z770⟩,⟨Z1606,Z5750,Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R u61 Z6595 61) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3715,(R Z7281 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z262,Z4531,Z7513,Z262⟩,⟨Z1051,Z5363,Z1051,Z1051⟩,⟨Z1838,Z5954,Z1838,Z1838⟩,⟨Z2874,Z6820,Z2874,Z2874⟩⟩,⟨⟨(R Z462 u2 2),(R (R Z4822 u29 29) u53 53),Z7700,(R Z462 u2 2)⟩,⟨Z1223,(R Z5532 u29 29),Z1223,Z1223⟩,⟨Z2031,Z6178,Z2031,Z2031⟩,⟨(R Z3315 u127 127),Z6983,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z4947,(R (R Z7851 u108 108) u116 116),(R (R Z650 u69 69) u73 73)⟩,⟨(R u84 Z1437 84),Z5670,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2255,Z6446,Z2255,Z2255⟩,⟨Z3531,Z7160,Z3531,Z3531⟩⟩,⟨⟨Z795,(R (R Z5227 u29 29) u45 45),Z795,Z795⟩,⟨Z1646,(R (R Z5778 u63 63) u127 127),Z1646,Z1646⟩,⟨(R u121 Z2544 121),Z6654,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3825,(R Z7339 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4663,(R Z7548 u108 108),(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5391 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1905,(R u61 Z6007 61),Z1905,Z1905⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z6845 u28 28),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4848 u63 63) u127 127),(R Z7743 u28 28),(R Z518 u43 43)⟩,⟨Z1315,(R Z5572 u29 29),Z1315,Z1315⟩,⟨Z2059,(R u61 (R Z6255 u28 28) 61),Z2059,Z2059⟩,⟨Z3355,Z7022,Z3355,Z3355⟩⟩,⟨⟨Z683,Z4992,Z683,Z683⟩,⟨(R Z1498 u125 125),(R Z5703 u53 53),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2344 u125 125),Z6510,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3606,(R Z7205 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z814 1),(R Z5269 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R (R Z5832 u45 45) u53 53),Z1723,Z1723⟩,⟨Z2623,(R Z6710 u116 116),Z2623,Z2623⟩,⟨Z4023,(R (R Z7393 u108 108) u116 116),Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4237 u53 53),(R Z7446 u28 28),(R u66 (R u65 Z65 65) 66)⟩,⟨(R Z938 u20 20),Z5310,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1787 u43 43),Z5854,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2677,Z6755,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z338 7),Z4749,Z7635,(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5430 u29 29) u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u118 118),(R u61 Z6071 61),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3046 121),Z6895,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z573,Z4886,(R Z7772 u108 108),Z573⟩,⟨Z1369,(R (R Z5628 u45 45) u53 53),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R u61 Z6343 61) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3437,(R Z7085 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,Z5738,Z1581,Z1581⟩,⟨(R u107 Z2432 107),(R u61 (R Z6559 u28 28) 61),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3663,(R Z7251 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),(R (R Z4391 u29 29) u45 45),Z7478,(R (R Z165 u2 2) u20 20)⟩,⟨(R u84 Z1013 84),Z5341,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1826,(R u61 Z5875 61),Z1826,Z1826⟩,⟨Z2832,(R Z6789 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z370 71),(R Z4795 u53 53),(R Z7674 u108 108),(R u71 Z370 71)⟩,⟨(R Z1203 u20 20),(R Z5504 u53 53),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),(R u61 (R Z6131 u28 28) 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3202 126),Z6953,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4924,(R Z7819 u108 108),Z599⟩,⟨Z1421,(R (R Z5652 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2228 107),(R u61 Z6407 61),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3500,(R Z7134 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z777,(R (R Z5056 u63 63) u127 127),Z777,Z777⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5766 u45 45),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2489,(R u61 Z6611 61),Z2489,Z2489⟩,⟨Z3756,Z7293,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4563,(R Z7518 u108 108),(R Z270 u2 2)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5370,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1848,Z5966,Z1848,Z1848⟩,⟨Z2878,(R Z6825 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u66 Z480 66),Z4832,(R Z7710 u116 116),(R u66 Z480 66)⟩,⟨(R u84 Z1227 84),(R (R (R Z5541 u29 29) u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2041,Z6198,Z2041,Z2041⟩,⟨Z3322,(R Z6990 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R Z4951 u63 63) u127 127),Z654,Z654⟩,⟨Z1443,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1443,Z1443⟩,⟨Z2259,Z6470,Z2259,Z2259⟩,⟨Z3546,(R (R Z7168 u108 108) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z799,(R Z5239 u45 45),Z799,Z799⟩,⟨Z1652,(R (R Z5782 u63 63) u127 127),Z1652,Z1652⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z6674 u108 108),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨Z3854,(R Z7357 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4689 u63 63) u127 127),(R (R Z7562 u108 108) u116 116),(R u7 Z308 7)⟩,⟨Z1108,Z5397,Z1108,Z1108⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6022 u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z6852 u108 108),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u107 Z529 107),Z4854,(R Z7749 u28 28),(R u107 Z529 107)⟩,⟨Z1325,(R (R Z5577 u29 29) u53 53),Z1325,Z1325⟩,⟨Z2067,(R u61 Z6291 61),Z2067,Z2067⟩,⟨Z3373,Z7026,Z3373,Z3373⟩⟩,⟨⟨Z693,(R Z5008 u53 53),Z693,Z693⟩,⟨(R u126 Z1535 126),(R (R Z5707 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),(R (R u61 Z6519 61) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3611,Z7210,Z3611,Z3611⟩⟩,⟨⟨Z873,Z5275,Z873,Z873⟩,⟨(R Z1734 u2 2),(R (R (R Z5836 u45 45) u63 63) u127 127),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2656,Z6720,Z2656,Z2656⟩,⟨Z4055,(R Z7401 u28 28),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4251 u63 63) u127 127),(R (R Z7451 u28 28) u116 116),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u84 Z950 84),Z5317,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1797,(R (R (R Z5859 u53 53) u63 63) u127 127),Z1797,Z1797⟩,⟨(R Z2689 u20 20),(R Z6762 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z342 7),Z4772,(R Z7641 u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5448,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1976 u118 118),Z6082,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3059 121),Z6911,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z578,(R Z4890 u53 53),Z7784,Z578⟩,⟨Z1375,Z5636,Z1375,Z1375⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨Z3445,Z7101,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),Z5044,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1590,(R (R Z5742 u63 63) u127 127),Z1590,Z1590⟩,⟨(R Z2451 u127 127),(R u61 (R Z6567 u28 28) 61),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3674,(R Z7261 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z4417 u29 29) u63 63) u127 127),(R Z7485 u108 108),(R u84 Z184 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5350,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1830,(R u61 Z5907 61),Z1830,Z1830⟩,⟨Z2854,(R Z6796 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),Z4803,Z7679,(R u1 Z398 1)⟩,⟨Z1212,(R Z5511 u29 29),Z1212,Z1212⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3209 126),(R Z6967 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4930,(R (R Z7828 u108 108) u116 116),(R (R Z625 u29 29) u45 45)⟩,⟨Z1426,(R Z5659 u53 53),Z1426,Z1426⟩,⟨(R (R u107 Z2236 107) u108 108),Z6422,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3506,(R Z7141 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z783,Z5201,Z783,Z783⟩,⟨Z1637,(R Z5770 u53 53),Z1637,Z1637⟩,⟨(R Z2501 u108 108),(R Z6622 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3763,(R Z7303 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4585 u63 63) u127 127),(R Z7526 u28 28),Z287⟩,⟨(R (R Z1075 u69 69) u81 81),Z5375,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z1867 u116 116),Z5982,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2897,Z6833,Z2897,Z2897⟩⟩,⟨⟨(R u66 Z484 66),(R (R Z4837 u63 63) u127 127),(R Z7723 u108 108),(R u66 Z484 66)⟩,⟨(R u121 Z1268 121),(R (R (R Z5550 u29 29) u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2046,(R Z6218 u108 108),Z2046,Z2046⟩,⟨Z3327,(R (R Z6997 u28 28) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4969 u29 29),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1481,(R (R Z5692 u63 63) u127 127),Z1481,Z1481⟩,⟨(R Z2266 u43 43),(R (R u61 Z6479 61) u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3564,Z7190,Z3564,Z3564⟩⟩,⟨⟨Z803,(R (R Z5246 u63 63) u127 127),Z803,Z803⟩,⟨Z1656,(R (R Z5787 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2596,(R (R u61 Z6683 61) u116 116),Z2596,Z2596⟩,⟨Z3861,Z7364,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z4719 u53 53) u63 63) u127 127),(R Z7590 u28 28),(R u7 Z317 7)⟩,⟨(R Z1126 u118 118),Z5403,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1928,Z6038,Z1928,Z1928⟩,⟨(R u121 Z2953 121),(R Z6861 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z547,(R (R Z4858 u63 63) u127 127),(R Z7754 u28 28),Z547⟩,⟨Z1336,(R (R Z5582 u29 29) u53 53),Z1336,Z1336⟩,⟨Z2071,(R u61 Z6307 61),Z2071,Z2071⟩,⟨Z3384,Z7038,Z3384,Z3384⟩⟩,⟨⟨Z702,Z5015,Z702,Z702⟩,⟨(R u126 Z1542 126),Z5714,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2386 126),(R u61 Z6531 61),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,Z7227,Z3616,Z3616⟩⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5291 u45 45) u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u66 Z1751 66),Z5840,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R Z2660 u116 116),Z6733,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4091 u45 45),(R Z7407 u108 108),(R Z4091 u45 45),(R Z4091 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4283 u45 45),(R Z7459 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5326 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1818,(R Z5863 u53 53),Z1818,Z1818⟩,⟨Z2758,Z6773,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),(R Z4780 u53 53),Z7652,(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5467,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z6102,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6926,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z586,Z4895,(R Z7793 u108 108),Z586⟩,⟨Z1381,Z5640,Z1381,Z1381⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6378,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3454,(R Z7118 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),Z5048,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1602 u127 127),(R (R Z5746 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2463,Z6582,Z2463,Z2463⟩,⟨Z3696,(R Z7274 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4509 u63 63) u127 127),Z7503,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),Z5356,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1834,(R u61 Z5923 61),Z1834,Z1834⟩,⟨Z2863,Z6801,Z2863,Z2863⟩⟩,⟨⟨Z452,(R Z4813 u29 29),(R (R Z7693 u28 28) u108 108),Z452⟩,⟨(R u84 Z1219 84),(R (R (R Z5520 u29 29) u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2022 71),(R (R u61 Z6155 61) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3303 126),Z6976,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z641,Z4941,(R (R Z7838 u108 108) u116 116),Z641⟩,⟨(R u84 Z1431 84),Z5666,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R u107 Z2240 107) u108 108),(R u61 Z6431 61),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3522,(R Z7150 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z788,Z5210,Z788,Z788⟩,⟨Z1641,Z5774,Z1641,Z1641⟩,⟨(R Z2505 u108 108),(R Z6638 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3783,Z7315,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z4639 u45 45),Z7533,(R u66 Z291 66)⟩,⟨Z1082,Z5379,Z1082,Z1082⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨Z2912,(R Z6841 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z493,Z4844,(R (R Z7737 u28 28) u108 108),Z493⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5564 u29 29) u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2053,(R u61 Z6231 61),Z2053,Z2053⟩,⟨Z3339,Z7010,Z3339,Z3339⟩⟩,⟨⟨Z679,Z4985,Z679,Z679⟩,⟨Z1490,(R (R Z5697 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2334,(R u61 (R Z6495 u28 28) 61),Z2334,Z2334⟩,⟨Z3570,(R Z7198 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z807,Z5256,Z807,Z807⟩,⟨(R u1 Z1672 1),(R (R Z5824 u45 45) u53 53),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6694 u108 108) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3866,Z7383,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4737 u29 29),(R (R Z7595 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5409,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6047 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6869,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,(R Z4864 u53 53),(R (R Z7759 u28 28) u108 108),Z553⟩,⟨Z1340,(R (R Z5597 u63 63) u127 127),Z1340,Z1340⟩,⟨Z2075,Z6318,Z2075,Z2075⟩,⟨Z3413,(R Z7049 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),Z5019,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1547,(R Z5730 u45 45),Z1547,Z1547⟩,⟨(R u126 Z2393 126),(R Z6542 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,Z7232,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z905 84),(R Z5299 u53 53),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1755,Z5844,Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z6743,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7426,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z4223 u45 45),Z7438,(R u66 (R u65 Z62 65) 66)⟩,⟨(R u66 Z910 66),Z5305,(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1765,(R (R Z5851 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2671,Z6752,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),Z4746,(R Z7623 u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5415,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,(R Z6062 u28 28),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6876 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z564,Z4883,(R (R Z7765 u28 28) u108 108),Z564⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5614,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2080,(R (R u61 Z6335 61) u108 108),Z2080,Z2080⟩,⟨Z3428,Z7076,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),Z5036,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5735,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u107 Z2428 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3649,(R Z7244 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),(R Z4379 u29 29),(R Z7475 u108 108),(R (R Z162 u2 2) u20 20)⟩,⟨(R u84 Z1007 84),(R Z5333 u29 29),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1823,(R (R (R Z5870 u53 53) u63 63) u127 127),Z1823,Z1823⟩,⟨(R (R Z2769 u118 118) u125 125),Z6785,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4792,Z7667,(R u71 Z367 71)⟩,⟨Z1191,(R (R Z5493 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u7 Z1995 7),Z6122,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6941,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4902 u63 63) u127 127),(R Z7810 u116 116),(R Z596 u108 108)⟩,⟨Z1391,(R (R (R Z5649 u53 53) u63 63) u127 127),Z1391,Z1391⟩,⟨(R Z2186 u108 108),Z6398,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3472,(R Z7131 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z771,(R (R (R Z5053 u53 53) u63 63) u127 127),Z771,Z771⟩,⟨Z1614,(R (R Z5751 u63 63) u127 127),Z1614,Z1614⟩,⟨(R (R Z2480 u46 46) u64 64),(R u61 Z6599 61),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3729,Z7282,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z267,(R Z4539 u53 53),Z7514,Z267⟩,⟨Z1053,Z5366,Z1053,Z1053⟩,⟨Z1839,(R u61 Z5955 61),Z1839,Z1839⟩,⟨(R Z2875 u127 127),Z6821,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u66 Z477 66),(R (R (R Z4825 u29 29) u63 63) u127 127),(R Z7701 u108 108),(R u66 Z477 66)⟩,⟨Z1224,(R (R Z5534 u29 29) u45 45),Z1224,Z1224⟩,⟨Z2032,Z6182,Z2032,Z2032⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z4948 u53 53),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u84 Z1438 84),(R (R Z5671 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2256,(R u61 Z6447 61),Z2256,Z2256⟩,⟨Z3533,Z7162,Z3533,Z3533⟩⟩,⟨⟨Z796,(R (R Z5231 u29 29) u53 53),Z796,Z796⟩,⟨Z1649,(R Z5779 u53 53),Z1649,Z1649⟩,⟨(R (R Z2556 u81 81) u97 97),(R u61 Z6655 61),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3828,(R Z7343 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4671 u63 63) u127 127),(R Z7553 u108 108),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5394 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1911,Z6010,Z1911,Z1911⟩,⟨(R (R Z2926 u116 116) u118 118),(R (R Z6846 u28 28) u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R Z519 u43 43),Z4849,(R (R Z7744 u28 28) u108 108),(R Z519 u43 43)⟩,⟨Z1316,(R (R Z5573 u29 29) u53 53),Z1316,Z1316⟩,⟨Z2061,Z6258,Z2061,Z2061⟩,⟨Z3357,(R Z7023 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z689,Z5000,Z689,Z689⟩,⟨(R Z1499 u125 125),(R (R (R Z5704 u53 53) u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),(R u61 Z6511 61),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3608,Z7206,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z817 1),Z5270,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R (R Z5833 u45 45) u53 53),Z1724,Z1724⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z4027,(R Z7394 u108 108),Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4239 u53 53),(R Z7447 u28 28),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z940 u20 20),(R (R Z5311 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨Z2678,Z6758,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4750 u63 63) u127 127),Z7637,(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5437,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1973 u118 118),Z6074,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6896,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z574,Z4887,Z7776,Z574⟩,⟨Z1370,(R (R (R Z5631 u45 45) u63 63) u127 127),Z1370,Z1370⟩,⟨(R u121 Z2115 121),Z6346,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3439,Z7089,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5041 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,(R Z5739 u53 53),Z1582,Z1582⟩,⟨(R u107 Z2434 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3665,(R (R Z7253 u28 28) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4399 u29 29),(R Z7479 u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),Z5342,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,(R u61 Z5895 61),Z1827,Z1827⟩,⟨(R Z2848 u53 53),(R Z6791 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z386,Z4796,Z7675,Z386⟩,⟨(R Z1205 u20 20),(R (R (R Z5505 u53 53) u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),Z6134,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3203 126),(R Z6955 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z620 u29 29),Z4926,(R Z7821 u116 116),(R Z620 u29 29)⟩,⟨(R u84 Z1422 84),Z5653,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2230 107),(R u61 (R Z6411 u28 28) 61),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3501,(R (R Z7135 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z779,Z5197,Z779,Z779⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5767 u45 45) u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2490,(R Z6614 u108 108),Z2490,Z2490⟩,⟨Z3759,Z7295,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4567,(R Z7520 u116 116),(R u66 Z284 66)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5371,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1851,Z5970,Z1851,Z1851⟩,⟨Z2884,(R Z6827 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u66 Z481 66),(R Z4834 u53 53),(R Z7714 u108 108),(R u66 Z481 66)⟩,⟨Z1228,(R Z5544 u29 29),Z1228,Z1228⟩,⟨Z2042,Z6202,Z2042,Z2042⟩,⟨Z3323,(R Z6993 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z657,Z4960,Z657,Z657⟩,⟨Z1475,Z5687,Z1475,Z1475⟩,⟨Z2260,(R u61 Z6471 61),Z2260,Z2260⟩,⟨Z3547,(R Z7169 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z800,Z5240,Z800,Z800⟩,⟨Z1653,(R Z5783 u53 53),Z1653,Z1653⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R u61 Z6675 61) u108 108),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨Z3858,(R (R Z7358 u28 28) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4691 u63 63) u127 127),(R Z7563 u108 108),(R u7 Z309 7)⟩,⟨Z1116,Z5400,Z1116,Z1116⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R u61 Z6023 61) u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u121 Z2949 121),Z6856,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4855 u53 53),(R (R Z7750 u28 28) u108 108),(R u107 Z538 107)⟩,⟨Z1326,(R Z5578 u29 29),Z1326,Z1326⟩,⟨Z2068,Z6294,Z2068,Z2068⟩,⟨Z3375,(R Z7027 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z699,Z5009,Z699,Z699⟩,⟨(R u126 Z1536 126),Z5710,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),Z6522,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3612,(R Z7211 u108 108),Z3612,Z3612⟩⟩,⟨⟨Z882,(R (R Z5276 u63 63) u127 127),Z882,Z882⟩,⟨(R Z1735 u2 2),(R (R (R Z5837 u45 45) u63 63) u127 127),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2657,Z6725,Z2657,Z2657⟩,⟨Z4059,Z7403,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4259 u29 29),(R Z7452 u28 28),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u84 Z952 84),(R Z5319 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u107 Z1799 107),Z5860,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2691 u20 20),Z6764,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z343 7),Z4774,(R Z7646 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5452,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,(R Z6086 u108 108),Z1977,Z1977⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6913 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z580,Z4891,(R Z7785 u116 116),Z580⟩,⟨Z1377,(R (R Z5637 u63 63) u127 127),Z1377,Z1377⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z6362 u28 28),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3446,(R Z7108 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z5045,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,(R Z5743 u53 53),Z1591,Z1591⟩,⟨Z2454,Z6570,Z2454,Z2454⟩,⟨Z3677,Z7266,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4419 u29 29) u63 63) u127 127),(R Z7491 u28 28),(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5351 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1831,(R u61 Z5911 61),Z1831,Z1831⟩,⟨Z2855,Z6797,Z2855,Z2855⟩⟩,⟨⟨Z440,Z4806,(R (R Z7683 u108 108) u116 116),Z440⟩,⟨(R u84 Z1213 84),(R (R Z5513 u29 29) u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2018 71),Z6146,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6971,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z628,(R Z4933 u53 53),(R Z7829 u108 108),Z628⟩,⟨Z1427,Z5661,Z1427,Z1427⟩,⟨(R (R u107 Z2237 107) u108 108),Z6426,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3517,Z7146,Z3517,Z3517⟩⟩,⟨⟨Z784,Z5202,Z784,Z784⟩,⟨Z1638,Z5771,Z1638,Z1638⟩,⟨(R Z2502 u108 108),(R (R u61 Z6623 61) u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3776,Z7308,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4587 u63 63) u127 127),(R (R Z7527 u28 28) u108 108),Z288⟩,⟨Z1076,Z5376,Z1076,Z1076⟩,⟨(R (R Z1868 u108 108) u116 116),Z5986,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6835 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z485,Z4839,(R (R Z7728 u108 108) u116 116),Z485⟩,⟨(R u121 Z1274 121),(R (R Z5559 u29 29) u45 45),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2047,Z6222,Z2047,Z2047⟩,⟨Z3333,(R (R Z6999 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4971 u29 29) u45 45),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1484,Z5693,Z1484,Z1484⟩,⟨Z2325,(R Z6486 u116 116),Z2325,Z2325⟩,⟨Z3566,Z7191,Z3566,Z3566⟩⟩,⟨⟨Z804,Z5248,Z804,Z804⟩,⟨Z1657,(R (R Z5788 u63 63) u127 127),Z1657,Z1657⟩,⟨(R (R Z2607 u116 116) u118 118),Z6686,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3862,(R Z7373 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4727 u63 63) u127 127),(R Z7591 u28 28),(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),Z5405,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z6864,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4861,(R (R Z7755 u28 28) u108 108),Z548⟩,⟨Z1337,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),Z1337,Z1337⟩,⟨Z2072,(R Z6310 u28 28),Z2072,Z2072⟩,⟨Z3385,(R Z7043 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z703,Z5016,Z703,Z703⟩,⟨(R u126 Z1544 126),Z5715,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),(R Z6534 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3618,(R Z7228 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u84 (R u66 Z902 66) 84),(R Z5294 u53 53),(R u84 (R u66 Z902 66) 84),(R u84 (R u66 Z902 66) 84)⟩,⟨Z1752,Z5841,Z1752,Z1752⟩,⟨(R Z2661 u116 116),(R Z6738 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4099,Z7417,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4291,Z7462,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R Z5327 u29 29),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,(R (R (R Z5865 u53 53) u63 63) u127 127),Z1819,Z1819⟩,⟨Z2761,Z6774,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z4782,Z7654,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5471,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z6110,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6927,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z589,Z4896,Z7798,Z589⟩,⟨Z1384,Z5641,Z1384,Z1384⟩,⟨(R (R Z2162 u46 46) u58 58),(R u61 Z6379 61),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3456,Z7122,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),Z5049,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1603 u127 127),(R Z5747 u53 53),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2472,(R Z6586 u108 108),Z2472,Z2472⟩,⟨Z3708,Z7278,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4511 u63 63) u127 127),Z7506,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),Z5358,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1835,(R u61 Z5935 61),Z1835,Z1835⟩,⟨Z2864,(R Z6802 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z453,(R Z4816 u29 29),(R (R Z7695 u28 28) u116 116),Z453⟩,⟨(R u84 Z1220 84),(R Z5521 u29 29),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2023 71),(R Z6162 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3304 126),(R Z6978 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4942,(R Z7839 u108 108),(R (R Z646 u69 69) u73 73)⟩,⟨Z1432,Z5667,Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R Z6434 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3524,Z7152,Z3524,Z3524⟩⟩,⟨⟨Z790,Z5215,Z790,Z790⟩,⟨Z1642,(R Z5775 u53 53),Z1642,Z1642⟩,⟨(R Z2506 u108 108),Z6642,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3799,Z7326,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R (R Z4647 u45 45) u63 63) u127 127),Z7534,(R u66 Z292 66)⟩,⟨Z1088,Z5380,Z1088,Z1088⟩,⟨(R Z1893 u45 45),Z5998,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2913,(R Z6842 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z499,(R Z4845 u53 53),(R (R Z7739 u28 28) u116 116),Z499⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2055,Z6234,Z2055,Z2055⟩,⟨Z3351,(R Z7012 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4987 u53 53),Z680,Z680⟩,⟨(R Z1495 u125 125),Z5699,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2336,Z6498,Z2336,Z2336⟩,⟨Z3572,(R Z7200 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z808,(R (R Z5257 u63 63) u127 127),Z808,Z808⟩,⟨Z1712,(R (R (R Z5827 u45 45) u63 63) u127 127),Z1712,Z1712⟩,⟨Z2613,(R (R (R u61 Z6695 61) u108 108) u116 116),Z2613,Z2613⟩,⟨Z3868,(R Z7384 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4739,(R Z7596 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5410,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6051 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6870 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z555,Z4865,(R (R Z7761 u28 28) u116 116),Z555⟩,⟨Z1341,(R Z5604 u53 53),Z1341,Z1341⟩,⟨Z2076,(R u61 Z6319 61),Z2076,Z2076⟩,⟨Z3422,(R Z7051 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5020 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R (R (R Z5731 u45 45) u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2394 126),(R Z6546 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3635,Z7233,Z3635,Z3635⟩⟩,⟨⟨(R u84 (R u66 Z906 66) 84),Z5300,(R u84 (R u66 Z906 66) 84),(R u84 (R u66 Z906 66) 84)⟩,⟨(R u66 Z1756 66),(R (R Z5846 u63 63) u127 127),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2665,(R Z6744 u108 108),Z2665,Z2665⟩,⟨Z4191,Z7428,Z4191,Z4191⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36283 ok36283)
