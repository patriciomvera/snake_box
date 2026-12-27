import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s25352 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83570400100363) (lf 90117) (lf 90117)) (node (lf 10625756950164884652048) (lf 981883681927544884) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 137999850078246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 90166933192740) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 13490069641) (lf 1008923973604081750) (lf 13490069641) (lf 13490069641)) (node (lf 11141415048) (lf 963886881912307796) (lf 11141415048) (lf 11141415048)) (node (lf 7449862223) (lf 134705073340504) (lf 7449862223) (lf 7449862223)) (lf 8121147497)) (node (node (lf 1204243) (lf 981894680130830360) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9150593984532266614870) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 76971719917580) (lf 48934106603545) (lf 48934106603545)) (lf 3440925)) (node (node (lf 48932092846101) (lf 1026906484464451612) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107373) (lf 1130514566540247052) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 765694403246637078) (lf 6913040483) (lf 6913040483)) (lf 3457357))) (node (node (node (lf 1204359) (lf 981879282806915079) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 837769593765707830) (lf 2885984291) (lf 2885984291)) (node (lf 110514207752328) (lf 134703462531120) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856716849) (lf 93465468076074) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000833945388945089052676) (lf 1117015860944044043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 126457259835494) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839151171) (lf 675614717875765256) (lf 5839151171) (lf 5839151171)) (lf 2007229)) (node (node (lf 46731190542357) (lf 8412679151501408124952) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 1035947768579670106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558295504352788506) (lf 675621311724306452) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309863)) (node (node (lf 50029859676187) (lf 9150404810258172526636) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819341473) (lf 137998642053140) (lf 12819341473) (lf 12819341473)) (node (lf 1603338648727093284) (lf 8781505945485701529622) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 1116991672963498036) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 981884781439172662) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8043708269824413548682) (lf 16844980280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 130849266401328) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 8456634379) (lf 253963) (lf 253963)) (node (lf 1062952877763625100) (lf 9150621000632472748108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1531272257522515988) (lf 7231790286609372577804) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195139)) (node (node (lf 7822230218758660702340) (lf 9150620972045170425880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855784546461073558) (lf 125352782151780) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 765693303735009300) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 18143888236557) (lf 981879283881033772) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 134700241453078) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 765696604954247194) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359083))) (node (node (node (lf 581639) (lf 1116994971498381370) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 9150503897146556252218) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464516) (lf 134703462809670) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147479) (lf 130849266532408) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837190414745734) (lf 8412526029114077249560) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040452263) (lf 9150611997831264501844) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 693631312187310092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 7896026202252887867526) (lf 819740901605031964) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 134699301601288) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373654) (lf 855765298966937620) (lf 123160269373654) (lf 123160269373654)) (lf 3162431)) (node (node (lf 8117414157133615890572) (lf 1116987274044571692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111478853765) (lf 1103503965234642976) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 855771894291824672) (lf 66528037642343) (lf 66528037642343)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 837755301926486044) (lf 286727) (lf 286727)) (node (lf 10805813401) (lf 8486529193584326639668) (lf 10805813401) (lf 10805813401)) (node (lf 118211393167559) (lf 138000118186026) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826438324303) (lf 1071946878650089508) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 221195) (lf 117657073336406) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 116561655349332) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 138004682096728) (lf 14966972615) (lf 14966972615)) (lf 66527500640313)) (node (node (lf 10134659219) (lf 109961364357144) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1026938371241181270) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 882782497342423052) (lf 66526963769429) (lf 66526963769429)) (lf 3178785)) (node (node (lf 88520954929301) (lf 9150620974244193681436) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685058221) (lf 1130534357749841932) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 8191120063133374562326) (lf 15504023779) (lf 15504023779)) (lf 3342673))) (node (node (node (lf 1597579) (lf 94567329038380) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 1008916279908368438) (lf 12013838499) (lf 12013838499)) (node (lf 13490487432) (lf 16442327088) (lf 13490487432) (lf 13490487432)) (node (lf 974931) (lf 93465468141610) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 1117019159478976523) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 13422690410) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 74772696727560) (lf 14430150867) (lf 14430150867)) (lf 1126034063100707004)) (node (node (lf 117108257235091) (lf 981868288764755992) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930775) (lf 119855224062042) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 7010456383720266088468) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 85232590831888008332066826) (lf 9150422824656682041388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1556640) (lf 137998642249748) (lf 1556640) (lf 1556640)) (node (lf 1099008066820260004) (lf 82470352125974) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 954863185889493046) (lf 10000343173) (lf 10000343173)) (node (lf 15369281699) (lf 8486529194683838267446) (lf 15369281699) (lf 15369281699)) (node (lf 981897982089117834) (lf 16845176888) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056403) (lf 909834881834975288) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 6346382606463792283672) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1117004866230616140) (lf 4228259887) (lf 4228259887)) (node (lf 1098999269653364932) (lf 666609716570521612) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3285391)) (node (node (lf 47832447000599) (lf 83571340345368) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 126451354255462) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832738461) (lf 909808493555744788) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 1279039888305635340) (lf 1026915280557473836) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042086981) (lf 1130493676758532122) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 84666153828378) (lf 135805726941383) (lf 135805726941383)) (lf 3539307))) (node (node (node (lf 1630343) (lf 123158725222496) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 981886980865081402) (lf 12282290339) (lf 12282290339)) (node (lf 8707854107422429315212) (lf 138002265931850) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 1071967769371279434) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 810731504266543128) (lf 3288473613) (lf 3288473613)) (node (lf 1369155862660497452) (lf 9150621005030519259220) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 135804653068487) (lf 720652909951582220) (lf 135804653068487) (lf 135804653068487)) (lf 3293455)) (node (node (lf 18143619768341) (lf 9150503880653881835548) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 134699301928968) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 909808493958610964) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 6375612447) (lf 837768495193604148) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 137999715598372) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621361844068098148) (lf 1071944679627030560) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 1008892087766876188) (lf 548875) (lf 548875)) (node (lf 15100813469) (lf 1035926877858742324) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 138000118448170) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040902830) (lf 91265371144230) (lf 16040902830) (lf 16040902830))) (node (node (lf 1269899) (lf 119856096477274) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 117661166977110) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 138004682096744) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2040052)) (node (node (lf 10403111059) (lf 7896161310237346398232) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1117010363386036310) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601495457816) (lf 76971719983116) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3326241)) (node (node (lf 720660063086346376) (lf 1116978477951549468) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732412989545260630046) (lf 1130496974890811412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 82468741185558) (lf 15504007331) (lf 15504007331)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 94567329153068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 9150503894947532996662) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 138003608223792) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 1071950177185234986) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 9329049706) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 136352864649336) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 5682263784414951669772) (lf 14698602707) (lf 14698602707)) (lf 69826438225983)) (node (node (lf 117108257235077) (lf 8486511163792654336024) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 1026943868799320160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 720657307998093332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178801)) (node (node (lf 120409073868947) (lf 9150503889449974857772) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1130493676490096662) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7010483408616565243930) (lf 1892455) (lf 1892455)) (lf 3539301))) (node (node (node (lf 11074117765) (lf 100064887128118) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 1035927977370370102) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 134703328460868) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 111056043720760) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 702645112269930520) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 963886876946251860) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653250196) (lf 6051207673089068548108) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211529)) (node (node (lf 84023517546408279848181766) (lf 8043555121041219354652) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 66524279119897) (lf 1117019159881777254) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825498701911) (lf 882786895388934164) (lf 69825498701911) (lf 69825498701911)) (lf 3277113)) (node (node (lf 88521223397517) (lf 1035922479812231212) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 137999044509722) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 84669375119386) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309935))) (node (node (node (lf 1188963496369373188) (lf 112157702848519) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503646887) (lf 1035930177333149754) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 1130534361910591562) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 130849266532432) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 819738702179123224) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660481040) (lf 1117009263874408532) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1108007568553951430) (lf 7453223273088327909388) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227927)) (node (node (lf 18143619768329) (lf 954848891365916700) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 1130484879725854732) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510223393) (lf 81370840498196) (lf 6510223393) (lf 6510223393)) (lf 3227975)) (node (node (lf 4228112407) (lf 9150503893848021368884) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 1130534359360454692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098538) (lf 7453250307880231714852) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1116978477548142603) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 1116991671688364084) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093574) (lf 138000118644778) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407076245678) (lf 8781505954281794551846) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42333143965709) (lf 119856096591962) (lf 42333143965709) (lf 42333143965709)) (node (lf 837765199746654370) (lf 1035953272043389028) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1728595) (lf 666607517547266056) (lf 1728595) (lf 1728595)) (lf 2056413)) (node (node (lf 14161240211) (lf 954846691403137048) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 9150593986731289870426) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 50033349713947) (lf 882782499758440460) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 87971199107208) (lf 9150395803058917769260) (lf 87971199107208) (lf 87971199107208)) (node (lf 12819325111) (lf 137998641856532) (lf 12819325111) (lf 12819325111)) (node (lf 57731139018789) (lf 82469278122006) (lf 57731139018789) (lf 57731139018789)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 1008905281906409524) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 954863185017077814) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 134703462531128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 6979780656) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 136347495825415) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763674276) (lf 8486529206778466173004) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8043744303020015894674) (lf 6272559594774731063308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991345)) (node (node (lf 117110136283269) (lf 1026904285441196056) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 1117015860944175200) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853205) (lf 738671705970737172) (lf 14832853205) (lf 14832853205)) (lf 3309873)) (node (node (lf 8043618171440365453450) (lf 9150539918246993887276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 137998776074262) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 6272640667264605274138) (lf 57731273252903) (lf 57731273252903)) (lf 3228009))) (node (node (node (lf 13221798021) (lf 954865384912748602) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 100064014712886) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793849541) (lf 134703462613062) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007253) (lf 122052099637304) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 7822194189957278826520) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 9150593983432754987092) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 7453160222693544607756) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 118209782161559) (lf 810733702350274588) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405189058262892568) (lf 136347898544240) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 123710025195727) (lf 81369766494228) (lf 123710025195727) (lf 123710025195727)) (lf 3440955)) (node (node (lf 8117288054694580748428) (lf 1116987273641803820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747322053) (lf 1130525562596212762) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 87964688711712) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391859))) (node (node (node (lf 110511187370117) (lf 1008922874092453972) (lf 110511187370117) (lf 110511187370117)) (node (lf 11208532105) (lf 102263038017594) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 16442523728) (lf 6375989323) (lf 6375989323)) (lf 16577781943)) (node (node (lf 9731940489) (lf 837753101091291160) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 9150566962934502342742) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 765688906225369100) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3195163)) (node (node (lf 48929945346057) (lf 963856090620674076) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224218816401005428890) (lf 1130496974353940492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958095008) (lf 693636812966674454) (lf 123709958095008) (lf 123709958095008)) (lf 3162443)) (node (node (lf 18144022470681) (lf 954862085505450036) (lf 18144022470681) (lf 18144022470681)) (node (lf 12027664488512300269574) (lf 1130512369261789222) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676909) (lf 90163711967268) (lf 15906676909) (lf 15906676909)) (lf 954846693215076376))))) (node (node (node (node (node (lf 155653) (lf 83572212875288) (lf 155653) (lf 155653)) (node (lf 10625756950164884619280) (lf 981883683269722164) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 113812943986883) (lf 1130525563401519142) (lf 113812943986883) (lf 113812943986883)) (node (lf 69826572574827) (lf 855774093315080228) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13490135177) (lf 117657073172566) (lf 13490135177) (lf 13490135177)) (node (lf 1360008) (lf 1008922878186094676) (lf 1360008) (lf 1360008)) (node (lf 13893198023) (lf 138003608223832) (lf 13893198023) (lf 13893198023)) (lf 8121032793)) (node (node (lf 1543675923) (lf 1008916277895102488) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1008923972731666518) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 76972793659404) (lf 66526963769431) (lf 66526963769431)) (lf 3473693)) (node (node (lf 31338296188937) (lf 9150611967044938924060) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548469) (lf 134699570298892) (lf 1548469) (lf 1548469)) (node (lf 7181475939) (lf 7010528442413815775254) (lf 7181475939) (lf 7181475939)) (lf 3178833))) (node (node (node (lf 1335431) (lf 1008900883859898412) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 9150422830154240180278) (lf 2886000675) (lf 2886000675)) (node (lf 110514207752328) (lf 138001997414448) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584161841) (lf 855777391849963562) (lf 7584161841) (lf 7584161841))) (node (node (lf 81000834017446539126980612) (lf 1117015862219309152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 126457259884646) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 7010456377123196321800) (lf 5839151123) (lf 5839151123)) (lf 1941725)) (node (node (lf 46732801155093) (lf 963853890657894424) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319459988) (lf 119854284488794) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610379350219) (lf 675621313871790100) (lf 122610379350219) (lf 122610379350219)) (lf 3326247)) (node (node (lf 32437539397651) (lf 7896044227642150830124) (lf 32437539397651) (lf 32437539397651)) (node (lf 1556668) (lf 134700107235348) (lf 1556668) (lf 1556668)) (node (lf 130307497681093) (lf 7453367393773962166294) (lf 130307497681093) (lf 130307497681093)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 98964502642699) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 9150566945342316298294) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927853687049044106) (lf 16442392632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 999903577189630008) (lf 2023635) (lf 2023635))) (node (node (lf 647179) (lf 9329164400) (lf 647179) (lf 647179)) (node (lf 1433647) (lf 1117004865827848268) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 7305577262904345001996) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3219847)) (node (node (lf 7822230220957683957892) (lf 83570400772120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 1117018059967430756) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101304989) (lf 765693304271880212) (lf 15101304989) (lf 15101304989)) (lf 3473717)) (node (node (lf 15944730714125) (lf 9150566939844758159404) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1130525562327777302) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8191120065332397817882) (lf 131407143526599) (lf 131407143526599)) (lf 3441003))) (node (node (node (lf 1122439) (lf 102263910547514) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 9150539925943575281722) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990904631520952460) (lf 138001997692998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 1071964470836396100) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 810731502924365848) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1026937271729553492) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631495) (lf 7010456379322219577356) (lf 122609976631495) (lf 122609976631495)) (lf 3211535)) (node (node (lf 963870386017198214) (lf 819740902544556060) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414164371814629418) (lf 137997836484616) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269373646) (lf 7453367392674450538516) (lf 123160269373646) (lf 123160269373646)) (lf 3309887)) (node (node (lf 2214846491) (lf 8412535051706494795828) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 1130534359092019232) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 87966836260896) (lf 66528037642341) (lf 66528037642341)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 954848892238331932) (lf 548871) (lf 548871)) (node (lf 123705863938201) (lf 1026919678603984948) (lf 123705863938201) (lf 123705863938201)) (node (lf 127007486189767) (lf 138000118251562) (lf 127007486189767) (lf 127007486189767)) (node (lf 110620845065368920025317422) (lf 90166933520420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 352267) (lf 1008926172627337306) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 1008923977697722454) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 138003608305758) (lf 16040714439) (lf 16040714439)) (lf 13872496543862660726840)) (node (node (lf 10403094675) (lf 918817893981454360) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1035945569556414550) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 891789696731381772) (lf 53332287332377) (lf 53332287332377)) (lf 3244321)) (node (node (lf 84122774184073) (lf 85769424027676) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1130485979774369812) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 8781415873493153955862) (lf 15369789635) (lf 15369789635)) (lf 3375445))) (node (node (node (lf 1335443) (lf 1116987273641295883) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 109963377508406) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 16844980272) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1071950177184972842) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 1117019160754192486) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 13422805098) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 74773770469384) (lf 14698586323) (lf 14698586323)) (lf 8523800671)) (node (node (lf 117108525670547) (lf 981868289167409176) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 1117012562812010586) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 693635712381304852) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 85232590957988797898440714) (lf 837764097147093036) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1540256) (lf 1103512760522489876) (lf 1540256) (lf 1540256)) (node (lf 1099004218327990436) (lf 1071939182069088278) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 963870385144250422) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 1026920778115612726) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 134706147213368) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 107757508788280) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 6641530511643681980440) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 8265105231896812109908) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364884) (lf 8191020978444014092300) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3318163)) (node (node (lf 84022336846697872777953286) (lf 1116976278928293912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813337) (lf 1117019159479009382) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 81369766428692) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 1279038238836817932) (lf 9150611975841031946284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953868503918561476612) (lf 1130494776270176282) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941351) (lf 855768595756941338) (lf 135805726941351) (lf 135805726941351)) (lf 3162479))) (node (node (node (lf 1122313) (lf 136352864723064) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 1008908579568877626) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472097415308) (lf 1130525565817438282) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986798679) (lf 1071967769371410506) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 7822239225953552613400) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 1035944470984310868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 7010483400919983849484) (lf 122609976533143) (lf 122609976533143)) (lf 3326223)) (node (node (lf 13745439023113) (lf 8412670146501176623132) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 134699302060040) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690018385) (lf 909808494495481876) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 2080595991) (lf 954873084245606452) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 1130514568150859812) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 87967910264864) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 85771235967004) (lf 286739) (lf 286739)) (node (lf 10805780625) (lf 9150620987438333214772) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 138000118513706) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407076245678) (lf 91266444886054) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 1117012562409111563) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 123158725001312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540220432) (lf 5460866824533992112136) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2056411)) (node (node (lf 12013723795) (lf 8265096191712208519192) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 117656200806486) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1794139) (lf 76972793724940) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 720660063086346376) (lf 7822230229749414133804) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732696719070832541726) (lf 134700106907668) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1035953273856082082) (lf 82469278056470) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539285))) (node (node (node (lf 1089541) (lf 837768496066019380) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 7896161326730020814902) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 16442523696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 104457765847088) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7526974222789667537028) (lf 136347495776267) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 954875278705459276) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134467) (lf 5903624713299868942348) (lf 14430134467) (lf 14430134467)) (lf 1040505)) (node (node (lf 117110136316053) (lf 1008889886931681304) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 9150621011627589025888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224362949183415074970) (lf 7010483405318030360596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211569)) (node (node (lf 837755303000948874) (lf 7896161321232462676012) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 1130494776001740822) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616163) (lf 720660608680460314) (lf 61029942616163) (lf 61029942616163)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 100063074762763) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 9150620988537844842550) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 134703328591940) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 111057654333496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433745) (lf 9150287705672744402968) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 8412724220483030745172) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 6272568601973985820684) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 84023517546408279781031942) (lf 774704904928591900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405154423445291032) (lf 136347495825514) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 69825364451415) (lf 891794094777892884) (lf 69825364451415) (lf 69825364451415)) (lf 3309881)) (node (node (lf 88521223348365) (lf 9150620983040286703660) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 1130512368456482842) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 855768597501820954) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703))) (node (node (node (lf 1188963496839159814) (lf 1117004865827602443) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 127005875298467) (lf 102262098444346) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 16442392656) (lf 6376005711) (lf 6376005711)) (node (lf 16712130775) (lf 130849266532440) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288604689) (lf 9150404799263056248856) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 116556689178708) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 738667310071709708) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277079)) (node (node (lf 31338296188951) (lf 8265105201110486532124) (lf 31338296188951) (lf 31338296188951)) (node (lf 9224227824150620029098) (lf 1130485979237498892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025212065) (lf 1071938082557329428) (lf 123710025212065) (lf 123710025212065)) (lf 3260743)) (node (node (lf 6375596055) (lf 8412670159695316156468) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 1130496976098770982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545428901930) (lf 765702101975515172) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 702645114081869848)))) (node (node (node (node (lf 1204357) (lf 1116978478823964700) (lf 1204357) (lf 1204357)) (node (lf 1008894837687255184) (lf 98964503134260) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466157489704943750) (lf 1130534359763107882) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856913489) (lf 1071947978161979430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42333143932933) (lf 1026943869671735392) (lf 42333143932933) (lf 42333143932933)) (node (lf 783720904639398026) (lf 125357748256868) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 8781316786604770230280) (lf 5839167571) (lf 5839167571)) (lf 2056381)) (node (node (lf 7748434236364146507923) (lf 9150539907251877609496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1008926171754922074) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 1071933684510752780) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559)) (node (node (lf 87971199090824) (lf 810742499382820908) (lf 87971199090824) (lf 87971199090824)) (node (lf 12819325103) (lf 1103490770289606676) (lf 12819325103) (lf 12819325103)) (node (lf 1603338648727339076) (lf 82470351863830) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3277145))) (node (node (node (lf 4630585349) (lf 98963563118603) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8412679167994082541622) (lf 55528894275619) (lf 55528894275619)) (node (lf 113813212455107) (lf 138001997414456) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007251) (lf 130849266139184) (lf 2007251) (lf 2007251))) (node (node (lf 139271) (lf 136347495825419) (lf 139271) (lf 139271)) (node (lf 1062944631225090188) (lf 1026932872743518284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 666609713886167052) (lf 1744981) (lf 1744981)) (lf 991329)) (node (node (lf 6641530511650192507012) (lf 9150611964845915668504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 123153758945376) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 738671706507608084) (lf 14832853197) (lf 14832853197)) (lf 3326257)) (node (node (lf 981886983751221386) (lf 8265105209906579554348) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235326147) (lf 1130512368188047382) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 8191102050933888303130) (lf 61029808365607) (lf 61029808365607)) (lf 3260777))) (node (node (node (lf 73735) (lf 1008908580441292858) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1116992771199991862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 138001997496390) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007221) (lf 6980042808) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 7895981166252251250712) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1008922873220038740) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 675616915288408076) (lf 52232641470535) (lf 52232641470535)) (lf 3178765)) (node (node (lf 118209782145171) (lf 9150395794262824747036) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 1130480481410842632) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 999880487445397524) (lf 123710025162959) (lf 123710025162959)) (lf 3473723)) (node (node (lf 8117414157133615939732) (lf 94566456573996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840344261) (lf 137999044902938) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 87966299324448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627))) (node (node (node (lf 13490004101) (lf 1117009263874179083) (lf 13490004101) (lf 13490004101)) (node (lf 11141415048) (lf 1116994970625966138) (lf 11141415048) (lf 11141415048)) (node (lf 7449731147) (lf 16845176912) (lf 7449731147) (lf 7449731147)) (lf 16577650871)) (node (node (lf 10805715085) (lf 9150422813661565763608) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 981902374967394390) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 765688908372852748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277083)) (node (node (lf 48932092846103) (lf 9150593952646429409308) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227823600260169882) (lf 134699570036748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101313184) (lf 720658410730946582) (lf 15101313184) (lf 15101313184)) (lf 3195211)) (node (node (lf 53328528777241) (lf 8265105214304626065460) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 1130514568285077542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906480301) (lf 909817289648767012) (lf 15906480301) (lf 15906480301)) (lf 1008889885857349639))))) (node (node (node (node (node (lf 286725) (lf 810733704162213916) (lf 286725) (lf 286725)) (node (lf 10625756950164750401552) (lf 9150593965840568942644) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118210990497987) (lf 137999850209318) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826572574823) (lf 90165859516452) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7379382255801213173892) (lf 1117010363385823243) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1343624) (lf 116561655234644) (lf 1343624) (lf 1343624)) (node (lf 14966972619) (lf 16442523736) (lf 14966972619) (lf 14966972619)) (lf 8121032761)) (node (node (lf 1812111379) (lf 109961364242456) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 8486529212276024311894) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 1071933684510490636) (lf 53332287348761) (lf 53332287348761)) (lf 3490077)) (node (node (lf 48932092911641) (lf 1026906485403975708) (lf 48932092911641) (lf 48932092911641)) (node (lf 1548461) (lf 137998105182220) (lf 1548461) (lf 1548461)) (node (lf 7181492323) (lf 765694405394120726) (lf 7181492323) (lf 7181492323)) (lf 3244369))) (node (node (node (lf 1204363) (lf 1035922481624170540) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 837769594705231926) (lf 11208532131) (lf 11208532131)) (node (lf 110514207752328) (lf 134703730999344) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129454063665) (lf 909820588183715882) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86321394720901) (lf 123154631475296) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 1117019164847833190) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 693629115311538184) (lf 6107586627) (lf 6107586627)) (lf 1941693)) (node (node (lf 46731190509573) (lf 9150548914451132366872) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 119855224012890) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 6272586620770541846548) (lf 122610379350171) (lf 122610379350171)) (lf 3162411)) (node (node (lf 50031738724379) (lf 8043618180232095678508) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752224416) (lf 1130525562193559572) (lf 12752224416) (lf 12752224416)) (node (lf 125909316706469) (lf 882787995705966614) (lf 125909316706469) (lf 125909316706469)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 98965375664180) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 1008906379606097974) (lf 11611185315) (lf 11611185315)) (node (lf 981897982156300426) (lf 138003608223800) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023603) (lf 104460584468536) (lf 2023603) (lf 2023603))) (node (node (lf 253959) (lf 136347898544139) (lf 253959) (lf 253959)) (node (lf 3288719403) (lf 1117004865827897420) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 7453151215494289850380) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227907)) (node (node (lf 7822230220957885309060) (lf 1116976278525526040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220161174) (lf 125352782200932) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 765693306419363860) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 18143888187405) (lf 9150593961442522431532) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 137998776467478) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 765696606027989018) (lf 131407143526567) (lf 131407143526567)) (lf 3457387))) (node (node (node (lf 1237127) (lf 123158724870151) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 954865384040333370) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 1130534361642156102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800679) (lf 1071964470836527172) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 810731503327019032) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 1035944469642133588) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 693631314334793740) (lf 122609976631447) (lf 122609976631447)) (lf 3244303)) (node (node (lf 963870385950048390) (lf 837755301054070812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629402) (lf 134699301863432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269340878) (lf 882786896194338836) (lf 123160269340878) (lf 123160269340878)) (lf 3350935)) (node (node (lf 2214846487) (lf 819754095744565300) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 1130496975964553252) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621357445551800420) (lf 87967910002720) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 963856091224653852) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 9150611980239078457396) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 1130512369530224682) (lf 127008023060679) (lf 127008023060679)) (node (lf 110621361578709332299202606) (lf 7010528451209908797478) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 614411) (lf 119853881704455) (lf 614411) (lf 614411)) (node (lf 58827831861283) (lf 117661166862422) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 1130534363252768862) (lf 16040845519) (lf 16040845519)) (lf 16712122612)) (node (node (lf 12013707411) (lf 918817894384107544) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 9150621006130030886998) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865689) (lf 909804095509299212) (lf 66526426865689) (lf 66526426865689)) (lf 3277089)) (node (node (lf 88520954929289) (lf 1116978477548830748) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 1130488178797658132) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 82467130572822) (lf 15369789603) (lf 15369789603)) (lf 3391829))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1117002670965456950) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 16442392624) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 8781505956480817807402) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 126452293746699) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 136352864600176) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 1071931485487693832) (lf 14295916739) (lf 14295916739)) (lf 8523735135)) (node (node (lf 117110136283283) (lf 9150566928849641881624) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1026943867859796064) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 8781343814799604269076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457325)) (node (node (lf 85232590957989897410068490) (lf 1117002670294368300) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1130534358286712852) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 6272613645666841002010) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 981884783653765174) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 1026920779055136822) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 138004682096696) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 108858631045176) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 7822122132363240767512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 963886876006727764) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 666609717644263436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3449251)) (node (node (lf 84023517438318590189256710) (lf 6641602571436743295004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279136309) (lf 1117019159479058534) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034775) (lf 1071938082557001748) (lf 53332690034775) (lf 53332690034775)) (lf 3178809)) (node (node (lf 1279039888305586188) (lf 1026915281496997932) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 112713432342723) (lf 1130496975293464602) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143297191) (lf 84668301377562) (lf 131407143297191) (lf 131407143297191)) (lf 3244399))) (node (node (node (lf 9739988966106397196292) (lf 13422878846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 1035930175990972474) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 134703731245130) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 6980042832) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 7896026202248525037592) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 116555749605460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653068439) (lf 738667308461096972) (lf 135804653068439) (lf 135804653068439)) (lf 3162391)) (node (node (lf 31337759301653) (lf 954848890426392604) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911276715) (lf 1130534357481406472) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 81369766690836) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 4228112411) (lf 1008916279774150708) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 134701180977188) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 58830516477995) (lf 1071944679627227168) (lf 58830516477995) (lf 58830516477995)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 85769423388683) (lf 548899) (lf 548899)) (node (lf 123705863905425) (lf 1116991671688314932) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486430125394151096454) (lf 1130525563669954602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040706222) (lf 1071947978161717286) (lf 16040706222) (lf 16040706222))) (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 1117015866312949856) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716473473078771728) (lf 5534689829625983565832) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2056379)) (node (node (lf 14161207443) (lf 8412670144302153367576) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 1117010363788755030) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232909905947) (lf 1071933684510556172) (lf 52232909905947) (lf 52232909905947)) (lf 3195173)) (node (node (lf 87971199107220) (lf 8486313016404165951532) (lf 87971199107220) (lf 87971199107220)) (node (lf 11732696719070832476190) (lf 137998641790996) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1876069) (lf 1071939182068629526) (lf 1876069) (lf 1876069)) (lf 3359063))) (node (node (node (lf 872488965) (lf 954862086377865268) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 954863184077553718) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 16845176880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 5369167920) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 136348770959466) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 9150539935839179931724) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 6051198665889813790732) (lf 14430134419) (lf 14430134419)) (lf 1040497)) (node (node (lf 117108525670533) (lf 9150593950447406153752) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 1117015860944126048) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956382669815962) (lf 720657309608706068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244337)) (node (node (lf 981870491076804746) (lf 8265096202707324796972) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13356277955) (lf 1130496975025029142) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 738675005042491418) (lf 61029942616135) (lf 61029942616135)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 1116992772475125814) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 1035927978309894198) (lf 15369412773) (lf 15369412773)) (node (lf 1495239061920104460) (lf 1130534361507938372) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2040053) (lf 6979977272) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 702645113209454616) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 8486511196778003169364) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 675616913140924428) (lf 52232775721031) (lf 52232775721031)) (lf 3260681)) (node (node (lf 100615582834835) (lf 9150359765465805717532) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405189058262908980) (lf 8456634474) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 69825364451359) (lf 909808493555810324) (lf 69825364451359) (lf 69825364451359)) (lf 3359035)) (node (node (lf 121506840682645) (lf 1035922480751755308) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311491) (lf 1130514567479771162) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 84669375381530) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3482023))) (node (node (node (lf 9731907717) (lf 963886877550231636) (lf 9731907717) (lf 9731907717)) (node (lf 127005875364007) (lf 102263037968442) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 16845045840) (lf 7449747535) (lf 7449747535)) (lf 16712130743)) (node (node (lf 5436088337) (lf 819738703521300504) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1117009264277127252) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 738667310608580620) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293463)) (node (node (lf 48930482233367) (lf 963856089681149980) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227824150620029082) (lf 1130488178260787212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101313244) (lf 6272586621870053474326) (lf 15101313244) (lf 15101313244)) (lf 3293511)) (node (node (lf 6375858207) (lf 954862084565925940) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 137999849750566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 765702102512386084) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810731505138958360)))) (node (node (node (node (lf 1335429) (lf 85771236130844) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 1116991672091082804) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 16442130480) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913457) (lf 93462246850602) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42334217805837) (lf 123154631311456) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 1117018065336205412) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107603027) (lf 675614714654539784) (lf 6107603027) (lf 6107603027)) (lf 2007277)) (node (node (lf 1220629) (lf 954846692342661144) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574692) (lf 1026940570264436826) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1558297154224275482) (lf 76972793987084) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227943)) (node (node (lf 1269787) (lf 8412535047308448284716) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1130514567077117972) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727339044) (lf 1071939182068695062) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 98965375549492) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8486466144289054965814) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 138002265882680) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 5906235440) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 136348770959472) (lf 253969) (lf 253969)) (node (lf 1062952877763674252) (lf 9150611993433217990732) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 666609714423037964) (lf 48933972254741) (lf 48933972254741)) (lf 925793)) (node (node (lf 7822122132367603810436) (lf 1026904286380720152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322647) (lf 1117015861346893920) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 738671708655091732) (lf 14832853149) (lf 14832853149)) (lf 3375413)) (node (node (lf 1286173) (lf 963864885371519020) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1130514567211335702) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780391) (lf 765696602806763546) (lf 65428391780391) (lf 65428391780391)) (lf 3309929))) (node (node (node (lf 188423) (lf 102263910432826) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 100064014762038) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 134703462678598) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 130849266401336) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 8264916047727113371672) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 8486529211176512684116) (lf 16040452267) (lf 16040452267)) (node (lf 65427317907527) (lf 675616915825278988) (lf 65427317907527) (lf 65427317907527)) (lf 3195149)) (node (node (lf 819738705199775878) (lf 810733703289798684) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576115755) (lf 1130493675550572552) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245099727) (lf 81370840236052) (lf 122610245099727) (lf 122610245099727)) (lf 3506491)) (node (node (lf 8117414157133615939724) (lf 1116987273641852972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112713432342661) (lf 1130534358689366042) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454243941) (lf 87967909937184) (lf 62129454243941) (lf 62129454243941)) (lf 3506547))) (node (node (node (lf 10268844169) (lf 1117009265149542484) (lf 10268844169) (lf 10268844169)) (node (lf 1360036) (lf 1008918480139583564) (lf 1360036) (lf 1360036)) (node (lf 6375989319) (lf 134706147213392) (lf 6375989319) (lf 6375989319)) (lf 1117028512710705334)) (node (node (lf 10805715081) (lf 954873082366558232) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 8412724221582542372950) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 765688909446594572) (lf 53332287348821) (lf 53332287348821)) (lf 3293467)) (node (node (lf 31337759285257) (lf 1008892086894460956) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548475) (lf 137998104920076) (lf 1548475) (lf 1548475)) (node (lf 15101296800) (lf 6272631657866327261206) (lf 15101296800) (lf 15101296800)) (lf 3260747)) (node (node (lf 10625473221738958618640) (lf 9150548929844295155764) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736550504384708614) (lf 137999850012710) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307430383788) (lf 90165322580004) (lf 130307430383788) (lf 130307430383788)) (lf 1008889885857349643))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 1008905281033994292) (lf 88521223381137) (lf 88521223381137)) (node (lf 127007083520195) (lf 1130534359494672422) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324327) (lf 90166933258276) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 117656200593419) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1117009269243183188) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 134706147213400) (lf 16040714443) (lf 16040714443)) (lf 8120901689)) (node (node (lf 1812127763) (lf 1117002668952191000) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1026938370301657174) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 855760899175546892) (lf 66526426882073) (lf 66526426882073)) (lf 3522845)) (node (node (lf 48932092846089) (lf 1035913683719208988) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548445) (lf 134699570495500) (lf 1548445) (lf 1548445)) (node (lf 7181459523) (lf 765694405930991638) (lf 7181459523) (lf 7181459523)) (lf 3293521))) (node (node (node (lf 1335435) (lf 94567328989228) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 954873084379824182) (lf 11476967587) (lf 11476967587)) (node (lf 13490503816) (lf 138002265882672) (lf 13490503816) (lf 13490503816)) (node (lf 7583965233) (lf 93464394399786) (lf 7583965233) (lf 7583965233))) (node (node (lf 95118293082253) (lf 1117018059967332363) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 126457259999334) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 720650714149552136) (lf 6107586579) (lf 6107586579)) (lf 1810621)) (node (node (lf 46732801187861) (lf 963853891597418520) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 1117012562409291866) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066955) (lf 693635710233821204) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 50031738740763) (lf 837764095804915756) (lf 50031738740763) (lf 50031738740763)) (node (lf 12752224416) (lf 134700107366420) (lf 12752224416) (lf 12752224416)) (node (lf 1099008066820260036) (lf 909809593470238742) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 837769595577647158) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 1008906380545622070) (lf 12148056227) (lf 12148056227)) (node (lf 981896882577490058) (lf 16442523704) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056419) (lf 1071961172301299768) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 136348771008632) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 112158642667596) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 666609716033650700) (lf 117112149942421) (lf 117112149942421)) (lf 3252619)) (node (node (lf 1237015) (lf 1116976278525575192) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 1117018060370149476) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 81367618945044) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 1279039888305635348) (lf 1008900882987483180) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1613893) (lf 1130534358420930582) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 8781415875692177211418) (lf 127008828350631) (lf 127008828350631)) (lf 3506539))) (node (node (node (lf 1368199) (lf 123158724870155) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 9150548933142830039098) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472097464460) (lf 134703731048522) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523800663) (lf 1071965570348154950) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 9150395792063801491480) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842879504) (lf 1035944470044786772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 118211661586583) (lf 6272613637970259607564) (lf 118211661586583) (lf 118211661586583)) (lf 3260687)) (node (node (lf 1253401) (lf 1117002669220626460) (lf 1253401) (lf 1253401)) (node (lf 1414164371814563866) (lf 137997836746760) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610177982670) (lf 891794095985967124) (lf 122610177982670) (lf 122610177982670)) (lf 3547567)) (node (node (lf 4228128799) (lf 819754096684089396) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 137999715532836) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361844068098150) (lf 87967910199328) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 981870490002604060) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 1026919679543509044) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023044291) (lf 1130514568553513002) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040902862) (lf 891803990382542886) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155211) (lf 119856096428122) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1117010368754810966) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 134706147213416) (lf 62128917192781) (lf 62128917192781)) (lf 16712122612)) (node (node (lf 14161191059) (lf 9150503878454858579992) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1035945570495938646) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 76971183112204) (lf 66526963769369) (lf 66526963769369)) (lf 3293473)) (node (node (lf 88520954912905) (lf 85770363600924) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 1130493676355878932) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 909809593067372566) (lf 15504007363) (lf 15504007363)) (lf 3424597))) (node (node (node (lf 1597603) (lf 94566456066055) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 918834387058524214) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 16845045808) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 93465468403754) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 7517061127) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 13422805104) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916691) (lf 5534689831825006821388) (lf 14295916691) (lf 14295916691)) (lf 8523735103)) (node (node (lf 117108525703317) (lf 8412724187497681911832) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 9150612004428334268512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 6272613642368306118676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522861)) (node (node (lf 120409073885339) (lf 918828889097732140) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 1130488178931875862) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 720660606532976666) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 1008906381418037302) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 1035927976967716918) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 134703328395332) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 1071965570347876408) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 8412417942723020161048) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 9150548947436481200212) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 8781316788803793485836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 7822194192156302082076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136281) (lf 126452293828710) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825498701915) (lf 855765297222058004) (lf 69825498701915) (lf 69825498701915)) (lf 3227961)) (node (node (lf 88521223397525) (lf 1035922479409578028) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853827) (lf 137999044444186) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805189808295) (lf 999883785980280858) (lf 135805189808295) (lf 135805189808295)) (lf 3285391))) (node (node (node (lf 1188959098322862084) (lf 1008918476045942860) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 1035930176393625658) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 138002266128458) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 130849266401360) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 8412535036313332006936) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497424) (lf 116556689129556) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 135804116066455) (lf 7231862344203410636812) (lf 135804116066455) (lf 135804116066455)) (lf 3211543)) (node (node (lf 48929945346069) (lf 9150539909450900865052) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276699) (lf 1103463281961631756) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 1071938082557263892) (lf 53332287299617) (lf 53332287299617)) (lf 3211591)) (node (node (lf 6375596059) (lf 1117002670831239220) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 134701181108260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098570) (lf 765702100364902436) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771236016156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 98964503085108) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 134701583761450) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407076245678) (lf 8191210143922015158310) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 119855223881735) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 123158725116000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716473473078755344) (lf 666607515399782408) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2056429)) (node (node (lf 12013756563) (lf 8486457120597125791768) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 8412724223781565628506) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 855760900920426508) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 84122707067016) (lf 810742498040643628) (lf 84122707067016) (lf 84122707067016)) (node (lf 11732696719070564040734) (lf 134700106973204) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 57731139264581) (lf 82468741251094) (lf 57731139264581) (lf 57731139264581)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 963869285364187188) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 9150539923744552026166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 138004682096688) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 5906038832) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980976582794) (lf 9329164394) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846771849111306380) (lf 9150566957436944203852) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 6124985642184786214924) (lf 14698569875) (lf 14698569875)) (lf 1040481)) (node (node (lf 117110136348821) (lf 8486529178191163850776) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841239) (lf 123153758896224) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 6272631656766815633428) (lf 15101305051) (lf 15101305051)) (lf 3260721)) (node (node (lf 981886983818403978) (lf 954857686519414828) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 13624713411) (lf 137998776008726) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 738675007189975066) (lf 61029942616103) (lf 61029942616103)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 100064887291958) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 100063075188790) (lf 15369281669) (lf 15369281669)) (node (lf 1495237412451287052) (lf 1130514570432561222) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 130849266335800) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 6641602569237720039448) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 1008922872280514644) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 7231799293808627335180) (lf 52232775720983) (lf 52232775720983)) (lf 3293449)) (node (node (lf 118207768879251) (lf 8412526031313100505116) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405189058262908952) (lf 136347898544234) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 123710025195735) (lf 81369229623316) (lf 123710025195735) (lf 123710025195735)) (lf 3391803)) (node (node (lf 6936696433977169445004) (lf 94565517049900) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182403) (lf 137999044706330) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 738678303577374752) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091))) (node (node (node (lf 10268778629) (lf 981901276328181844) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 1116994970223247418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 138003608223824) (lf 5302214727) (lf 5302214727)) (lf 16577781975)) (node (node (lf 5436219409) (lf 8043618169236979400728) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 8412697199984778100822) (lf 3959857203) (lf 3959857203)) (node (lf 1108003719927611542) (lf 738667311682322444) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326231)) (node (node (lf 31337759301641) (lf 9150548916650155622428) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 1130493675819008012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095008) (lf 8191048005539336503318) (lf 123709958095008) (lf 123709958095008)) (lf 3342663)) (node (node (lf 1318945) (lf 9150539922645040398388) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167501956) (lf 137999849816102) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676941) (lf 765702103586127908) (lf 15906676941) (lf 15906676941)) (lf 109961364463640)))) (node (node (node (node (lf 1597573) (lf 819749699509993516) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 8486340043499488362550) (lf 2617548835) (lf 2617548835)) (node (lf 13490503876) (lf 16844783664) (lf 13490503876) (lf 13490503876)) (node (lf 7584210993) (lf 93464394334250) (lf 7584210993) (lf 7584210993))) (node (node (lf 80999653353768227677749252) (lf 123152819290123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 125357748371556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107619411) (lf 675614716802023432) (lf 6107619411) (lf 6107619411)) (lf 2007261)) (node (node (lf 29139004497941) (lf 8265105198911463276568) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574676) (lf 1035947768177016922) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1558297154224209946) (lf 1071933684510949388) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260711)) (node (node (lf 32437673631771) (lf 819749697698054188) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015844192430) (lf 134700107169812) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603336999258325028) (lf 8191210135125922136086) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 1116991671687872523) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 9150548930943806783542) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 16442327096) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056439) (lf 6980042800) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 8456634375) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 1035940071998275660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531272257522516036) (lf 7010429357724455305228) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3187075)) (node (node (lf 7822230220957885309074) (lf 1035911484695953432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 9150621013826612281444) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 747678905762365460) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 18143888236565) (lf 9150548925446248644652) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 137998776270870) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 7010528444612839030810) (lf 61029808136231) (lf 61029808136231)) (lf 3342697))) (node (node (node (lf 319495) (lf 1116994970222805003) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 1116992771602710582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793800333) (lf 138001997561926) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 1071978764487606328) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 9150359763266782461976) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1026937270790029396) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 6272586616372495335436) (lf 52232641372183) (lf 52232641372183)) (lf 3326221)) (node (node (lf 963853893275631750) (lf 7896026204447548293148) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576050203) (lf 1130496974085505032) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708973774) (lf 1071938082557067284) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522875)) (node (node (lf 8117414155484147122316) (lf 94566456623148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 134700912541728) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 1071944679626768416) (lf 66527500755045) (lf 66527500755045)) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 116557561708628) (lf 110511187435657) (lf 110511187435657)) (node (lf 11141415048) (lf 112163608723532) (lf 11141415048) (lf 11141415048)) (node (lf 7449731143) (lf 138004682096720) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 87970662154376) (lf 963880281621315608) (lf 87970662154376) (lf 87970662154376)) (node (lf 12148170915) (lf 1008923971792142422) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 76969572433932) (lf 66526426882133) (lf 66526426882133)) (lf 3375389)) (node (node (lf 48929945329673) (lf 8486529180390187106332) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107381) (lf 137998104985612) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 738672805482364950) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 10625756950164884652056) (lf 963869284760207412) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12027736550504854511622) (lf 134701315194918) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1957999) (lf 90165859450916) (lf 1957999) (lf 1957999)) (lf 1008889888743620632))))))
set_option maxRecDepth 524288 in
private def p25352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c3c18771092215341fc400b986e0a9c5c481d3175a0414162808b0d26002c6388abf08ba319463f806108e206ac64681ef03521df606686f9086f1fb437141ab8d262afc24285630416107c480400b986e0a9c5c481d3175a041422582c5011e022c3498c7f08de002c7848c8d086e1df436486fb03560a241048928886f022c34a8693086e10cc14483b311ee31941058eac801706a437c86fb0d861b24371877d019a002c2194951837630da417cc4d0d2a0c94195839f05be301a410cef90e111f6e34a8693036f02440db47138d360eaa36dc64b0c7e0194033834701b51456084815c88631bcc3e7871e885b03bc14cc14b00da090637680c18fd61b3a021c20118361a4c34a8043134a27041458821018108ee3f887d68087080460d80430402306c34a89ab13b60a2c41780c18116030411d42018d2a031604980c48087010c060808b0402022c0608695073e0ce4603805f059a08ee7828c3684030b0c16f8c07186e017c78241bb81ee31fa021cbc700ba030402182c305b630dc60d808b1e09010e0218c8d178e03044d68ed50d2a1a4c325863f073e0c94626834700ce09a414c8c1b03762f74083823b04020eb41208c71012a3a72120c431104e0902100c6ef0d861b0437686bf0db6041c045805d040200cc00b822117e201540288279175a2e245b680e50386027a11dc05d029605ec644420180ba1bb437786bf0d861d34360851504b608042168bf10476005a28ac64b061e2af41a9827902ee2db2216c25b040208fc5f8424197ba1a5421883b3085a269c63289af034a12244a98ec901c1080635983548377313402e869b0d2a1a4c3258637012206ec00d810102162eb418f816d04b6052c5f886ed06221afc3a6835280872f1c02e80c1135a1a6c34a86930c9618dc77d85530a2a023428b8bdd012206ec4a8801b005604040858c1b175a08041cf832502a6313418f86ed04b61afc5f8871304420c440218240840302443498695036e030406980df058630dc1008f0317c603a40e88b888d9b1b2c39045158a9e154c2a589ad1daa1a6434a86930c9218fc6388095157e254427d8c1b1376268c4de85830bde1f0c36687db0a2a2f740db82110af1145628a83610d5639f2785c721019a1b2c3744f078d2a1a4c78349518d2a031616d829c818330dc34a8951073e0c9406380c1017a1a6c34982e707561cc439986bf0d861c643b686dd1e16036414e8f09183632342428c7f18e203146038339178e07ac5ee81b7039e07445d68b89089e00f405140c5818e0314786c22304bd3c2e19280c9018e03143498f0b17ba07ac0f78bc7191a0ce42b38c0709a613ac12f8c65002a0fe2785c69301223c2c78485631919254634980d701be0b7c16d8f09180e30dc60d8c8d0446158c06380c1017a1a4c78582e717ba1cc40f186bf17c61c94108828f034e067c4a84f0b8d2a1a4c0db81bb042204445f181e5178d3c2634a869303e607bc5e38bdd1e0f04440dd4f058e6e31fa781c2e7019a3bfe3988ef98fd61b8239bc69301ee0b9c39886bf0dc2033423784711df1080634a869301e60b9c39887370d7e1b24370870d019a3bec64685630ad208040de8eff036e2f72780c695073d3bfe0de81bf03822eb45c48efd809e02c277dc69308fa11e477ccc65157e31c206dc69501b60e7a776c6951387034c1cf49ad8c7e18dc77689c30d1a26b24eccef713c1270e34b86930c8e18fc31b85a70d1a0f6c1e889d9138620b44d88447085e31c277bc6b513b93bd634c86490c6e0f7c2644ef384aa2af2778c6950d263bbe04881ba9ddb3224626868919213bae32c83d90a8a132276ecedd0ea93ba611782310ca53b261c385491d913b9e03e81989dcb05641a34ee3834a071a39fc7ef0e7d3b8632d82fb063d19d633a879e8e931fc43a44edf8cb212a42a3812f09953b763f8873c9db712742604ed982920cc276bc7010f1f1f9c3c74ed5939a1acc34889ca9da71a8c2be4ed18f421e943ae479d8fe21e723cfc6550d191e66108857c8f2b1e6428d86cd0f3d1e2e3c587f10f293b3e18a8ecd8e021d063f387409d9700ac01685929d93083405481dc9d8f05242704e8d8c8e18e47464ec585b60a5a761c2d905353b062a285f707ca118275fc01b005a0fba75ec3751d5e024c11382db05350ace11382b3052d3aee27584e302353ae629f821a9d6f150410d4eb58636043409d4abf812a120c1de8448957b196c1c1831c95770624084813a95732ae455d85dd0bc62b0255dcac50bbe2afa55ccabd1576178455c4eb385d63ac638c87eb0e610de634a838106f13abe34a83789d5b1224275855e8ec31fac3b04eab870a1aa2754c0d504353a9e03484150cee104a752c06301fa063c0424ea38ee63a863e786f284570dfc17e831c81bb036406e8030845308a411586529d3f01a424184129d3b12142244e9b891a038274cc54108cd3a5e320864d09e93a56084813c9d27150423546918caa1a4253ac69514e93a461fc84910eda13e63f5878289e713e432184f29d1f15241c586a89d1b0e1c2a486a89d170b7414e4e89845a0a5a743c42f0be51ea63f787a89d0b15043544e838ca2190c13883469d0310bc2904e7f8b9a39d273ec5830c6539ee08c81b49cf339e456b84ff15fd39e62818509159939de25684af006139d611682d904ed) (q (ReplayFast.packedGroup 6 0xa945bb827916b61bc423a8b848ddb2dcc02e82d101161bb45c249a58d260a9c471846d08ea12044d280e10432158c63b49a59062209c3038824932b0b440458b7d183e2edc02e8c2b01d611d406689950dc62d8c36182790e4e2f9c61a82a90442186c14889d11337181c4ef499580ba00d407281770375238e04582a701d2238a486c023020a08040058c0916f22434074808705960b7c34a8995073e302c1928339176a238c37882ab16be09e45f2490d804604141008b7918120b7c00586990d2e1a54349839f0672302c3898bb512be07cc3ed81cf182a08241088b910ac605b460884850c42119c607844f1219265623a8c108ee7041c02146f180ba03bc0bb80cd0dc21b9435f86c70d9e1bc439cc06d0006052a376c0f708ea1bb2399c2ed0199027e04f82e70dba1bce3f687328087010c066442d8fc21bc206dc6f100e31f8437240438dce3a840a5402385be010c06d808f0046019c005869b0d2a0e7c07083ab067226b421682a300e11bb6066862105db1ba417686c98d961ce2038c46d0d2a1a4c03880bd018e257c4d182e70e621afc3e586c90912121437681eb177e2ef431085eb14e6069c59146ed97ae2f545e986210bd6182c2da8bda8d931b245ec81f3175d1b260f581ef178501c623683250d2626545e78c09176e041c0388abf0912309c6158c310bd6145c591861b186901c602e8c1f184609e45b18c3502ee16d40a586ed0de61afc36486cf0ee601c44cbc00707f52656377846d11c609e421d48e385961a4c1738f030e62002402e80610d7e2ed45dd8725157e0a442f58bbc8ddf02240458bcc887703dc0778b66885b0894028808f0d361a5c32586490c8e18dc05a882f063e046c12d80dd07aa169a06dc2df011e008c033800b0d361a5c34a864b0c6e0ae406d839f064a0ce418e8043075603844d6882f085a10ec47189950622302c5dc8c1f17a20b443774995972a2e2c5c682cb0ddf07ac37748e39336265c138860713291bbe044846d00ba041c78180f717421bbc620443b9792238c21d442d885a238c4af82a513472f3c0f58bb692bf2f340f58bb491c72ec40f58bc8885b1a6c34b82b9075620bc3258637063a238c2168bc90877022421d48e3979e2f9c5db8c1f172a041c377482f811e074c77e46ef80ba0c440b6835302961bec3a6442d811e0a945e68bb51816017408386ef016200cc0278047172210b45af46ef83a608245c8831102da238c472860311d110ee236869b0d2e0ae4047864b0c922f9c5d88bc917ca2fa402e8107105e02d4058844b03a6046c5c780dd02da0eb421d814b17d61bbc2f586c30ef610d2417c05d0066013c0238b8f16ba10b60b6842c8df71fac37641bb80da033477c86ce83571f3c37d40db85be1a54134839e80471a540d5400b8d361a5c34a800b105e023c06d802305be0ae40d5c22d0541008e06d8bf1180e087c02f800b05461a6c34b8695004602f40638c3705720b6c4d1839e804730dc06d8c07105e023c00582a30d361a5c34a82b905b60a840158ef117ba022401181bb0e6d008e34a82db105e023c1508023035611b40704737858e017c78140db905e002c61b82b518360b1404582a30d2a036c0de87db17ba1cdc16f839f06722f1c02e81eb1e09030606087188e6f20bc00582b51836301c02f80db037a1f6c5ee8c37058a022c15186950d26324463f86250e6e06840cf8a6892a307ac0a546db85be0d1a06dc82f12a22f8c4d68bdd01b60c940058c3712be2db4077805b056a306c162808b011e06ac151839d0db6269407086bf08da1c647818f0d03d6301c19c8bc6935b07443ed49a581de269206dc82f001630dc4af8b6d01de016c4a88be3056a306c16282a30d2a036c1cf82df189a301c11182e70e621cd435f86c70e321b4c12f832b178e26b40ae8109175a00dc0be806c935b016c0b3818900da00dc5d6495f92a22f8c417800b186e0ad460d82c50116023c15186950d26192431f8c4d04f2301c11189af073e037c4d6818d0412085c5e38c890ac60cac64684f509ae257a4d6cc91137a1c6435f8731135926f602f806304be098419585b9178e3194783816309d62f746468c7f03de1cda4d7c82f001630dc13c8c07056a306c111805f058a0c9412f87190d7e1cc4417800b186e0ad460d82c5054626b60dd82e693571c644d3c6bf134b1cc417349a3864a0b9c758825e92a71fac38c495183ee1c4a480c7ed0df120be00581058d361a5c34a82bd0582024c16d81048357002c34d86970d2a033c0698043057a0b04082c2270541010e34d80fb0755002e1008c1b00861c4c61b82a7171203ec1008c1b0e2630dc02182a71712023c1528bf100a2313405881d3175a07445ee8105037a002a082c1811911002e021820118361c4c61b82a71712023c1528bf100a202c40e98bad016a0b14045810512a2002c5e3805d03d620bc0a586ef0de21b0c36386f90dca06a406681ab18e211bc63f400b92a2010c1008c1b0e2630dc1538b89011e0a945f88051016202d422582c50116002c0d58c710a2e323463f890109a6254c2758c6492a711bc1d9806107f21db435f87830926189464849018d2608442b041ab88961a4c55f845d18ca315463f806108e20ebc0d58c8d090a158c2b3856909a63a4247bc7eb0ed906ae238806103de033437086e50d7e) (ReplayFast.packedGroup 6 0x88c2f582cb0d361a5c34982910e4a1afc39882e90c0a276c5928a750572094428c836104722d042ce863304761e9a176c00b035217ac34982b58a2e1ab459241a98dda1bbc05d800b12160b2c011869317e62f3402f85bf181a2afc1008433181e305423d81ef0a2e033437086bf0e620bbc3028601164902ee376800b12160b2c011869301762afc10082b505da2fcc60a8bcd181e1204046843300be080460a81ef1e06080460a851703de023402f81a9019a10ce07b8c1083530a8c046805f0d2a1b8c37286c30d8e1be43bd871d04c609841928013002a3bb41cf81a90866035c0de844b013a02dc5bc42ed8d2a0b9604982db053a0a84122827c856b02ec10086ed0016242c165802305ca0ad42f5843b17960bb4601443b8116017c1118a6905221c6c3f6872685db002c011890b01760b9415a85eb0d26191c31f85170ba62c7a15ac08b04021a4c55f86ed17aa2fec63581ef09020ad439b42e5811608043498abf0dda0b2c17686210c3a0b9421d8bd517f631ac0f7805f14d21204785407180e21c7221dc6930bd631dc304805f08762232304c47b18ee022c30486c70e3a29a460246098dca03340f78bd685db080437682cb05da11ec2f5860b0f9a1b1c38e860918061b2e02f8a688c131a4c4578b2314d210ee28b8bca85db022c1008693157e1bb41658bd517f631ac02f8a69090207bc38e86c70dca033415ac0f718d10806244890c81771bb4005890b0046191c31f85db040202ec15a82cb0d26188453682e505122c7c0458b5d17fa316c5eb8a6908fe1b2c38e42b58d2a27445a440bb8402008c5ae863f0c8e176c376800b12160b2c05d8bcb14d21c6435f873117ae03dc3108b628177080415a82ed011602ec0118b5d0c7e191c2ed800b12161db44cb89af011e1bb416586950d262ddc5a48b2114de2d3c0538b5b015e182421d844501be29ca4cbc08b0d2a1a4c6348b6d17f603dc31087371642069c537476d8bd6187c5a442b5804618fc32385db056a002a176c90b16ea080401186ed12160bb400542b5939e2754301899a8403008c5ae800b12160b2c10082b517e630345af847f01de265c3b68b78932f08044cb42b58d2a024c16d829d056a0412100c0bb00ca1a6c34a820101260b6c14e82a1020a007407c8085031a0eaa538c08f008e02c2536c69514e2180c5364b778d2a1a4c5908a6f034a261a5adc0650d361a645ad8085031a062c0ed4b5b8d361a64023804903bd080600580bb004618fc32385db121630443108aa28177008c5ae863f0c8e176c376800b12160b2c34a86930176041410086ef16ee2de45f98c0d01d211fc3b68b5f010630443108b2114de24fc5ad8a728edb00d4324806f04c21b3c00a86bf0eda0fea5bbc6ed0176008c005890b05da2dd607b80e9170902ee01186ed1216002c05d899708760bb25b6c47b08fe315a365c6c7034e2692324c7190e421afc36586cf0eea19224cbc023056a2d7431f86470bb61bb400589971215269637280cc856b023c34a82db053a0ad413d499788760b2c34a86930dde2f346068c1116be11fc3108b2114de069c3b8c0cd0dc21b9435f86c70d9e1dc4324c99700dd02ee04780230c7e191c2ed86ed0016242c07c808301760bb432489a496cf1f843b84b5b85b618fc31b868f169a302c1a7839d14a129ce3768695073e0c9417787310d7e1b8438c80cd04c62d6a4d2c08f0d2a18fc31b868d169a09f44d282db056a0a724d2cc1918261a24605464996ba019416586950c9218fc3108c5b182211fc16d8a73054213c4015815e85db022c5ae863f0c8e176c16589a505da29a438c871d0d7e1b1c39886e516c6188462d8bd718ee11fc0f780cc96c71a545a48a6f05120baa176c08b05961a545fe8bcb180611d431081ef169229bc066828905d92d7602f806117f1269604582cb0d2a1a4c4d284750c422d245908a6f05120bac39886bf0dc21c640668a6916b7069c5e549a58d262ff462d8a6908fe2d6a05dc0f9011e008c31f86470bb6002c48582cb0d2602ec05f80f7134a29cc5fe8c5b14d22d6e39086cb0eea0fec1ff83b309a631a4242856694e7019434a8c1117fa316c16d839f01c20c94242826318d21c841d989d78d961dd41fd49a581ee02ec04782cb0d2a29cc4d289d718222ff416d8261043a0a824d2c08f0d2a269460a4a7381760b2c5398c0314d21c646228c8319161afc344861d0f6a179a539c0bb0596192431f863713ae29a45fc8c050d1e30042788bf70d1213545864a69844609824ebc0f7017e02ec38c87210d7e1b2c3da877513ae30ec62f8c630d1218742f349d787fe135463a49d1851229ba4dec3b309be1002486c6931219269616d829d056a09f24d1c2110ac5243627585669217008c5fa800b0c7e18dc60f890b0d1e30d42db8c2f0d122d445a586031699242e323863f0ba51bb60488f068047002c34d86990d2e1a5434982df0046041448686ed073e0ce413883ab134a2df460f8bb7134607cc3ed81cf186208241088b950ac605b46158485184e119c2f5844f121526964d282a7133626be310861d18f5266e4e8899b13ad269634d83ab16fe2dcc0f58b750fb6073c1048b71170a05b44cac621127e252430389428ddb002c48682d10116008c082820105be019c34a8713073e0c9419c8271132a26945bf8b730dda))) (q (ReplayFast.packedGroup 6 0x1a32536c2a70a311c9e2fb83db08c11bce379872694d317ec2304a598d7a080a20dc06908351d8e2b18565096214ca390c7a30ec50a66077817705311bf637e872094af1a9c1d14a5586560a623bfc7650efd26ae78682891355293e01683f49483103427b47ef81263a2a066c0cd0c421fba512c2ab143f03a4781426180be0982373c6e70199285e35c8b289403188424949db91ee1b3a4ebc9010edd275626985668f671e343d94439876610e2038c071019927461668f0c888b025422246e180b6033437087eb0d9e01bc00287cc81b7033406d814c939f0b8c30a49c186720e7a4d7c6930893025422449ad80b6001c03749a78ad212524d1c48d05c218524cdc32d0531265e16e861492bf00d405149298c420bba486c1a90e511dc607784770ee1242e237805b07660fea478c05b07f51b4e36987e111c71cd417748af819a1b843f5878309251bae37580cc8fb3033437087eb0fb1223602d8171029910e62f58438905f15b427c477180b61dc238cc1710e31208637080cc8fdf3bfc17747d98d9e01ba3e6cf0b04c11e363f787d90c651dde02d87768ef706a439a407380b601ca3bbc03900d91ce62b684948533016c39c87a30e42097c009800505311ce602d86d70dea1ce2038c07104c51db60668821040510de00b80cd086e1b02395c7a30e551d5e3b287768dfb1e8c37e46e38dc6033227cc0cd092a13e437046ef81261bba100c20103f91d563598b44851f0d7c14747378a9a2cc2392c08b051d1bbe34a86ee8e3b1fbc3ab471980b603b40f281fd029610b438546df8f121d9436f4713842e15f237cc6b3142d1bbe11682d905411ab63568b568dd31ba406646ed8fde1e32372c2f706291b7617b836486c30d8431b46c78d722d52361c2f706251afe31b86950b7a0e7a356c6bb166d18de34d83a28c1316ec1d545bd85c602ea2ddc0fb105d155607e87128867123430a436186c202ec171843309161852219c6470c7e175c308436181760b8c34a839f04e21842172c0f914e10ad63f0871c84031c2c0d4c7e10da5069e02e80cd01b6054a05dc2010046069c5fd800b121602ec3498abf17f211fc5d9805d056a0b2c38981a901be0b6c2198bf301160b92100c2010176002c48582cb00461a4c32586470c7e017c1a381a901ae037c16d8361157e11242ed802d075a3bc42aa8bbb176a11fc2df8a6913ae1c822aac6ef0d262afc02f82cb0aaa302c61d8bd1044611fc2df81eb04c21c7436386e5188203dc06645558d262afc1958555181a16fc52a860314a1155602f82cb0d2a3c3438c86bf0e62155407b86090b7e295450f860305120ba21b0c023017618fc3258347034e002c4858bbd187a0cac1b0455585961a5417382ef0512180c51243618c8e18fc2e985bd18dd08ee3f88754840302ec011823b06c208045da43618476069c05d802300161a4c323863f06c22afc2ed855504022fca2aac693157e192c31f83471e020b6c6068c0b0b7e0cac52743618402303a11dc1a70176002c48582cb0046192c31f808b068e1c4c77681a901ae08ec5de8bfb187a0174111832b1e1a1c6c361872705220a8c15282a717d62e04417805101622e7410486ac8477008c05d863f034e002c48586930c8e2afc2ed863f0c960d1c2dd855506c208ec1958c488c131a4c55f8c5a8aab1a4c5fd8c05157e18745fc85b51691146614889a70e4910ee39386f305d50d86323863f0ba62f1411dc61d0b6e2d220d3c519001611ec05d890b00461a4c325863f068e1c4c77681a901ae037c16d8361176a2ee42f581a711c62dcc4d68baf04760a8c1528bb100a202c410885631786145c2aa8a40847717ac04682cb047610ea2aac69b0d26192c31b820903a624a418f834b1401069e00580bb00461c4c0d482db06c22ed42f580df12161a4c0d387db135a08440828b730ac60a9c5e189db0aaa27020d3c0bd001602ec01181a905b60d845da85eb0a3211ec046890b05962ebc0d38bbe86c3008c05d871303520b6c06f863f0c960d1c28c890b001618240f581f306c20cac36e895f0bd62f5c3108a568dbb1a4c77887db021608441048563182a2e942f586ad82da23c21b0c69317a20d846224609804602ec38981a905b6002c23d890b0c12302c4718b7f135a2f440058023017606a416d8c0b0bd6146423d808d12160b2c62080f7034f18840d34609804602ec0d482db0c7e192c1a385190016242c19586088d1f012475246098c8e18fc2e985bb0bd630642dec61d0b6e29422ddca5914ae18145274519801602ec48580230c7e18dc1008bf30bd62fdc602868f0c3a1a145a944338d2607ac0f98bcb18060d864d187da85cb033437086bf0e623014149c61d05dd080616d81a98d2a192c31f8347073d02ee011869505ca02ec01181a904020a4c5fd42ed8fda1b72149c02300161a4c55f82ec8403002c05d81a90d2616dc1008abf18dd080600585bf0b6e318a0d3c22300be1a4c59181a70d7e1cc417741a98dda02ec011800b03522f2c2db8bda8353002c0d480bb00460a4c10042b581ee2ff2100c5eb0d260ad4601820105db2fe42da8c048527002c0d485eb08f61bb437780bb12160b2c02f82230b7e0bb41b08433034e1afc398861f05dd069e3708725019a069c14944338d262c943028b2286c303dc62d820118ed08ee2db85bb0b7a) (q (ReplayFast.packedGroup 6 0x35342f58d409d4b33240bc8cae9d3f03ec6634e9d88e22fac1ff443b8bd610ea74dc5cd04ed3a4604982db01c1040e081810719613a3608b8eee81b7017406d4e8b854e088c3924e8980b200c273fc58f0cf2194a73ec0d501a6185273dc2c505ce1bcc3924e75858a088415282909c5b11fc2da83fa8f87120c3e14c9186e22d02646c2890c0638b21b9c39906060dca645c217191314fc2be4c838b02167263fc5430aed31ee29f84c898ef12c42974145821606ca09fc145003604fa63ac4ab1dd522b625584c88f870ef420a47ab8b361eac3e148a9915a1a444544c718c5e167a1fbc58d049616a21f6c3ed003e0fda637c747062531ae0fb857698d3155c2ba4c658a7212ac2654c6385fa3aba62fc6ed0f52166c31684be98b712ac2674c578cf613ea62ac67b0689313625484cc98930f7c2684c45870609541914c418952132a61ec3830d5130ee1c1831e986f0f942d64c359dba1b92618c67b02b20d12617c6030be530ae10883a4984f020c2144c238cf6056427a4c1f8b1a00c260dc58d0b1600c260cc3810d51083e10780e0982b04bc2654c13824e072a608c72f0561303e17b8368981b02340458c0c915b1acc4564c0d8b0617d2605c49d0a41302616d8371073d301e02f877516ce1b344d2800f04c13016046847b0f491ece04780fb01c117063d985c09807014c0594c0187f62fae4ed806e8a5312242718beb0a52083c2af4bfd80ba137c3ee8ea302a52fee164839097f300ec5fbc0ef00dd2fd62a181e097e7011c0594bf1822207622aec55d096214b25f5c52916412fa6194814a8403079c1004be7896214dc2ab852c97cb066c0ae4be38216073c0d94bad876a13ac5d64bdd8d12179a21dc2a5044210ea5ecc02d021a043c20d85c98b8617243294bd78b26194a5eac5470d510f061e083bf0ca52f4e060826097a305042a381dc979f12a42644bcd864a05725e5c2fb06392f26244841a978f1b643c48494978b01940704bc3827a0514086831c977f12a47754bbd875e0fe25ddc10902c92ee61958950976f098400a83fa976b12345c6433d867a0cdc3294bb3858e16dc30e860a97630b8c74d4baf8862098a5d6c48908252e9617b83629743114c0504b9d8a8a132a5cac02f07e12e4616385b70c3a3acc1304b8f89be054a5c6c2e30c2d2e2e31282ee97131b241774b85876a106a536c2c5011629b25c0c32506b60e7a5bfc5b108352df62a286a896f308a412d4b77835201ba5bac6c50e792dce06f839e96db0b8c15dc48b01c10ade15d86a5056d2d8e0878eea88770b1421d829096bf00ac089831f04b52d761ed85f71d1a169a512c2e301c126f61da83f28a33022c152851893571b5c36482e692bf0904036490d921a01ba28cc2210a310eee1dd83b90ca523c616282e6911b1d2439e4821858e1fc6074803f0556027a1a4c729056a27421a0c3410c8a0d223f6c68906ad1fae02f89aa8a330b1428c409f810e027a3f3c08714491f3602f87cc80e3017c0384771811a1dc2324c0610c910a3e045828e8fc303c4248473988e61ce23efc2c905dd10e604684388fbb11e44de45498a923ada3eac5471d711f4e34a8ebc8fa3079444647cf88e223c23e5c08712bd01be02d806e80db016c036425f80be097a051c08701450a460458290835b02240d643fd80c20ff21fdc06107f510d6046843487f301841fc440180c210021ffc06107fd099602f826484c7017c131415380ba054a0a6c05d0299053e02e814e82a301740a8414b80ba052a050c08701411a3632a868c8e971f9c3a547ab8fce1eaa00bc7e1002d1ee63f087b88e9f1f843a747178fc21c5a3d2c7eb10411de63f587ca8ecf1fac3bc475f8ece1d7a3a3c7670e8d1cbe3b3872e8e0f1d9c38347a18f4a1e823c8c7a50f211c163d287048f8b1f543e247818faa1e023d6c7d50f591b163f886c48f831fc43e047658eca1f4a3dfc7650f7d1e263b287888f471e8c3e847bd8f461ef23a9c7a30ea51e6e3e7879a8ea31f3c3a8470d8f9e1c32360c7ed0d811dae3f6876a8e2b1fb438a46338fbe18ca3ebc7dd0c651b163eb8632802f1b1400b46c18d82005a100c0ed00b608025adc35f03da0b3c1c849d180be27424a8c10700ba25425a4c0931d852d060498ec4966f015475a42b381260aca220c095088102e604780b8816b023c05a45a98cae16a2190c65b06412c960338e7e888702542214447812a111a13bc06704ed0a8604982a0852f024c14b429b81260a6a14ec09305392c8e0498e88853f024c14f43758d2a0dd2265c659099514be349852e8a631a4c29845338d2614ca296c6930a591056034841482c701940b1416580ca0592042c063010902ce04780b28163023c05840b7811e02da0b0c06502c1057e032815e8b4f195c2d345af8cae16ba2d5c6570b5516b632b85ac89a3196426844cd8cb21332264c6590991133e32c84ce863f196c18f43238cb60c8a18ec65b06390dee34a837a86ef1a541bb43738d2a0dca590c0911cf506d604881b4836702440d941b9812206e229ac6930a69105e0348416883301a420c441380d2104a58fc6710f3d08ae32d822a94eb0ef474f451580ce39d2100c20100d9062603281890a2929ce084815d80ca0572396c7d50e5929c62fb86a883b301940c6815c83af076435381d694df17ec15c468d8ce6) (ReplayFast.packedGroup 6 0x1842420c1dd03b6013c05a48318b12169a413c67b09e11eae2c187ab0bdd0f461e883e3006120960e68ed70985207e00d8a4e903b014c05c48138b06167463787b09017023c0498807849a0ada3ffcbd300dd19c60418284846b08d4348886310c1157e7148d13054e38e211ac8070abe08d442687ff0f3e209c01e80d901ae19c44128619073e20c4303838f1b42391c1958e188fff2134402803d01ae024c3ff881305120e7c40e838f10811ffe426868d007a036406b80910ffe144c0d2839f0ace207c40582891106154c45b480b812602446de8db9064e36fa3ffc7ff10960a2404a80911016223a3ffc8490a6e025404887fe9097213401e80d701260e7c420ce0d1b060cac7114235900e08d406c80d7012620b445e839f118e185443c88b490232104093881a8abf08d4451868d0abe220435b88888abf157c408854b10960254048853d0a61213e4278cdb089a335a427c44f08a23692408c55f100e0e1c269884d007a036406b839f0aca0e941048810909b035c0138b1f04ed20460498091103e21341c7835f100605246c4455f89a6201c01e80d901ae009c04888110abe1e7c3388277073e212c40f884d071e21240d2881c909b390c6cf832b1c2d212e425888b0aa22262425c54d0aa6229240fcdcf1aee0cac6dd481189a61e7c06c80950122190c2b28534900f201c42786b710ad201e11a885510221a344028807103e215c0d2851301b2024c048884b0ace154c6e1828910a1204604a8091109a202e29b87ff8a660cc6321879e846b216c4058ce70d7608d43ff83310d721fd4408482399c20aa46da42359016339c35d87ff10460cc4359887f114a1acc06b8095004a0064048889b17ce14c42998889073e152c24c878b1006085c1d28383028608d244dc6b91023024c048889111620694408487f8d6621fa43cc38f191921be10b83aa90671acc4524811851236f43428dc48fff0e1c402884f102220cc3ff44bf8fae1e4425f47ff900a21e43ff850d109e0d3c44e80930512389a41cc7910fad20464028387012a023c04980910cb21fd42a3888b03ba077c10481370ffe0d3c408889d051238942178a7110dd204641c80190126009c44d825b047a20446f741c19a62349c0e08cbc99cf1acc4184ce58f5a1d0a671c2f5023e0c52652c2f5062920161c3808f01222012520c6771481218e3598862994714fc6204bd1871a0e9a44ac095011e119a43bc5830b3908d641a828901ae0e7c43b8234906b024c65288350382070c6974835994a023c0498cb9037e339a405c0d7073e18da402c543042207723fcc583051217c228dc42f0a351fd604a80910a7203923f9c7f3100a1fd409387f8900b048408f88348fe71fcc4028123101521663378ed89013126c28084c08f1719bc0a48501024213843c584c08f3713043a5c3150a231d1c3c94125811e009400c809117a2075a072c4ab0a6500f606b880910b20494672839f004a0594346881b0e9622547878091004a05740b3816509a608d469481d91ba6328c047809119c6039401e806d0daa1d443cd8359024e144244ac02502ca02540d2889517ce228e45186b7118d1d2e04780910e96372c0c48de099cb20240128165024a339268bc28906d217c4675c7c50eb533963468855071e231a652c08f0126024466f8dad038a349243bc851071e22da424c899071e2132092c1251047035c407c39f14ad1d2e04780911e0108d60478091104608d2092c02502ca3c2442c880901ae3c4c092880f073e00940b28f09109a31040ae8f11011e1d2c411821710ee35840e18d1690473c1469981c319d51d2e04780911ba634a46718877038a085c6d84125804a0574389812486631acc40e42359e0e36c2092c02502ca3c4c6208859101205740b3808f01220cc40ec8f0d034a1d2c4248f03046a34ac6728ca5024e0494072835300da1d4c36b474b804a05946208f0d034a1aec3a58383064636cc3438091012636f40478ce107060c8c1268823054e37226d9c09301223704126882310230a2444e4331804a05947898c4110b2202419888071e0606944084331828e0cc2408c08f012236cc695433186620e341d4474b8122204443c8839034a049c1a68d268663198c17c86bb102206941b287590e960cc41a6883907060eaa61ec65b187936ce6d981c519c93c4e06b839f1e1d3c461c788989e1f06241d44f0d8d762042784c095012212c4299487790ee14244454f0390921424427485b8d66215a42cc387004a0574419c2090755202601281651e0620cc40488590312023c048885b03ba150c784485b90660e1c4044859804a05744198809011e024410481d69067035c1cf8832908f1a9c1d54833908e00940b2868d10c221641a6883307060e8a42cc3a9004a05940ae868d10c2023c04882170312216c11a850910b23c2e2548a5709953c2635d885a9e0f34a40e28ce29e0b06fc0e08cbe9e071a344304f019b96341c0e18d4e9bc3341c0e08de0846b35646e681c31a2108ce11982350ca53bfe04582c50dd13bf62df83fe9df7041c06d4ef98886112429d8c769de3023423c87a49dab0dc40d94ec98a82116c3544ec5844e0a5a761cd13007a3572025c04b01093af62f18aa2953717842ef8a9a9d731ae475bc6b3155d3ad6359891c9d67160c2cf4ead889e11346604d499a92)))) (q (q (ReplayFast.packedGroup 6 0x23fa7b1c9030a0e2a2a7b0c309061600c20efc091011e077a7afc2570b5523d61a888f48ee701743b94f43825e3d0a7aec67904e216242e948318bee20c26dac2e50845356e1b983991b691e5e39f879695ef047c6ad454f8a9e2bda456c53911593d6e1f284c89eb314fc2ba4b3f8b0a2cfa7abcb190d6e2caa7aac6790b22194a7a9c5530a9e2c027a8ceaf06ea0b6c14d4f158a8e3c52477c34d06a223ba7a7c55315f93d36359895c9e97015c1f84f498b1a09242d44f47878e132279ccf391d653d1629c84ab00b201542674f43841207825f0c6bb166128165f08a0498bf0f2462f4f2584e23c9259ac083084d1ab635686b316693d0609088e89e7f18d431c85d08e971d2c2624f1f824e3c8475947af9e3e1eba79ec6a50755307e2d785a907d2307a79dc2f506253ce667283189e6f19e41a34f358962209a4bdc97d12f536d65a48db49e671d2c6d94f318cee10342784f2f80a202e2796c2170aed3cae17a834d0625115e04e845697c31aec5f0497d8d7625f2794cb470d6e2cba793c37d06060e641ba4f258cf236d2446c05101650cbe197888d19493c863d787b10e8e1e4479083169e47094415c4f218c62130a78fc79109892b6656c86b70d762bd278ec3c50b252cd635b8b3492f7264435b897a940b287435b8a049e371cfc6ad4f19850a2fcc1604f178cee174268dc3bd0906110a682cd1b1a0a189468f4c198d2a306277dc0d301aa3bea2edc6770bb53c5604a8e770992132c1db812b006120ee04a8031027620ea57bc55115ed3c4e1a68a4a9e0f042c09d46bd8d7a31fc7834f119e1e1ad43598af09e1f2bcc35c8af49e1b1a44784c6bd1e0f3c1435a86b316713c1635e8b3b0d722cf235ec6b70d7a1aec5ac4f038a8215d2780c4b300613bfe33b84f09dbb3b745d24efd8f221eba77dc2a1005e1122418c3db10613b661a28ecf822206d275ec2390b591bb63f2873f0dda0c5431884c09d3b1ad450e4aed84a216ba572cae515d93a6e6af86211aad2b963028ae49547180c3038aa29c8f180c3038ae691ab049c09188d49503140c5404e4380620c2c712c4b50ca5315e25a815b18ad22be07b88ae977718d43544aeb97760662554c60115d520e617b8838954b2a945544d5b869a32926a7cd4f1abe1ac46ad46c78d8e1ad43598b528d8f1b1c5ab4e238d661ae450d4e19943a1ad450c4e179b9e383635a86b91439378611682d90541374e359898e9b9f286c3598a189b97006c0d94adb8a1213f454749118a06244256ccad90d662b6a4bec6b312f92f863598a0697bf2f7c2b5856f17c12f460fb8bd09b931acc4744bdf97be15b46404dc58a1227ba00bc087002d2d7e0848b5e813f03a404f492981ee24a26e1c0f11d392ff60f98bfc97b3122c5ec4299858e0a62697c0371a5d22060f78880909719644254dc188fe3bf26dfc5df1d792e860758ba08f17126c3c54be983e22fa2147c2cf051d1ce607a87389b7b03cc3ef443988ee10e23eec0610fb936e61708e9a85670b6c1594b2385b22c8a44fc05104b5214e2228443095620ee1db84ce902b16fc32441c9907636e40e4480185ba0382369c6d300dd07263518dbd117602240438dbf113e15f40fb86750422085c429881510020bd41a581c9023e3b3a6dfc6b7118136f635988c09b7708f41584c7f842231fa6dcc6b90d6a1a444624c11981a08f460887c89b6b0c0c1a14db382462022421c3c718f520ee421883a8be70234045861f0be5210e35a88429b6303bc3244bbb82c62eec0cd4613890e0b74309464994aa1922431c22310c536b602a81429b4b0f247594da18a7e132a6cfc66b0cc2199c5a84c95830232526c4caa5154e18045554aa58c0a180c5504a9b8bba178c5524a99953a2a6c54c4431886205425f9c0f917e5360e255852e9aef164401848f591ea23a41a6894a9a670e7c1be8eae969308b45a44d3185a60c9c0384d2f82fa01b2308c22504ed183e30780df0c2113e631284f8993332640bb8d229a531404282850715b1222e2df888a9a4f151426741d183a202ca1b5c52b03690ace1b582b28e4b1c943958efe88cf14ec2334d258a8e3102673c64d099d335e2dc82c701e6301c2008011002a227227dc6510c8a13ea3e5c44b0f95323611187cc8d9708f418c8ce50b410b3616686ca98df0e141604c018b1216a25fdc64d0c8213da2ecc2d3133517562ec86410ba92f4e2a28c4096ef087c44e4b1f83d63bea538c23d0b41295600a80051801293e2c0859a93e70e141d549c18bf21aa23bdc77b05d50996132843102a50e9e1be83a692d7048c37287450f2220224abc5110dc9233e0348067116f16242eb48a583ce2fea451c67b0781227616387cc913705dc52a46498c92098244cc2a105360c0c447c38106e9222e16a82609113050409d85470991220e5bb87848e53011c07c80848883037420a42d185be2702148c3b70881005e01f82d104420aa400b87290521220628b81ac90ff07ac083815290f301740f986e890c70b34132485b822a139c0b248578f821cf21b9c37d06e5165e39e87470d8a1fa42cb868a90ab215442b88cf024625aa42bc11f024e245242ac8e112ae04844f9485180ca057c01280e0904b0274412484d8d2a0df4354484b8952212633d86528f37160c2cd462b8cf613d2314c6290c561e6a005c00b05c6) (q (ReplayFast.packedGroup 6 0x416e35986b9131d07761c381dc8523121414845778a7e15da478c2a711e141661d9847707f5415e4a586b5128d415604e88dea09f006c827436585f20d92829c6c91b79414619c83a899bf022c0448cde819b0b2c0664e7b84420a9473d504f805a0fc20b4c169209b05cc65e504b858a0bba824c53f03ee15f2823c11102bd41160248140a087120c1de841aa083301c1fd903f802200543e6503d878a14cc29785ab20770edc7b95039870a0e8a81bc72904f540d60848160a06715642ba4fc986fa3f241d15031824e3292817c159033140b609983228ef703bc3bd806ea0570bd41a68f32a0530824813c387075540962378492a047016412d5021883a09fa80fc0831ee1407612a858920370c7435285a8a033163c20785d6878b19342978533078a3dca4dac9b511ba142446c4fbb9372271428588de936b143c28689b4936726cc7dd50179cee132280ac6a70995404e1c18bcaa0230e0c807c255179525ee348897aa01b12d427b4ed180b233ea28eced10a39402e2df85b71c9936c61638db0940303dc50047d980b61f62804c32b13a1401e23884d91779401604982d901c1400e23b83b307f140061d086a8971f07cc5c74d838a72360a766cecd038d3ffe17b86c49ffb14e42964ffb81660b027fcc5f919ce16b244cc2dd04662262494c2cb12510a6619582989fef15042be4c158a8e305264fc5f915d930de2fb8c3698ef14dc63b43f78bf20fda3f5c37f193d010e02e804288cb0a2c3f5446388ca1a8c2314ff585921ba436487de963f022458f4ff38bf230627f8c389049a0c727f7c26f0ba53fae2d38f4907a13f1e09386e49f83015c1f74fbd9dc63d7e76686e49daf127409084c11dae3b8a702c0831b3305640cb48cf860e0c1433c88cf0b123e1c1e88f5f120505ae64c8d59195205ac6cc40a7814e0b02410ce371c0a34444108e1088d3023c04a84689ef3056c5fd4f6782b613dc7ec84f49ecb240c712415582aa0d1a2aec0f9016914f629e855c90d316bc2d4858b07dd1fde434850f0fed3d4e7e086b31f8d199632e86648b97172c3294bf5870e08445fa455d8aba038270fc6790bad387625584af1ddd2c6602b814095f33d4c57c8b189b3f19ec7bc4b0f9b3e2c3a156c289055931de2ab8c769bff3d944e2485790ae17c26fdc7471beb1fa43454df187ae12b42674def8122024c7574cf199e237ec1538df099f338746f782ab19f134067138e37054e344267dc0951fd533d667a8e1f1a020aa46ff4cf599ea0a941558cfa99eb33d41538df4909312c44244e339f7a3d9a298c7630a61380e14483629a0f38cc68382ab1c052e860208ba0993f0bf418f4c99993205f40b68c9e9fdb04440ae4feb876e00c2223c4470b160edc2d64fe9829a00343d24fe785c60e7a7f2c2db05413f8e0af83468ccb367c3324fd989121052516cfd913c128a67b98532944f289c514850914593f8633c89030ca53d8e1da8a8291ff23fc7b14fdf868e04543294fdd92060d0a7edce371c0a0a947134fd996ae0a2453d4e258cf638927ebc5a90c9e0c72541c2ff060200c2481c305060e00c247ec90311fa143c54149038a1a14244814af98aa22be24f6c9ed150d3f5633d84b5060e194a7e9c5471cee00c409584ca952f2ac454b8a889fa305641a04fcf8ca20d0a54bc509152d3f36086810f0ca519a632e86689f970c1c1a14207840e0382587c65f161d3f261cd80e09f8f2a24548850112113f1624484269f87141c48c4fc1950e241c2808a8e9f7f2bc44a3850116213e760128f9c936726cc27f850d11b526ce4d9850711b13ef633b85d29f7726e44df850111bd3b1e35988e893cf1ae452e48e993ce0d3c47447958cde127c21785530f2a3b1a7dcc15d09ed3ede32e866116253ed632e866314b928462ef85e3142119963328b0c9f67082c2be4fb1876a105a7d7c5830bdd3eb6141804b04f93eae33f86c69d8f154c7634fa98fca1a2a7d3c1491b313e962c184be9f470bd40d74fa18106066a7cfcf8906393b1e24f8ec69f3b00640a081de9f37277411e8a189f332ac435a8aac9f2b3e545954f978d6a2c427cac6b5164d3e4e2a585768cd3199c3348a3e9f23150c3cc4afd81aa159a4f1c547099523be497850715f9238647789e3069e2382490c5030a1e2482782c6911e093e3e33b86531aef163c6bb44bf8cc612fa7c6c59104d6175a318c6310a391c463c487109f170e641d14f89848e094c0184f878cf209c42c784070bad3b96206841e9b4b19ec77247af87921ebc6d24725858a1c927c2c0f70c420b2c39944bf85ea0d3436284bf0b2e1f8c18985990d15247e28684ff123d3dde7bb873c9e8f12647a34797879229fa270c3150f2e13827c1c547179d3e062c185f095172a2c29941af847a204a072c547035e03927bfc3c108353d5e17e8ef296372c6c3598f569efb13d427b84890ac53dee12a85aa9ef312cc3294f778f3a14727bac3e30b553cce0918f329ee712142214f058d663c127b8c40d084d3dbe2c485aa9e2f103478b4f6d8cf210342eb4f6b9ed61adc35d8ab09ed73dac59e86b516713dae3598a969ed3007401783ee9b8b013413f4adb84ae16ba4f6c9070a162a524f5c9ed1b8a27aa545c4850ac92a065458adb15022a1a545ca83152a13fc5454f67882617527b2c8df0a0a26fa47fc50f0a06) (ReplayFast.packedGroup 6 0xf432a86590cb600dc567871313f900de08e81e112f2203401b88ab01520a0a01bc80d007a195c32a86590cb612f43118c2916c200dc0be88e71276246c2ee88111b861034610480d814a31cc041803d014a12f43128c2c897b195432c865b143227ec57841e1807a12f40f0820912cd07860f0812312e5012e07e804a897b195432d89ee807b029432b865b007a12f440688e1190a178c515834f1209203625e880d007a029464286570cb2196c4f280fd041a0a0c42a82711b7d279635083a3073a279419c8fac93cb077c31a863d0c760d1c03380e109ea122427b4979814a3212465c63d0d421a74049808f1bde0af411a483789162f12406c6b3101a082432c865b13fe2b440938978901b196c4ff8351124d00f6465820904261a841d180a518e630b4406883701ee047431a863b010638145b48197007a34bc36b86c91252321c1718bb101c2102427848379196082410b86bb106d232e82f80a503be1a841d1865b02da05f41a8834f17822da407e88cb0d6627fa465c6350c762794278840d119632124f2c065185a31cc32d8bb109d6321c62e86211252279439a833916ce37045ff497b8d66286a4b7c6b312912336120814e9197195c32d8799942228242f08a0a8e27048c32a892504122a1a189c40909ed0c4607880ef185106063178312814b060418880a50e26048c3cc86b303020c440528713024641743ccc6551666195434f879912691c4e32a865b1c32143438941818caa196478840a5814a060418887130622232c32c81271d6a25ba465c6590cb6195446688d311961acc46a47138cb619546e488e68303060462340a98106066c10981970d423814054803d01c20b7c1d1431186220474041819b097b085c32a8f0886230294627897b0e2601dc54b8c470622314c25e89ea8e271a7c38949eb988e18f432a86590cb627ac5408da515d2289a4bdc11d211a066c10b897a989f0294623811d0caa196432d8c4f211a066c4b3821713d62a041a68d99144d313e35083ab0c6a195432c863b042e063427b8a8086231a8432a86590cb609e45f783ab0622085c4f5476991ee1da222ec45d07e92f7e09389f0950f195432d8bde901b22ac40649678caa196432d8a8713de049c4b34bdf93fa195432c8acf024e25da4bdcbdf0cb6195432c89eb024e25ea5efc6550cb22b62574c34d150d082e10983aa814b0294341820a937b01344de4a978cae19644de420b8d42195432c865b150e27bc093812312ce241c54b820b07552a5e32a8a950cb21adc54b49738caa196454341e18caa241a052cfb30cae195432d80a503c2064c5ef8ae912e52f7e32b86550cb2206a599c6b71295081e2ad85748327195c0c9850d040e24dc56ac5e11271245e56a850f122d2ba64088a0d0bba28624c4c8e7047a24ea4b7c6550cb2196c4fb891b023e25ba498c5090a1a24c23f9c96f0246256a103c1930bc6177c10341df823a1a7c35086590cb6077c3f9487d8a121434499481b95c22bc42ee8ae89023195c32a89730246251c2ee893a840f143449f41e1915618e431a863b081a17442eb84f709e209c4170848d007a03840408426814b3ecc31c8635014a0784206826f0bad078608e80830caa07843419091211a26220f0c0830d060784849808303c2177432a898d0106047484641e1823a195c32a86590cb62b845068127211a260a052cfb3010602a434180a48327195c32c81930bc2178c56e41938cae196407ccadf0bbe2b9a054c409084d029640880831f6622ac08e869f0cae1a8432a86590cb6064c5708a0d024e260c10381e101f2038420280a9014a0fd421441939022020c7d988ab023a2cd440d840d1666064a408c11d0d3e1a8432a86590cb6077c408887c96671954103909490372cd42048405081a22ac275881a807b18f4350803c915718d431d806500d213da40dd093023a22ac2ee881b01062ccc214481b8d3e1a8432a81df10352cce32a80e1166603fc103898c9667195c32a865900a60fd4054898c9157047434f86570d42195432c8ae91156262425e80e10aea081c0f080a501522ccc5ef83f5189d425684790938caa196432d90910bba2bc40938a18a123195432c865b15d2049c509403d9bde00f2847c9890bba263207cc69f0d42077c103869f0d42077c0f080f901c13ece08e86550cb2196c34189fd159e048c093892512ee3ecc041908d8412066a7d9c6550d3e19647d98a8093f7048c4a349738caa196c4a08123142503e607c842690eb1a7c10a857c906f196432d897313f6049c565480d8cb2196c43a880d024e20da066c0f701990da617b828906d12f5632c838b17a90f0e1e185270891422e7e68030972b00745ca5089809e02e2843c2510bf231ba842c2510bf216a2841c0fd04353d6e2a28f5a9ecb3d94018508181de1894825507f93561dda4bfc5e312fd41f6254867b02b213da83dc6590d2614e435450178a6e150c0da455d8a8e405a023c0470ab941e62548c22a0ef328c29f907580ae13226d7c38f05f20d8a0e2c48d139d06fe0e281bf038636ba839c5f70b5d41c62a384cea0df0c9c83541c5838a06fa836c6b5129541ae16982629f9f190c7e750698b724102833c47f1029419616e82a099d309c413e4ce18a8a13420dfcce9037e3382831c02b0275418601483f0a0bf1acc82ec6b91291))) (q (q (ReplayFast.packedGroup 6 0x269c2b24c5782ce05c40ae8cae982b0b14152907e95fb134c26f8c1488b307cc0f781e9195e32c46598bf115fa324a0a3c2df16e22dbc0158117028e194c712867704ed051e080802d0056051c26982df00ce171413b8325197a33540a78ea10daa11645da8c5688b30244245841501c20204071845899ab32bc0bd8cc899a30b7c11683710541323647b86fb191a0c9419c8caf197a05dc0a84c8d964a14546618c738b620ffa631c4eb199520be239882e92e725cc2b34c4f80d2313a44dc89b1979313e1b884891d22313c662852b1df5313e2448e911992038c02e846f011a1b9c38681750ade080a53ac5b71999276e3c28783085a3fa24a8c325067232bc0b489508183079c16487a4817f0fec4ed807280ff022c16789a480f30564032819b198e02fc064847108de11cc23a8cc3198a332c6679043018232ea032ccc702b20194238846f08ea330c6628ccf012a0ef48218a7500fe19e42e680791fb901fe236809508e211cc23a8cc31996333c1de841300fe2ec2624c3bb1d1130d60338b7116de1ddc0368cb50066089401d80310776330260fc5b919992bf665d80f7007201bc36788f7135a333c24684871996331457e9002982b05946574bff999a2e465c88cc6978b13646644bb381e201ba5c8ccc910a3068c07e80631766004400a83b3198a2f145c8848710a216e465b82e101c1214607e806308e20ffc26984d909aa32bc665818d208e21445d88cb105c232ec65f81ed196e03dc44e4bc5999e1de465d4bb39766333c2da8e2d0c361dd43de8bdd19792ece07e847117220fec1fc85b909a6136426a8cb7195e332c170818d091a21425c8c1a301fa018c3ba86cd17222d9c3c28471091a332c2b58cbb175b03dc31284949723038416182dd05c232e465b82230b720982599c2a505d52bf626a8cc8940312141e1499b8116323242dc5bf08fe2d9c15a83fb0fff005444547a38ef2333238fceb104c5149e2958abe859b16dc16687230eca149c2f582991989170e30e85b7058e017c10e800f002a00141118cb905b60a6c15082a306e20bac658873516ce06a4716806f1986324c2e18ccb090207bc15945c380d212247488cc701fa11d47c281e31965149e5d984b988ea331a1b6c61d0b6e0acc0458089001e32e46588b9106e20b6c151829c85670b1c02f87cd16ee1ccc10e8223196a0a8c65c82b319222d041b68f50853316dc0648cc70ef2330c0348483077a2afc25c8cbf05323a4465c82cd0e461e24500844b088512e60fa81ed199614ac658445b8f461e1a14cc25d08b632c40f1829888b709742958ccb03d20a6665980fd0505041e000800f0ffd03062d8848900d2173465b82c70346116c0708cc701fa324c0838cc501820a62083c08d08de1b82060c0fd1926173465b85b116e22dbc25c8cbf0a4e32bc083832d198241ac0608bf88a4f101c20681a30b8616c4034885b064a41ac4a986cf00e601bc0b3803302be04547f044b9881a03f42448b7116de2bf42b284290a4e085408385c9066e058a14cc48900d2068c22d80e101fa324c2e68cb714ea13ac65782991979116e66685cd196e16c417182dd197e32e416682b50e6a331c31287de88b301cc6494107876a32bc7b984590b9a32dc65d82c70b622dc45b7845b198e03dc8008cbf03e20edc2428107196214ac2244107997e173465b83b7090a2dc45b7810709723dca083ccaf1252041c1968c9320d6013407e841d0e3e104c0428ea109a6059c0a644b9975a170c03483b7012a0f741ec840d10b63f8408a85270971216e0b2885b02261722494ccaf1d4a266a3bcc9290b6a0b2c31080f708e21cd4398873b16ce1de43c48e2d07fe18345008495075a0ecc2a8844b198a3dcc66549ad99760b2c31080f7199a2e243ba86d7135a38b2574c471198d2b4e61a86dc950f11d40788621178e01ca4f6c4cb182a051247ec8fd13d9291618e8ee100aa04f20e0c50d0a1e2b4a0dfc1bf038128ae27184e91dd126d630882849327264c15482a519a9264e66882a71afd253e4da8fba929b22c448e48d99206315246bc8d711b2253c091894c91b3047c090899291af2364464812711ad289e7568d64942328446b48451198d2846229844d1989220e07888830dbd2826238856f092927fe02c83f488bb014c32b865908b9235602b814288bb0edc22e46df889a4092249c6df0925149629281b6916323547a0895c8a63158c29880e08a4730f41c3813e88b311642918290906b126c27f84c088d317dc23441d7811e02440eb8817116220d24fec08f0122151c0ee41a38346230e35c88c288d315141f284689187068c35988c293f714fc62448338d7620ca1bbc0d7073e0dda298c69301b20254048853093df0aa41538d3893d717ec747480b86fe202c11a48c784e20a0a0d1c1a3118d27961c2837d0469068e06b8093012219d43cf83770c8a34ca0cfc19f034610da463c8bd0d6a231a4ebc64f0b5525e665a8599198125ce2b289678a6e14ca1bbc377207208d21bbc09301220df41bb437f812602441bf8c628fbb1f744eb8880916320a4458828910b922ae2fb8c1e90231904322901a901b17dc2d347138252055c0cb44bd8a8a0f946738c36887b10f42ac852c849716341258c3683c3195c7f9417d8d761ae45224037806e02a635083aa807b24d4247890e806f) (ReplayFast.packedGroup 6 0xac2468487199633143998880872304446588113020200ac1c683970fbe06ac1c8848d090e14ec66543918fbe06ac1cb8753022232c41c6833f196e0454089802b16e22dbc30c85b10b92330c1c8883783da0b3c080802d06be266c384c1ad08ee144c2248cc48c3318641cb453b998a22041af839088871124221853b0a5d0b5638482d4900313ac16a47df872e1d4c0888cb103da0cfc65b805f0112045408982cf16e22dbc37387dd1996331c238846f1986331427585c920851f762398cc6872f1d4c1cb4391872232e21cbcccf067e32dc53a83968b9734c465e453582260444240847f08f6332c6618cc51d76410a1cbc111196207b41c6833f196e044c167802b072232e425c899a87230a84447829a867f1d4c19f8cc300c2044465885cb067232fc0f6832501120b3c15d8ccf198e11c4374872103da0b3c0158b5b072232e41ad9064867f044465885cb067232fc0f68113022a2dc45b7833f0ca6056c1928089059e00b42e382d52086106c6678cc508da12246638ccb0a6a03d428b86b1112e1ba439083968b970454089802b16e22dbc13b85cb19861d962e385cf0ca51d4e07a8cc68e670d6c15045cb96de2dc408a8113005609dc2e28ccf05770aec66344e3851e020403e8cb31976331c0b486251209135601c895f02950b3e16784e3199d10c666588811989054e3998152859f10c416181010056172c245848d090e330c6658cc5059e09dc19284d5195e137c5c787339d46400a26ac02b08620b0c167827716e22dbc0888115067e0ce465f889909a90b3e2e5848b1986121c66283b3091a332c21880cb020200b400d8021004a2dc45b785b107f61dbc48082cf06b63d8444085c5023232c2167c5cb0b62121c662848d1996122c66184310586040401582a119720b3c65f839f05a20c945fe8cae8b970b0c01585cb054232e41628cba8b9700941618021086200b400d8b7116de3d8439986190b8b17142e54733805a0d6c21882c30202045425b8119096a32bc2248cb1198a18642d885cd19861f742b38cca886310c465b4709890e3be2309ccc9030e32f226ac2cf19710b5e23a82d7134903063ab8cc10ade03d424b8cc300c211c450483af177a18841fd84d5199e16c46658613176a32e465f808b03ce03043848203030a32f2379cbad1999125e2b780f5199a189424b844b1a35170e07a8cc5142211bc2484571851e32cc664856f1976122c031854b08e607a42bd8571199a068c3128bad0f0e1b246de8cbf05c60204070457188e603d42b887c30b62173465b886716ed15c62458cc50ae232dc2e68415076a118c7568a7c8ae3023423980f500be0b1c5bb8ef10b621e0c20a83b51d5a12420a8c08b054a1cca03acccd00ea0ef41da8cc108c628446638cbb0c4a29fa03ac489051e32cc7ec841309a613ac6648caf00ea32dc2e68ccf199a138c663847502a1138e1658cba82a3079402e80f50ade186c4ed849480eb01d4663828f19660544218c2c7197505467ec85b10912104c26984eb195e07942188cbf01ea266c58f8cb9189e32c203accc7051e32cc244841309d632bc0f284e309a63f642d8806316e22dbc065847508de333c66285c9012a10c465f8bb105c60544192839f00ea3d82218c32d086241aa1c9c28f209a32ca07ac0f101ea0e4a120c24100e5135e11982a0882f3a94649439399660a3c649429385960a4a1abc4730fb10d4e2408ccd19760b2c30e80f3171221e2193c32919790ba626b8cc8859b01a40d180e11d220b7c65c8cb71976022c111876501de0b3444e42d58916106a15dc7a3197507f6030828f196607940b9847101ea0ca415d82e90dea10b439087530e1601fc1ab835303fa0c9c04482d4864f072c37f823b181e1acc1c942e9851e32cc0f280610296003416ac6e7059232ea15dc28f196603d40b981e50e1a15c4101428f851e2ffc661428f997603f466681a305aa0aec1938ccf031a170c20b8cbf0c3a0a3c6668ccf0c3a0b24660846d0912120c6658cc7198a118c50881f5011a21c4457428f85aa09e465a8417197e0b240d180fd00c60384802826d19722fc4152822119620ba4379828e864f0b8441b42bb999a0b5403180fd0576332c0d1848901c20b846678cbb0c3a0b0c8028cb9195e09e41938cb50e9e0a9439a82e885770b5420b8cbf195e07c415d8ccf05ae1ac41938cbd0e9a0ca43b08396864f0b5420b8cbf199a32f41948cc902f61fb215dc2d5034603f403182e105750b566648cc705aa33340d180fd00c62144661848b100232e407082d5196e33341718cbf197603dc3128cbd064e1f7c75889d08b8733240268ccd01fa021420e8cc710a2330a16accc9199a32dc66785b705aa32ec65e861d0d12179c3da895320de098430585c3197d105e65e8ccd082e2e44661441780c603f40d182df01c2331c2458ccf0c361224665846d197603dc66486890ad612543c287b90bd22f742ca85b104f225e41da841d009a0fcc20b8ca3152505465d781509003122c07e8063012620023b2c1a30b7216dc6618b6d199d182e07b8cc682070b6465c808b19760b84667805d0586037c07b84750c421bac37187651202182c30685eb0d62331466585670a2614ac658810306be06b2132c00d001e0992457c621115d34e662b82029a5f07940f38ce7995e335619c8cbe934f)) (q (ReplayFast.packedGroup 6 0x69c03f80111972100416c85b1036209dc6678c550d62221a111c223197506c60a78cb1005a00ac045808d197206c466240db82d2036a111c071195e07cc0608cc309be088c649828f1966335c66642238c1601c465781f30182330c26f814f19620b3c016802b035a16fc66782230116023465c8cc505ba06c624382a103621122111c071195e0b3c0f980c11986137c0f6c1011d4a036a0d6cc07207e10020a7ccc719761d4c0388caf03d602240608cc300ba0b3c23886e9029b1b245c58ccc818303040a681ef197d05360388caf00ba088c5b78b71029a053c65b8299196207ac16780890ea61b8c480826f0b9e171c0608325020200b400d8021004a00ac1cf835b1ec2390c3b284b7035a07b455f856708610a6608b81190ec9053e0388caf029e0302120ccc708e6332a111c46d018201c46578cc708de33141668cb7029f0cac65e414d998e03041928071195e088c6498ea5029a07c40f58cbf196232ec6048cb9192603d466680730dae1b24840414d805a053c20d80710446324c75280f509a632bc08082410299088e016814f0836332420a84d300e232bc080828f083a0e4c6598cc103ca15bc0a686f70f1232ec24b85c2829f01c465782cf020211b424484831996331466381f3011a03d40a780db053232ba0a7c071195e12241748cca818301c465782cf0202030423684890906332c6628cc703e6023407a82e9034d030666380c100e232bc1118ccb19920994649814f19750996147807502ea32ca0a7c02d0182104c038814f1d423a9436a82d4844703d401680c1082a16c420984b509a601c465782cf02022dc45b781f308e6069c0448265196232dc08b8764818301c41118ea10daa03046498cbb1d4a0b563058072859b01c4015847508e6333c6658db9060e149c1e1811a8183088c37b8789051e10746598cc7198233242b785c3018232ea159cbf7000a097a111c071195e00b45b88b6f059a32fc15980bd019207cc0f281eb199632cc658828f022e04646498223196e053c20d82d50b923a7c0d5c1ab199d053e0388caf0202134c752814e85ab32ec167802d16e22dbc20d85b10b92098c66787230c421e244d34223817a0b7c11142b380e232bc08082b2859b01c4657810103e20ace0a582998726105a111c025004203840388caf020200b45b88b6f03e607940f58ccb196632c41478529022e324c3b2841b09a63a94466807283df01c41938cae83db12242418ccb0a2e33120f1c27708360c94269887e80e30b3c080802d022232c4044807103c607b466782e305ba0b8465d8cbf197232dc305835f00be07bc1118cc31002332c16a8cc5110211e43be422380e207b466782e1196e0a6416e8cb904460b3c60f8260853301c40f68ccf05c232dc02f811119620b8c65f82dd19720d7c65d860b03c6037c04482cf020200b438d82b512021c244d241ef80e207b466782e1196e0b7465c82231976182c1718cbf01be0444658811502260b3c5b88b6f0b62172466188370dfa09820f6ccbb03da32dc0f78c9300b6044465880710c16078c04482cf04de14d437486c90c160a4c66641ef822232c403881ed196e0b7c65f82d919720d7c3058e7b04f232d20f6c1e300e204446588089059e07b4665848114ea182c4cd8cb905b6172c65f41ed8972017c30581e3022232c404482cf0dd21b240f68cbf03de324c1478cb31b7a187466641ef83c6017c0888cb101120b3c4d2807101be00b40f7885b198507be275841b0b621b820f6c60b06da33320f1c07101be034c0888cb1059e008401280bd019207bc0f181ed199632cc65f8bb1051e0b7c6678c93196e06ac8338cc283570b346664071867e32dc3668ccf0856331465d807105323332038c02500420e5c070807119663a7c3668ccf1976188423a80e3072232fc19f8cb7022232c404481ab056501c63668ccf097201c20d5c6cd199e0cfc53a8cb680e3044465881e3067e32dc3668ccf14ea0cfc65b805f022232c404482cf004a00841cb80e101c61b9c0d5842b198a0e4465f8101005a01c4192839f06b606b4289844888571b34667847b004a00841cb80e101c60e4465f833f196e017c0888cb10112044c16781010c32330c215815b1d760e7c665835b03de1df4440442b8c32330c3668ccf08f610ac0128021072e03840718391197e0cfc65b8111196204541678101005a106c2d8853b12e6332a30cc6cd199e0cfc65b85bf0c311b361cb86148c330094010839701c2038c19f8cb7022232c416784772082078c659828f0c92324a29dc05f011207bc03886e7064a06ac1cf835b11010e5e19f8cb70ea60e5c65c822308da04446588089059e14ec66184890916332c66781ef14ea1f3229dc33f196e1d4c1cb8cb908da0e4465f805f022232c404482cf020214ec667848d090e332c66281ef0dce1ba40d586cd11022e044e8453b844611b40888cb1059e222c2df872313361d5c0f7861919960ecc2428cc4872f11b419f8cb7022232c4167839703de078c6658cb3091a12241478ccf19862054649439788da0cfc65b805f022232c404482cf0dce1ba44d281ab0d9a2d9c1cb8ccf0a76120c66185bf0ffe186623683fa8a7704446588089059e11b419f8cb700be1b9c0d58397199e26945b3810100563314150835b1102332c2448cc30b7e0ecc1fd43978202) (ReplayFast.packedGroup 6 0x97c1318cb9000a16c40499043170a03846628cc105ba05a46674151801e324c16a8cba8187030c65f810700ea019c6618069001e324c0a88caf03d607cc6588ccb0122054e5d881aa82a3331c03a80671986008465b8cbb001e324c2758cc9199615ac06d87850de5030e0838067198607c40fa80c2820f054c65c809300ea019c66180691976008465b82c7001e324c305805b02a226940468cc50906038416e8ccf035a16c408341ad804232dc53a88a882a701d465d8021196e0b1c0078c930c16016c04589a502a3003c6498cbb0042036c65b410380762eca060c1e5196501d666387dd199632ec0108cb7058e182c0078c9300ea030465f8067198601a423a846f199e331404a8bb080eb019c6618011020601d40af410380ce330c008807902ca01d6275824080cf331c65d8021196e0b1c0078c930c1611c460f86488043003c649815105c2333c663822300ce054465d82d919720b0c305800f192633340a9826f196a1f0c010406782a20b846678cbb198e188423a82d91972022c16f8cbf0586035c033860b001e324c0088153196a08943d18cc300ea332c0d385b1081a09d40b28caf03e2040a03ac00f1926016c00881f506ae1e94019878300e9054e01c82a5135601ba010c2251976003c649815105b232e41708ccf01be035c0338011198a17ac0108bf91982016401883b5198616d41378aa082a3331c0338cbb0c16003c649805b199a068c31280e108da06b40f18cc30ef2333c0a8848d090e09dc6658cc5064a06c40468153195e0ce47fa8cbe82a7137c0a9900300061d5c36c8bb2835b003c6498ccd1976182c00881ef1986173424484830822333c6658cc504e209ac0b281e9035907be2d8800f192632ec312860b0ef2333c2438cc512161dd4364908105e232e41518b4883db0b1459941e983e632ba0b4ca1111060ec45d986010d9e1d9c21a414f98ae32ca07ac56b178e2eca061cc63195d01d601883b5077a330436f8cc4801f32ec0078cc680cb053c0d9400f851e32cc0078cb700ca32bc0f28169018601d466140c3999a1894305828f196607b4101870b0e1e10b4364904b1b7a0bc41498cb9197e0a8c667822d164a32444a88cb080eb0a3c6598065195e05a40f28cbd0c1633340d180630ef207f46678cbf00ea15b466584e3176101d623882030e222eb2032c28f1966003c65b8cbd199a189400881ed00ca05746978339197e0b246de80f50e76330c3c48471175901960f6828f1966003c65b8cbd04f232d466686250c16059c0418cc90d1201946618a090f0a1e1c3a787b90d920d642f4823d05e101961478cb300ea332c2bd847303d215c44338865019a333a007cccd0c4a0a3c6598011058e003c65781ed00be330c061873b0f122eb439c8ccb09d60594032815e8187182c177405f858e11c42dc8bad0f0a2d9c15a8bb6801f0b1c3058ccd051e32cc0f2800f198611c4834400f83da3324007828f19660794163805f199a189430581a300c620bc66582650102030c23a846f199e33145d88497197e414c3c340c3858e017c27c400f851e32cc0f282c700be182c666808d0186003c66283bd090633240ba8bad0f0a276c15a84d316fe098207accb301ea00440af84eb1992332c2bd818508e61ff43fd876c83db0a3c659856f199105466678487198a123466583b3011a087403080f508da004412e8225045a32d465c82c5054a07b40a886e9134a1c94312872b16ce39d41fc83fb0bda2bf426e84db09be1704657835d19a907b60d8845883c732ec312860b0916120c6678cc503c608941168cb5087632e20f1c483198a02342448ccb0916333c305801104ee06c40d68c93051e32cc1a99051195d06c60f981f519cd06b602d808d059611b445787d91d5a00cc1da80dc834f3324244806700b62dc45b78cbb034e106c2758a2b195e3a9416a86cf03521bec0d681e319620244070806b199906b607a82df05b20b8465f8cb9199e07c404582d6834f0ed4660803b077a331444186251999053e1ad88a4828f1594665406b997a051c36a875100d6034c0c389b5064a1fb20a3c0e3023332f40c380728203004426984d9195e0ce40b240db858e182c00881a9056a01cc1598167179a3a92060ccaf03e224a2038ccb91daa32c2010c0670dae1b240d180e105c232ec667860b052500460608cc315d21d4c0f78011196e03046618071195e0b3c0108cb303ca307c0d640218182330c0088cb719760a3c6498c1f1b6100460088ccb00420b6465c82e1199e022c1678cbb0c1601c4657805d05be32fc0f886eb0efe051c06f8101023232cc4ea80da828f053c65880c11986144c2958439198904660388caf0182330c5e2828f1926008465d860b00e232bc16f8cbf03e20b6465c808b059e07b2010c0111996053c6588119022e01c465782cf02020084012802b16e22dbc3a981ef0532333c2e281b1091a09dc0708325034e07940f88cb3197e051c10c8564844726b466141ef8182330c0388bc5195d00460a78cb1002207bc192802b044632dc16f827716de2dc408c81170b8a333c14cc0c10576330a0f7c223196e00440388caf03e6030466184df029e32c416781010ea6069c045807f99a232e2008c753197e0304661810100e232bc0f78b8f0dee1d5c2168223196e07cc26f814f1962045c02e82cf0056))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5a120c67709ed089e19c8a7284472b442868926842b151426441c38386264c669421389ee04247dc420385ee0c5a100c2df04ed07f61cc8303186107d617c878c83e708f43d4873f030306042ce41f18bc62ac20f7c797150907b607185931d96007409d41e98b0219ac31941e587b641ca0f1c0691ec5076e4278da28387025c4c98d7d055636020ddc097054e33e20d8c01d005604f2017c02b005e3da445583f2835b03ec05b41ab97d6400a0d3c10f1e01061e1098ee682ff09b41ce8fd082f317c4675836282df101433d84a90cb20f8420e890306c21c4c6d28ee9006105ae07d80b3809e02ca0b4caf91679054e60d85aa82230e647938111068905467f58f4918360f4456d414f93ae3bca0a6c5ab0b5e193c352832082970f9c69341478b123dd208cc3832026015477041078716076a081c40d020309c42ea40ff9c8a38a41af8dd081eb103445b40e3805a007c09d40db81b60484091895881b725b408f89f481a327744e2848f1361030669480c10a1a143c56540cb9262245a064c095090a0382006c00d1a0633dc1528cfc818f263408f8a1881871a941d140c19a522c04694850b159d01fe08581b480f301e449a891b09fa2492008c16b002201fc690817f193901fe0bc816f192d01e603c891f122501e6284891080eb190c328834480e3195c4e0406f870e30aa036c38706fa06ca035c2f7047a0da41448dbb03860c5a033c12712ae1312032c3d919c1010e2fc85ac80670a246d740218bf209446004011993205ec0c38c94801f018c7e9400d801a38841548e00801b0aac1538df6800b0e0c7704003953236fc54d8aac8003000465d82c9197e0b1465c82cb199e0b1c65b80cb018e003c6498003198601d43678c8d02023322001c001059232fc1628cb90596333c1638cb70196031c0338caf000a038c06a80cf001e324c0088b7116de17345928335067632f47bf817709a630d464686ce800300040648067195e0014071800f1926331c001889b196d000e5748cc3001e324c23984751996333c2e681a6800300840338caf0006030400181510dae1b2436788f700ce32bc0f58cb10002003465b8cbb000a3a7c01983350676010c6618065196a01fc00280e303da188473e8cce80cb001474f8067195e0344067801116e22dbc03c8cc1200e3322021c0051d3e019c65781f3199607ac658800f19262dc45b781a70a521d92019c0051d3e000c0a886d70f7a019c65781eb196200040068cb71976038c069800f192600440198cb9182a32d43088cbd0b62333431286850bcd00ce1068ed4800700040068cb700ca32ec0338caf000a038c0078c9300b606ec0198003007600e40218cc1196a0c9403640658116022465c8cd119610036033800f19263a940008067195e00140718cbb02a21b3c36a86d7001a1c343648cb305de079452c400d92a61bec0338caf000a00441068cbd20122ee4038400199760014071800f1926016c0338caf197e07c400089a5056a1e94367800d196e0cb4159400d80ca019c6578cbf03e2003c649805b000a038c00087a50d9e0034660806b006600e465a806d844a001406980d1019e003c649801104ee16c40188cfb076a33143b88cc280d7019c6578cbf03e2003c649805b000a038c00087a50d9e01ba006c00f192600ec036400180ca32fc0338caf000a03440078c930022022c0468001001a32e4662806b196a089c7688cc100da1b3c37d8cbd02ee2fa2036c00501c6003c6498011020601b474f814e80d7001465f806500d632cc74f800f192600040718ccd0c4a1b4a035c00f19260224658808d198a00340008067195e07c400280e3002205c41008777037a1b3c36a81b306d61d8437d870d06b6332c3e88d390aa20e52032ccbf00d632dc0618065198200440458cb9045a0234662800501a23b4465a800d064a019c65781f101c6003c6498ea509a901be0078c93000a038c03740659976030c0448cb1001a0c940338caf03e200140078c930022036c74f8cb302e2052c38c86f5037a1c8403240db800a038c06d814d0dad036e00781031925030e0338caf03e2003c649832519761bc465e4079844a3122035c067195e32fc0f8800501c6003c64980210bb1019e0338079198613ac6658cc9001e324c65d806b196e036c3c28cc708e615ac3794079997601ac65b82c700ce134c03a86cf11ee254c60f8261002a0ff203ac00f192600140718119199101ae0078c9300ea0014666807900d6332203cc01104e2057203accbb00ce001407180d301a2033c0078c9300222dc45b7815900ea330c27384ef09d633247748ccb04ee36e42078ccf0062333424080330c3a03d474f819a80eb059c00280e3001e324c03a86cf00e501d647b806702b2134c03a8ccb001e001406980790b6226d203cc47d11ee0ffa03ac06709a60014069800f00222dc45b784e509da2f947748e9f04ee11c46394067998e32ec0078c93199200440b2815f00f2059c00280e301aa03fc10a80730db21e24379856b028d00160078c931976019c6618cc7000a12242458ccb199e0084664856b150d00860078613192500160338cc3001e324c0838005195e07c465f807503d632c4048806903e6054c66540058186331c03a8067198601a465d8021196e0b1c0078c93002205940af832502ce0544367895313a2) (q (ReplayFast.packedGroup 6 0x1ca468f46f7842e3fda37ac217075115b62ab856c8de740dc63741f18d6607c2378ceb91f311bae3598a9e83e32a7c0f88aae89db13b47b944dd823e137236fc4a90dbd1ba630684ca8dcf034c170808504fd13861a584e088a31144373844f089a3422373ce4908a63432228cd0f1ca21144725438b9dde0772057c38b015d1b8e0018e5a899f08642be406380c6133a060c0630181133603184cc89af018c26b445980c6116227cc06309f111e603184788263018c098447d80c611f219ac063066905be031816e82a7018c0a940c980c603220d3c063034d1b860318d768dbf018c7c746db80c6312236ac06314491b4e0318fe08d9b018c60d453180c614c22aec0630ab91afe0318fc882a3018c0a8453d80c614f2358c0631fa51a260318a828cbb018c481464980c63e2231ec0631ec118ce0318f148c63018c41d43d180c60f4230cc0631d21184e03187b2841f018c107461180c62ec2070c06301c100c603180308c1b018c73b460b85fa3fc22b8c6b90ae1181662f8fa883d31d1c0f440af8bf602bc15f4603834a02740e544ef80c63e7a132c26509dd148e3528522859b018c16646018bee3a4a1e9c3d304290ff60b581d302762d8c09f434986920ff22f8c10902bd060e65081831af505de0bb8173194d09661d783ca840b09642fc8fd683ff0e0c10b83a4817b081405e81fe80c71a442f886b300c621b2270c14905ea13822f8c06310d501a629c8c5a80c701a403184268b9f16042ee859a80d71e9c3d8823b0e5e1d1c03545c789562c822b8c6bb152515562c682250b5111063598be08827186c3128e4087df378415c418f8d3e15d2066c4750199033e0678d0f01ee33fa067c0e901d638d2017c09d0001008e20e804d076a09e40318441019e008c28a8fb11fb210543e180d901be09dc015822f005e06d46998f0b031e0ea20b2c2a519d9008e067841d0882013454b83b504f2018c1f7802301b2037c208826b1cee059435f876482cb39dc0988165101e132a011c3b507de173c2e68a97082612a42f8812900463ba40d180308047008c31b40cf883a013454b83b504f2021406780d51d4e105420985cd0b8e09ac2aa85710be30fbc6208bd30d4630041f84555817618da1f7c3f307de17dc6004441883a01342aa8085009a107413483b504e211047d884b51fb2308a2aac3b5083a013454b8063019e03544818415082609cc2e38555018117b604487728bd7398c2268e688bd3230c45e45d98d762cb222dc49508b611d416586210c19133e73b84ce8183367c7b24079818201e22ebc6b51685133609884cc8b9736046ca85eb1b1d172635986b9158d076e42781db19b2114c6d345c38bf63a4a24ac4750c42125227ece7916722c4427e8af08b8313fc7e145bf9be633cc1538dfc8b5b3d3c598459d8cb22df2243c4871d2d15c60318049211515be02683f48adb12c427a456b9cc2402c7094567800235141538d4a8acb036c468812711c915464c886b5131914ee3c58b108a6b2c4435a8b148a5314a429a88f309fe23b229ac5010a1a28fa294c8eb1466141c51b452793de000228ec68d1e11145e737861d1c79144e4d089990696237a288c9d313ba17744e545058712093419144f98ca60c7c0878c4884cb134c47f8a950a0a241a12fc26504bd13be47f8a8e89db038c42944e798f6134461384e5895e04ea216c4af0859138e7ad864d186d136625484d889bb37ec37244d9899241f426c907889b7020c81744d9876a3f6226bc4a9188241f409883b50991135600c9060898b023c15b44b9916225344b8811f13f112de012813a892f00b400f8142891f056c08d44879fb22fea241c1a5093a3ddc3724365834a127428e836488b3035c0ac8391087a41f41da845888fb035c22cc90308b111ee4f48965024e299223cc245049e00c2239cebf11a9116633d86db11b110f62548c7a8877071c38086ff0e821e743188314887310e43f98121023e27da21cc91b11a6049c47340c7818e251a21ac4351bb618746f444358c4a186c6ef44319672142c578442d815a04ea215c511062d106e0d98c76882f191431e864b0ca2135a185c64f0c8a192c32882331bc241942e941658612194403481311ec205942664197836614ca0b2c30b0606015c0268165032d045e08b81b8880319a43378a5e87ff2be45954131825204c40184111860e04420a7c255029d0ff61638e8a87f703a447843f981de01ca1e1c21703350efe29b9032814f0e1c05342dd8bf60b721d8c47117790e5e29b843c872b19dc80c43598cfe0d620b5c1d302d50e4e0438cde872312a483b436d8c7e191c30785d70916273c31b436b8a7e13421b1c3071fbd0d7600d8b5e86b71a4c42443598cba2c3a1abc3051ea90d4e1da83bf099d0d1607d8c02836b12a476f8ffd0369074607d81d0867f04ec09f805711590cd609a812b1aed0cb62a0872686570e1c10683aa864f10a45c28426864304c41f084cc85d3162445b89a30ba10b8e1e784c885bb0f6c57642db84e20d0216cc40d0cee12a427842d78bf6306216ac5071f4d0b3e37c869114290b361248152859314fc79642bb8792126c0908824856717e41c28f228533049c0e342938b3a3394101428f965206944c742759c5634541538e3a84cb09945a6860716a5099630186051695097e5a88b590c02) (ReplayFast.packedGroup 6 0xd3417a80670d061d2c08e83c280cf3ae47828c27010600bc57385df15be0f8c10b8066805f1ae40174067878621e40a1402f8d063ae42d880670b2a17943dd870d0f6e0bb441881171e0a00840a380b90d661a1405e813f005e25b44b085650fbe0bd43a58ba11ad900be09f80211062051c05c811312322acc4db80db005d051e12b8146822704fc41886b30042044c1e38f6f04ae02e43ec40bd8ad2059c6138779078e0ee405e82171bc50ee60898ab3136e0dee04e8d1082271ff417a8a5c80cf1ae408b8eb900ce25b44b0898b13020d3417a8583022625d480f8ee50aca2052089c4ff093612fa033c683077222641e3889b1d720f741e68f050cfe068c44b8f710cee10340408f8d006212d479884f70ab6155c767811301c209bc2ea8997139e0dec35986851e22019c53c489b8dee3c122e0c5c1159a143449148999d72309c7728897822e1acc52e87f395e62c4c815894887733ae408b8897103e23541dc8f051d7215be04183c287731fcc40f8f710cee10341dc856e912f3ae477287f2911f261c2ef89809117045c52585df14a1221e35984cf899e177c5a248838956259c632810b067d22061c2886e8fe71ae44bd8683022e19fc3598f110d8e1fcc5a28b1309363e9243fc6610cc628ea43ec3df193d21e60cd8109033121c617a8a2090db015426848358c1a0b8c09d8031079e018a171c4cb05c604c22d6cedb106a2bea2a7c54f0b590ee61dc8fb887df0fbc13f486b803a09147fd420587120812433c9b5050521962c28d169003197c400451b893a146a065c0cb0bbe142242dcae30a1a24f2429d0431b6914260e0850890a3346c279484f8a8e3b7c424c677081a12a41098c409077069c10948378ca20c047dc445b81ee116a417c62d0b3d20963598962902b0f1c341874a81eb19dc07a480f847a027467648018cc2198c51e47ff8aae3d623bfc77f05711ff6093874a81f703ec15e47d19946038c392459d8bf6167214ec26b046e1fbc3e8829c8ff7045c3f9c6b314b90a3e1478a788dbf196436f43d3895215141e9813118811fb66518725081e084a3efc5650fbb04fc00047d98cfe385c35989df158e263c04e812700011f4606f8e3288570bdc21547cd86fa21ba3d9c2111e191c1e7898a0a88073f3409e4155896a1e0a08bc1170cfe05542cb429987be14fc14c414d84aa05320aac6b902a90a660d1858b0e0e13220aac155022e19fc14c8eb708061e4e7c88f0888070f7c0b3830f0cfe068c78489fb18f6038c201858a8ee331ec2c58707895a100e257872285333adc08b815512de0f7c61341558cfe045c2cb86b902aa07c633f8f1082ab05540f88f050d662c4c0918351101225ac3c98a790e0e0e64793872f00de06740fb8299131d05560aa81f11e0a1acc4a48403155d055608b867904e23d7445b848b139e3c144b7867904e222dc2c481a302aa09f41a088c70e4606341da8ed30b4d181e14481a51b8d07c633f811703e2165e8088e1683e31ae40f843958bf23aaa0f8cf05022e07c41ca860f099e1a0c187860706a21acc57981231f22165a303c9191292250c3038f91027e15946b946e790fa2b5c287891883e307c408b83951d6e17843b843958cf6195c0d1858904e23d7426088b7072a0db42088fd50f661c8c37386148e47095c12480308dcf3dbc39186e68f6719ec13888b708223d744e78fd08f4718343d147a587b60cb455f841e8e1f043c58c45ab9da630022c5c5ab0b5e1934387414d834616ac0a6858b0b1a04e23d1c1311b411e5e24685748f0719ec7b3477f911a0af23bec67b09521d82243c58b090d1de640e804708511426497850912291ac61e786b08eef14dc354477586fa3e2a05ac01b01691dce1c38f428b5b16b458b47718d662a9a3b6cd83090a12ac29c8197832e042c29947678e660d1a3b0c6590ca61a64265475787c210a402484d08e9f013c160473385f6057c084831e827304e43994741a0ea132a392c39107e210f2391c0591b89088e11184ff0a0e2472390c4ab0e49045e39585df0bc6045c26741f1834605640bf81870e9d045e33f81170e8207c208bc72b0bc6177c08b84cf8d662d3a1e2c4cf01c1045e33f81f10346045c13886790cfe3e1c3248e16822f1cac2f181170d662c4a08bc67f03e21c8c390830f0eae06f433c872b0bc63c1408b850706a2047c3b083c51ab21acc3b38a79051e37323b3c10b03711d861a88507061e165e09f8d58822f1a0c391872b0bc61c843ab82711e0a1a1447c830f037a19e47db859712320f1449581a51b9a411c08b83468b2f0bdc24d8fc70b2e019a391c67f0e4607c23abc72b0bc63c147c88dd28eab0c0c1cc8ed91e4d1d4e3a98aff0a0e24ca3a9c50f0a06248a3a8c083042e40ba3a7c0e108122cd23a0c40d0cf6068c1388f8709823e347bc803100f6109402c827e8e73155c79a4733825a00c2201c217184e2cd42bd8bc908062e12397c399074d0f1629b86930cb231d4632833f02160f147e64155860e0552395c6b90ea91c9e2ac8c7e8e4b19643498f4516f11c8e04188c68e430e64792464985f600143248109068d1c661b18fe2898309c47b6442b8936049c21584c08e23061c07046498c92404a387c6a309911c2e1bf837d0d7e1c2610c83aa8e030bf41be8abd04a61f4c3f586fd821604f237dccad0df3))) (q (q (ReplayFast.packedGroup 6 0x5ec6bc4183829a3c34123880b02720934380814d04a63c34123880b027204f40858383049a0c6c1d18b411a660b7c1414139897a14fc09c82370991053625e865b157a193c786865105fe08ac1c18bcb06ee0534322864b1f22100c03d8183085112564698495125a23cc48d836511f50a9e7d78b3f0bdd05b6680856702da33746c982a71b0d19265ab8ac915ea1ebc5a3460b8c1e02ea2c7c40d098209c42ea858f01ba18522edc6751e1110961e7840508491536545852e8a7b107c5ec8298886310c44a3443f87922bc21ffcb4f19062d120bbc43f0a7905c60bb8cab1bca05c46cd416995f205a41ff854d162905ce0b98dea8b730f0427b4155805a05522dbc43d076a1c92230c46108c617ec30445a98a2e27622cdccdb1b0a0a9c6c845919422289c6b143f3805a0fca2c3c6eb153915fe31b81051dda223228cc2890a31154e793839909df411c1a0443f887e038214dc4a314b5076e0ed896914c226c455b8289034a35d20fac27109dd037e14d829f01a6037c0fa4495924a24b42a9894a88d3125423445658a7e3aaa299c5330b6e16e472745339c1e16d470a418380ae100a0bbc1770305046600281190dfa3c9a16ac6b90d66297458982d51291148e67a85178d721acc4ef421b81a6086a277c38305f619e43b344959b121252273c28309c308041d144cfa092329a263c6b5159112fe5888b270aa62d6214cc2991ce638fc3108e6c897b1a4437844a38d6a297a250cacf029228da24acaa3155d121e0e2857a863b0c7418f80551d29104e0a484128687097c1a14469954a2aaa209cd9d1b2e18846c644018cf605642b6424b87be1dc206ac6cd0cba212a028c4bd08d20f942a285f71be211ac0288063049602c406a84491d810d3e255834f076e14ca1eece7f0dc21b4a1e8c57f1d790afe049808f057d0856254821487032b8c27f8b0886130e0418443898b06166c7a386c480d30f94034430986120a541aec07f1d5d0d3e2558a291b050d1e2b280db12310d0e3078e5c8617191441b84050d110c0633b84a90fd907862a381e085fb162424342f981ee1252179c66108010ba634d8522853b11047944223898e1c3a10fc34b19c5081634d86970581067e044819e83ff0bec522400f809a003a0fac37f0d7d078e70e89ec82c340d40b08301187504862fb85a8808b01143058045049a0e2432d8505157a0814185880702d60eaa022c67f008a162412a8f7b18021a942fb900f03c640b41158811064604847e083b5116e09bc1cf81ff1e11048680e825518021a94807880b0241078e0228f57008a095460086a5201e1a5c2c48f7b0cb619fc6228ef3101620447e68057024207d40f183d705d21af45e141f58d120a74018414d827231ea0a3c6b3044504de33f86b31e2213fc5894045808a0e0c4378f04808b011433c82fb04e20d1c1c1901306ba0bec33c8271068e0e0c39988c30685011635c8045026e17047da802f0cfe3c143598f110d8e25245898a5d168a160c24d834f0d163e443f282f30f1904de0a38eb8808b202c11b83830cfe011417e87eb045604dc3e9807f1e1241ec38583970bf901161e8880b046e1ae47da85b1005e19fc10f86b30d8e25245898a79117e29745a288c10b060be41a7868b0fca1f8c3d481f510ee1e6c25180450299087e33f875318f6087c37843d187ba3ae21bdca9109fe2a221a1d013048e046400281a702320bec33c827106861924370840f104e07142ed43338afa01e20a3c80b081a19dc7c68146846f0e0c32884af095a13ba10fc3e1079e1a2409c8591048e09ac10f823682730f841e781390c1a3682169c25105090a66209851684c308442a18bf50216077210fc7ef20421752102c5fb053100be35c802e836314fc424414f924223ba0a6c74902922164199821f05a6098438d86c10b0e12843624147906e2af461d82531075044e7f68850805f3c1401786b3029a044c0a384ce829b3ae434186b30d0a053c7c882050ef2277c4c7837b158d00be7c8802e82273c147c881128243193c17f830107a23dea089ceb9005e044c0a681210225053e1ed880d0a8217dc3238c3c824300bc75c81a3024105361ef814c82433114779814f03620c041e841138d66044c08b8a5c82271acc090802f1d723c1408b81a3022625241f18b1305ab0d3c16a43e382c240d42578da087bb12a44248677081a1a9c41b8213063d044e1c18ca3072210f409683cf02250ee658385df16150a661c1865b049a182c7f8830b05710486359867f131e3c44359811714ba1acc4a48121099e00bc35989490d021a0c3428eb9022e068c14c8b450d6619fc589880909361e4417986c70b061f5a179c2f305f23fc43808a78853319dc2068d591f1a20dc1098abd04a6069a0a3ceb91e0a045c041901f042e2baa089c68909dd00be0178e22817b223c2f0897e805f1ae405e8f05005e3ae414c8886817b3c1475c802f022e3ed429f875709ce0f641e780bd10921fec35986831eb2152c7b9888316262524089898f023e1382089cb13093e2ca205ec02f00cf322c782402f8d72374c0f880671e0a159401785410ff60d3481887450f221acc3418edb0fe615d42ab8b28805f019c2b2813f005e3ae43fd834d05ea1acc341874b078e02f464f87790fb102f633f8ab907922d12033cf051d72020c61383c70ff6) (ReplayFast.packedGroup 6 0x8442a18387108106e6359867f03710d6610b85aa832f0c0c1be839906e62d240cb41d7827e38bc7058d1d1ae20aa446b41b98d72385c7888407131d05ae35c81d680cf0ef46748067018b19fc3c94067818a0ef403385f9070a0b045f982b902d6378413d416b8bf20e14160839914ae0ea41a2816b1ff1019e33f8f0900ce03141de8045005e0a7c1ac81b90d721acc4a4898f143629e41a884dc80cf019c062435b99163c2217fc4a90cf605647be4261895231043a08260853f328c1c884a904c3038c3c1813a84430e647f240c5818a3c120dcc30306fa0e641b98b49032e10fc13d40c59f2203120cfc2110a8609841c540c5877a067c35285f90372030c1d580c5035a148a0cfc5af1f22067c2fc8428833f01142398f69077a00bc40e819f0d4a06e414f800d10de0fd20dcc3990185067e17f8fb1103a01142398ebf1ed20ef432b835b088e108414f81b9083633d446b8d3d000235146b38d4b1ad634ac01f80e904420b140308e7b076611dc0cf87f0883701141de84730322013443443f591ae35c21adc81d1ed2195c06f837d053e148a0c8c21704f641440c842ff903a3afc7b483bd005e195c33d83f50d2e1a942d1835b05fe0a7c006851685ff0c0c17f865286b7106c181835a87eb0ef4307881d008a11cc75f8f690cae19fc2108195053e106c22386b30d721b1c28b85c9068e0fd4594842f1a920aac6784195842e05640ca443f875206341a0443383c61532214c38505820d141d54421909a405c79343bd9e0a3e441de4407824e18a4376868a8807085c2bd41db804217e432b81db0ac90ef675c83bf008a00bc35c8fb507fe07c41de850d0ce225ba1dec6b3077a263c52e87e5024e3c6a1ffc0451c450fd609f834700010f360938962877f093475c43bd8d661a2c52e834d14350e7e503834d148d0e5e33f88f511d10e0e35c8a8d0a0e24121bfc2b90166034c15043778d664174286837686f71acc544850d12110dde35c8af286cb1ae43598f1106ca14344a4430190920c021bacab5013a26e21b2c6b915e618142e443558a0e2c4a19dc3bb05bd0c9e01380290b250c7e74c86131fed0aee15d8dfe8173372c05c431d835a15f218dc92d085e243a185c4eb08410bfe5908f5085bf08a45eb425384a63d62034c069147e19ac52940698cda19bc586405180d2014215dc2bb0a1e140c46d42bb91ba141c4dd42558c3a0ab2029c0530581094e7e28326849b0f7c2c5414d887e2b1208cc14d0231091e25985b8846f167c7598581169507fe570850b165d07d60b5857c834f00c40d3810909e906162938d36826712a40998184832f13bc1ba4185a02a3b820c1c37b0d6a2a1427f8a8c82f7292c2f08a4882e7197c33186b914a105b62e08fbe82c32f3c1324119823237940ba8d9a829b04640bd81851af504e609c8e4715c904e65798aa915dd03e607c8af0825b20b41448860823336a40b98e5a820317744a340df8d261dda058c5dd13a501161c1804510de3c3204ac737163901161c18f0d0e1212f432d8045188a14140028323063e1fac405824704a6192c322830b02721a247c8879f02c202c406f809502020f3423183bd083d04063078f910bfa1aa429b83a3071a2dcc22282d504be1b1c4ec849506ee05b413a817b046d02563278645080e17447f383a2808b3c347c880450cea0c940a6831b04aa09341238239023a0e0c78687090cb60c3c304811901be02540ff831d004a043c1d1839d01c204b42a083970aea10cc064855b091202ec08084631d9613e419d818313b2097c13a83550e9a254c0cb8fbf20ae1ad40bd8a2d1b15065e70d89d11c61060e0a381170d721acc78885ad1dfa0ffa096c383008a02540ff8025097a3c340a683a3073a1c24070867504aa091c08c824d103e0efc20f8409091215ec0fb8197028e060a04acf0d029a091c12a824d070612f429f8139025a02540ed8c3d0bfa0f6423041db8c1618da08cc37f02720462096cf0d029a091c09c80d7025a011412984bd0b1e07d20cbc9d920ae0b7c35a8ac515e226345a182bb1621060e35c840312dd01167868f911e1a0534123880b027209343808f0d029a091c405813904aa12f40c1869107060e8c1d5838d04f2094c09e810f005a0934304831b063a1c2432d8b4116e60e7c36a85bd008a0fd420e85491d9217542ba81970a96076c4ec825f0d8e0d9413a8299046e05ec83642378b9636ac312859a83b70e8c1c682fe808b0e0c786814d07460e7c2de870910162dcc36a824d048e2d0409c82550d22094c09e810b005a182418d831d0cb601147658fcd0cfa31dc2248463046e276412f86c704ea076c214817b128e234c487809d1a0910a614c8e6f0bd62b1211bd05f005e08dc35c86b3051d0d965788a5b131a2c9c1b28a7686ef12fc1bb44038d6629e44c78b291dae2bca17fc6b90d6629e44c78b2915e60d9452e404587063c340a6818307460eac1cf85bd0e12202c5b986d5049a091c5a0813904aa12f434881f7071a09e4129813d021e042c016860906360c7411c865b0baa3b9402282ff12ce110c2a5905706ee14f429486b5162a2bd43c5899086ef2bc452d853b13190bfe0858abf0d8e125423181db09420bfc4d985011f2e0b7a17fc11d0a7a19245628a5b164e1e5458842df962a2b245a38af50576264211bcdd51ba2)) (q (ReplayFast.packedGroup 6 0x10ac53c41fd80aa096a099c6870d6604cc814839f022e19fc13981fd0d76281456c897d138e29ac093823d0526160c3564273826640a41cf87750d7619fc5028ad912fa271c5818a6b047a10aa099c6870d661dd41cf81332052045c33f86bb163625f453581a5036e3752099c59502661dd421041919e6e04247f1416f860a0642099c13307060f4c18282731b4904ce76f81330cf605bc02e872105fd09663b48258873f01141cf42bd896a123a049c093011e0af21cfc19f11023c121cbc4b300610e26136827c87072efc2a284d88703200c1a88844830f061c27b841101c10786138867903c105de306817686ff1c7c1734347870a17ec384854120720eac2ba839d0ab60d1a1bbc6f71e110d1e06486131d310c2e04984c4860300ac18282691fc50b8e358855c85b73bac272806485ab183417142c9808a0f6477580650b86309c21642c384223fda0d5c63f177501fe33f8f091f22011403f86b303561aec1cf41ab835601fc35986f7072d01fe017804500fd0a062a083d91eb231ec1b5857d140216ec231407f8cfe3c240d582810a8a196435982c30bf60e142b282d701be0b2435c888100fd0b263ed895d13d2280c0d28bda8587388c7d586b30d7229747d189de850319fc78481ab0cfe1ae478881b90a1a1bdc4b741ab808a06ac2e4406b80d621da0d5c02f0d6606ac711834d13cd06ae359805d1c4606ac11c867f02fa0bd440986ac84130bdc43841ab84121ae464581aa8413017411c820914720bd44098aee844321e46d6419184d236920b7c43d02de06420f7c37f0581076e1e484c2832316dc83e417b822e05ea076c3851e320a1413e80c317e60adc28a83991bc1017678280ed008601740cc81910e55066610b872f0106066437a82d10501064602e80ed1916076c0c8888100860fb435986b90b92145c4c781ef04410a06041828085230dcc1d24221847a02746774191910242245f9819083c708641d441db80ba404c71140ed80ba404c076819f9c460d4482f419597ce1f0c39c40ed80ba03b48098043033e322c0ca419f80ba03b444090131916045c33f819f1c2d03b60ed80ec83c30b6c7e5815e83b7078402e81172026078c81c81db0732069c71186b30d72252458985070441078e0f0805d2026078c71186b30d72172428b880f131d069e29f867b087a0e4462083cf027600ac0128109034e11f42ad83c484433edc53c894909ba263a0f0c05d202604fc35984b906ee35620edc38520721c241cc828517e6021415b801d1fc9065635981e080ef085c0ca902f02aa01dc0a141d7a0721c24435822080bb00bc02e4173842e020c57540ed80861caa02ec0ed1916010c02e80ed03b601140eb86b911c221fc49c8173160e1d1c2838df483b714fc18041d781da1ae40d5c04503561acc03f41ab808a25ea076c0450616010c0d5830b07fe0d3407688810d7228d45178961133e0f24093823d1e4229c20d5c6b90e0d067e35c86b315e62b1c4c789df0792076a076c0450702067a02ec6b900ba2204022804301da25ec3598b4500ff14fc7da807f16aa29743a1873d05ea1eb41c440ed81da0174440837681db01744408045070203b20b9c9391302282c10f8a4a81db0174440804502e61a2c3f2873f0d661ae403fc9491436263c57b8a5c80bb01fc02e804519160e0203fc05d008a3ae41c08045042e0b5202ec30b068e017410b82c90106066457584eb09a610f43ff8291099e381c6f28e4d1ca600e407681aa80bb0c2c0f18e071a263d640eb853f008a310421e87ff0722156c539807f20920a4409d8d9b1ba23794729802500ba07ac10c80e11caa0b0c23787e71c710d1e72d830b008a010c6458346861701140cf82171d720b5604183c310f2066446a840306162baa130c6b30d7209820cfc04306ee011416a819e87031acc1cb417789961d04264904f027500a60148176869f14e41a742cd803a0b32179c4d305e50ba635382e886f71214276416f82de41f21b2c04f07f90b3601382cc86ab07ac2f6400f879e003a1a3c37b0fa20e0a0cfc6b3033e2b8a19cc0791cb5082618783c90b421ec43a38f3b04120f3418c42d58cfe1ae47da836484c30d544a442098d860c6425c847b042e1cba0f1c1ad191107864c28a0f022e2b8c35d84071662216c1c08751153d076e09386ca83af0f8c16a41d3879216820cfc985080e283a0b0c6b9068d04de29b8c68825f19ec0ad84b51ef904ae25484cc818b14fc26c829e808703140218f0480cf050c0cd404380ce09340218377077a019c0218751020f1ae409b404380ce09341de81070bf20e1420d82b906c201c42148a57008616347f2410780ce0114017838b04fa1de45a481d681eb09c407a40d587d60f5c06a406780ce0fd413083870a8e04ac2fc82c103c2041c0ed88ff1882074c1d541078a8e04bc10481e3020d04ae2a38067077a19fc0cf8f910fee23fc0b08c4107d60f5c095836101a9067e0978209033e011c0cd426187ea019c1de80450866110c47f84a90cf633a413086a70a72295c1d587d51efa03f419c827a88870114033843307ea0ef41c18ce9053d10fe29f8f270b8e36843a08f0688670fd46458570884312ac29c843288370e147c543f58cfe3c24033837b071721bc10b83738d4e15f20cfc5470ee502d61b980e10e4e3bbc05a819e86e7) (ReplayFast.packedGroup 6 0x14fc7c88143052203b40bb81790e8204ec0848341073a0f147ac87970912017c12f81170d66384c71c8e552016116a02fce3b1c2a3984727805f1cad03b603a85db1f220a4429f867504da09c4129807b04f20b6c09d843f01da017408583c516461db40c142538bb601d41388252852314fc6d0836b0c8612bc1f08301106909ce0b48263822e396a12dc48b083d05a62b081691cb1093e71c83930abe287c689423f8faa211a103c98911bd05de321838081cf183c2b0816904be397a03ac0e700ea05da0f0d05b0aa101d603a827101ce08647d6407581ce01d40bbc373075501d607382191f5a039c10c8675001601d43478085009a0dac12d407584d201d407383a1042219d400586e31ea60a1429f8207049e16740bb407581ce0a440f080e703c619d4005823f0d1e021400d815f00ea368412dcf530dc508fe33a903914ae08fc1a0827b02be00ac00d825a847f002c13482078dc63d4c142825b204621b20ebc46d0832185c726847f1cc1039e33a800b04ca039c0de838707461b8c2d8867904e20c04813800b1c220e641ce83251c6e0b1c13182b50e6a075c394804b1041075e7088e37058e32a413d80ef05ce0a8c762889f1a01039e33a826500160c940eb87291a22081c1ce83992106378c073823f0b6219e413883011c2209cc1518e37058e0dfa139c00b064a0a5c7138863056a1cd41fd8e36847f0994371420784ca002c0f086e283af19d4132800b118e1b8a096c12d1169002e0d180450015066e21a8de71bda18846ee41959f2201e20c1c25f0c1e27642a882930d8e181c7ca415182c210e207dc38501f61dfa03bd07d080a04c2005c00b00ee22042ed400b80ee065400582510bf205441fb9085071219040c141958bb601dc00581950a8605fa0cac077001606542ed81998bf20e140eb82b2832b176c00580770a8205fe2fc82510cae0acc37986ef1d55002e0058675047e05fa0c1c2b302220a820bfc1951685031629f87a30c1a0f5c26440778332176c10b80c51f22136c0b7817f01ea01da062c5db0332031410381830496066a0c1c5db1f22176c0cc80c5040e322c15e8183008608e410b872f191619fc2cb86b30d7209ca15ec5db0dee0662103c5db033203140058c8b0dd6066e10b8f910dee020c1c14199833e03120caca0b06a224e20c3c20701c104de18382bc81eb14fc26b40c58bb6061c3468f9107160314125839f01ea04dc0cd87a5087204fc7ca87790002154412f89d9013a29840d28198818b3e443468245018a066c21c813f077a0ab42a88195079a000405c825f0c1e3e541d28d2c879b276404e83c3898e2b121decf91048a03140cd813f0d1a10e432b85410bee21340ca825f0c1e06dc6968f950aa20e960d282928717061c346800b06db175c5a3432d90620cb20ccc9f114c22b044d88ac305ee21920c3c5db06c6061c1258345042e06621a2c24b068a3e441a343458cae0d121a3c675087204fc196834713c22644564809d00020b947978284868f19d433282ad0d6a2c444a38a19169a2bc453b834716a50cb619685f707b6214c749418786c619d42ed800b16860db410b8f910106322c0c3436d8cea002c11fc6b5047d0d8e33a8f98868f36cc24d858510710d1633c88cf04e216247ae836d0e3108fe11f8a0e848b09c42c486790cae3d741b683631c3e122c6748723076a169c4e780c2847f24f41a88b4683230f541f4865c82f319e40c841438ca20c14183874109960b8c09d40918002149c1558d408017068c005406b92aa047c46f400b8bb63e4433a85db02860244005806a8167069436e400b808a385c2a8800b018e047c836400b8aa240e41cc8293008a385c4f981f70d8e002c78880b304063c7c3a283c707921c140e680970b86131c0a640b3870a40e41c689f303ee011470b83990526002c788813f0d8e160c11c823f016617ec1a3838a81671b1c0228e1705ee0a8c674825f0c1e05e46b78d4d050e0a2c313877b056e2fcc64d400b8d8e160c81c83990526011470b800b0472091412782030c1a1d0c3d688431d65002e1c2870913e640e4674853f0d8e011470b839905260bdc1c6838504be002c0bc859d050e0adc059834509a10e2e16082b9012e0a1c5d287590eba1e3c38281cd11a620244bb406b8cea050c0228091055a385c1c5806a855b356c33d819680d7385c4ec823d0d8e01ac149820305121d0c39e872d0f8a08ec1568f81174a188c3578b5885270e9453d406b9c2e276411e86c70b0601ac14983a58d6a29da1cfc67b026e1d52058c0b113b90e2e06386b51296047c4c841fb938a237c0fd8954826b0b8c09a83e120e10a7e12d827c834f01140d38ca30722088409d406b93c22d5c4c88a1d00d629ea0d3cf91034e0a7a1c0c64d0ca21c62110c30702120e2a0cdc217008a136c7c880768287050c2ed82170cea011437881999f22020c0c3c1990442066a0bfc67902b205fc0c3406b847a01aa0b5ca190bba284a0a1cc8b0bb504ce11982b8812304cc04880450d660e02048c3a5073e04cc3438019008a201410b80911e4e00941de814302d50ef602280911e4e20143fa86b90b2a0064013825b012220a441e8891102e217411e81a51b6d0e964198133808a04cc0cf438b84e23cda099c045071604ca0c3ce83030d0e0e02e8221078509ce788898f1626)))) (q (q (ReplayFast.packedGroup 6 0x76433482f31629076670b828b03b1003e34780fd0faa132413c80e501ce073c0078267045a03847578b730745049634882bb0532277403f89c881cf37bc185823481cb01240228651045e04340a0830d027622241be863301ca039c34781a305c5039e024810d028204ec2a383a9024a039c00781dc84c30e34145417b827e012416d4107820e05ec645826082f70a04281817a85031aec3598b0282f71acc35c8b3a81f30b2414040f7817a04040228163023e1e4c15540bd820201140b1811f017a03e435c80f7042217620a4c1490bc60b344454149859e05ec0a48b04859f177c2f0817b059b05241dc40f9820201140b1812301f203dc64484408557423c4c1429b8006019407cc2ab01f2206c03f85e115b90406080893f126e178c0cc413d82162f8c0e7813c81d7267403f89a080830b3c01788768077000c234860f1cce39c47328471177a0ebc3b78b670ed61e140758569053612ec1e5804100761bea075c7e1092232b407586f8853723f4739428b85ea0cba027cbf3009e04fc16d872880a30f9402884e300aa08fe11f84d083ff0d4414d41e78cb21592034c80100d1075e01582cc838307040ff404384a2075c02141cb8d22161a09ac4a9194615dc1c88c7f157613d204dc4a90269026621781a51f7a2b4c37281e70e861cf43a287c50f3a08ec3828e810a3e303c0e5862d094a129c145828d013602642f78481086d0b1e17b823d0d861d0c39e87c504761fe43578e02857b1acc52642b58bba0662156c8df1332048c4dc42ab822e206a150c9a90386299c47d8149144500d601a803b1a310a7e00585128537002c1a58a4283bb1ca434781dc852f150416b429187be14fc4fd8055047d09ee1ba809d17bd09d66a98323087109ce18d894484db243c82a88d284d314cc2b54253897a14fc77a8c3c82cf059c1294263801601fc470419f833e094c34889470d22067c129906c833f01140cf425988721f72129c04504a61a4412c834b14321a44129825906963a7212cc2530d22002c14d4253808a0d440058ec683b3128c0bc419b8cae0e520b5c00b00fd058e3cc816a81df03bc73a8039121904560c681d902c6045477f40db8336036c69a424f86e23f92115c045027504f609f813d00aa08aa0f5c48d01c1062e0848049031607aa020c3b10082114c12c424588c629a4172410182022b5449d41018bbe040211fc13f0276043c264404b808a012a109c6e7086102860758493014107ae022814083d307dc1d441e597522e9c35441d78cae17e40dc825120e60e14354845f058106e6323908483332d3435a8b50830b215403f843882d705ac5064091812206120cbc01d20c5060e0058707168505fe3de85e682f3296c03f8a4a82ef000c6ae41719c1238ec1558d1482bf3b7437241538512215c37241478b12048609080428287016402940f7822e01fa04ac0950a9e2c2203ac65700e903b620686770425039e1b78e8c812b153c04a40b580360fca03ac5f71d09017e74d8d4680b7341c67c835f1045012e00580110096176c125805f00b60d12031c1e50085017e7c882dd0331012e0058063016a012c02dcf9100e9012e05a801100c6045c02d800b01ce017c02590491bc9039e021827b07ca1ca430040b5801619d40318117016901d609f814680c7004402d8063001619d403a805f04fa012c64440759ea63e4409f84391ab1018e33a82650cea002c122834280bf0a0c02dc01104d209c402d827900be01ec04081e50086018c2ed8f9103320d1a031c1e5008619d4005824b07be183411f806302a6039c085903c80bf09e4138867500161ca484382ad1692017c7a98e5b1fb6045c4cc89bf1352237c4b589b880bf421c156867500160efc307825f1c5609d477b8a2c80b7004433a800b00be016c076813f00ea045c7c8833880eb19d40ca807480b7017c33a800b00b63d4c09f8f9100ea045c19c407584e219d403a405b8cea002c1b18117016a3e4400580110cea09c41b18117016a14fc0bf81971646017c13681d7001632ac02d8e29064a38e42f8814501de0b146cd8dd103d60d5412785bb02e102d61328e5a80bf09c413680110cea002c02f82d301ee050c08b8d5d0672057c1088b5d06561cbc05a415f801619d408b833904da235c19680430eea3b14797855e82870d1433a800b00f20d0a07bc01100be03b633a824b1e11017e33a800b00be3d4c13186751ea609c403ac00b0685017e008805f0a7e09a414282570dd1017e33a800b04ca319413940118bb6017c076815f00ea176c02f801102ee0e7404080e108da154c2b4867500163e440a3800b087234fc6a38d57058e03dc0a182a305ce1cec3c48bad1ab9050e0058d471aae03dc69f839d064a0b94000827d02863b1410e8d4306921194536415f82ee004403a807b20720d040af802b053d05de141801180be176c03a801101db3e4409f401184da09a42b48675001600440408f9101c211b4076839902a2050e6a38d571aba03dc3128bad0f0e1b24178904b05462d046a1401184e219d400580ed07320b447c880110286051e0b081471ab1050e21c8941123623ec49d88e7124a126c17b81e90dc903b60a1814701d9050e037826d0cea10e40058d590cea295c6a383c51aae1e5c7df86211abd03b608b806f001606e202fc5db0ad201d433a800b0cb2) (q (ReplayFast.packedGroup 6 0x1a5c3238699057e1d842648741003618dc053839d01c210242788bb5017500960118025004f191c2604025804612a4520815b20262efc00a867b070a196473f8357004e00a404d83dd067e3b3c3a08f270d460092014c023095229040ad82d92026006406c87f502763e442b14027870a310462686a307c20afc01840238046328c0134023803a1a3400a867b0952134c32c80230d2e212c014827d1dd200b42c98f1d0776000c01d84690c1e39ac732844d1ce100b600e80230bf612a400a86970cb239fc392851c80531964254867b002a007401186970bf61a8c1e08f4b0991008e1c2874f0046004c21e80278d1a3daa009c385057e005433d84a909ee18ac1da8fd906c212a432c884b07ba0cd40094023870a0afc00e80150cf612a432c815b0046015c1b083bb07e200c411980af008a006a012c13303dd008e7c183850e9e007e0ad822a803b0e142fc81b904a20afc00e815b01aa16ba00ec0150372212c43e82fc8037004c09d40178b260b7c099401593e60c141818015002e0e1425485fb015a052c02a82c0802f007c00c838509521d043518547028604ac6268b3703dd0056183830505f6068c0188015194603d410880e2802b192c1c2859d0606005483d8bd505fe086c20b80fa802b068c182830700620c0c17d864b070a12a435184d7002e18c40d9813b1d5200541a9876309f5005e0d18305041a192c1c283070062193c33d84a90cb20e8c19e839d00523df200ac3370745003e1e78c4c800b00540098005026e19ec25a815b09ea1f6c00d802500564034007841d022206dc292856d0a56005c1ce8531050a00742d286571fa90076015881f204617ec0558466802f056c1838c54802b004c6518c65025d004e00a815b096a29040098017008a04fc32c83df0cf60c1c25a802d06c20b7a00bc01502b619ec806841d050900561108154802700ac012802d0262005475f80b5002617dc60081548027006c012802b06c2004a00ac4b502b619ec1898025060e30c41ce87108027195c0c885a50181003e204900d072e13da004c00904f21454009801d045e099c00782b914de0adc0618f3d03a234ca007c19f002a003c02282790d22005c03f802300ba3e440138d59017a396a013c5091a4a053a011c07f004633841ec81ca804701fc3488023030a02f47c885091cb5008e6ae8d590202143414d4017802a1454007804504f21a4400b802300ca009c6ae8d471a8634ec1528510804f03dc1568e071c720a9471440238e52000c0118176802f005428a8009001e011413c825d0d22011c00b80f7004700346898e391c523b0c46f8999058a047c04f40178332024407589990cda09841d140158026099c1188027003a0024007804504f21a447a481d702421a8c79e8023033203f40708085049a067c3d99083087209d43cb8d5d0b6a357a009c4e10013003c02282790d221a94353838706fa27941c28b23007a012413b805b033e0024026807b0b5e06140bb400985c2034c13c80850012018c21c825f1abd0026172803f030a002400a80130002351c6a18d5f1a76005c074828d1cf5012601e838506fa2c8c1c382e50d4a003c02282790d220074015821d0aaa00fc04280fd00da0574001800d0232013c0df88c8807f0b9402480010122013c69d8d471a86357401f83fb0e6a1c5c01780b104850126172818505b6017407b800d00d6266201ec26b001e1a9c4f2805b070a0df4591804504f209bc01e85cd0091016e268804d0dd101263528c01070a0e1c1728691030a024407580490752013c6ac8487129d01261c289e50d2203f41d081eb022a13cc4d98d591ac20ca4691403d84f21a94600826f070a0df4591838705ca2794353800f008a1a4401e80fd0092013437481850122420c0cf818713663562024c3a101fa0e141c382e50d4e1a9434884d1030a0244024908301923a642c8805d136101261c2804900fe098c6a789cc80930a7c6a789e0807b09e43528c01070a0df4591838705ca1a9c00780450d2200f4268818500020244024404f84c60a7a024c4d108d615f402e826d01a207ec06d403d84f21a94600838506fa2c8c1c382e513ca1a9c00780450d2201342be86e9030a02444a78d591ae200bc14f400f801e0ea411380a91e7a211c0728049008a09e434880690d360e1c1be838505d208fc0cb804f1682088c01182010b8a15f41208c01024a33d40e1826500b605ec150803d02ce05d40678cf91bae14646ec403d928e081c01e85be80d3003c1d5405b82f60172007c0e50092047402282790d22062407e868f06ca003c24c810f0446050409d858b095212b41c38f91039e039c018826b04ce08b40708eaf056e096c09282b700d2070c0068163020205240b382a1033205c437282f70b662dd2007c0450d1e0d940c480e504f21a44007869b0d421a9c1c3837d070a0ba41d084c9032e05ec02e8be31646093401180951482171415080ff033e016a07fc29f11be26844ee8413137d0256591805d04ee0b840cf80951352272c05880fe812b01740cc800d02e20aac55c85b5013a342a007c0450d1e06240248279001e2f0c09e904503aa00ac2708f910d2229040ca86910a9a15840b4814700fe098c04a8e5882d3067c0b4400f84f201143478189023a09743488eeb049a003c0cb805d07460e341008a41033e) (ReplayFast.packedGroup 6 0xec5b58311001a0a8c01f803b18f200d464785cd18c2011c2d88c4702ce01cc36786d111ee0bb482c87cf18da0eb4003845d007a2e1a01ac2cb0c420bac39a81a900e6059c623400d84d600fc01d869f0cae1a8432a86590d3a196c024800d0b9a31e464782cb08ea188401c8bef2046227c0fe8c47006a314c5c3846b03ca060c3bd8453014205ac13d40398072195432d86211b9e0b2c32b877b17ee08f436c8b430f121aec17c400d80920c44135803f007616c432b865b18f2318479f804708e217fc1e3902314aa2fbc01c8bf70d9e1b4447b871520b231b422e8b49182e003407787ab0485012601d8b6a808f108c25e403f986600ee01d84bd03461a841378c1d007e00c4205820b01c100fe01d8b61185212f42118c2108e203c42d88c1d02ce02fc03983ad000e0ecc3688c2505da11745bd803d8cae196432d826b050a408c4ff82a30896028a01dc5b10cae196432d803b062200f430e862518fa173462c84bd084609ac1428c3f2046059c15183f90d9e1b4447b82ed20b2319c1db845d13fe1f2c5c1403d807e0b2c2d8803b007a09c461f804718961ed43df85cd11ee1b6461c8bb3000e1f3a01fc5b1007609c401f40478b62011a01fc311007e011e2f3807f0bc900fe3dc88e2807b195c32a865b02ce060c1fc816b02fe1b5a01dc4bd16ca18945b481a30caa19642138f71081605b427e887504de0382018c65b02ce195c32a826320ad008e67c802302ca33fa016c3c708a100ae43c806680531c8c0418878803719fc78487750d72045c00586b3003600a42008f91036e0a3c6e840298d72045c005802880371ae408b800b003600a67db81070d15006e35986b91292006c2868f91034e2bca00dc11700161acc35c89490d160114711802915e6328c1c8843d1f22006a014c1230c51005600a80cc803f007c62140278d6a009650b86911655008e67c81bb055237e200fc0a5172d0046080821301960ad40e04005808a0014008401d803a38ec3128e56803b186c30e8e34803309540a9401793e2256c04e8998802b005435986b911810056348801f103222cc45d80251056005443d801d0112021c0458c130e061cb43e285f3055d005600f8819004a20ac45980170046229c32b801901120234043808b0a7e094c426883f10be0da43ad872d0f021f1400a82b107a217d2012c023114e195c00c8017011202341c280df112600943d080270a42147c43d849f0a9614fc1298885035604d2012c8bb1166023404587c70049008e00c88b3002e30343e487c70ebe008c41583850052009c42f887b0d2a079a011c023003900a61c2808901160d9c1c683a2804f007c40c80170112023404387050f42304c605883f1126196c06f4025985e2312011c0870116304200fcf91002d0076022883e802f1a4400b4019808a072200bc8c50d6e228200ac3c7011a021c0458dbb114e115c1f2887280272e7c5c986211755003e00c84b680130014004884f05b2004c0d884a901da31942b18ea913e5002600e8c41008a004c00b83e1001e04ec085810d000a1a34004807f07be0f1c5df8385069e00541ae828704be007c3e08f810d8d007e03f81990f4e1cf452785cf0202058c847821f02f100560cb811d0332007c11c81ef03921b1c00a8a4f0b9e2ae40b1908f164e22e453b819f0131005612f86c70f4e1ec43e08747054e00541498e1704e610bc0ff86e4803f08dc3d887470526080c70b401d8a7e1472007c68d0f25002600b83df0d1a0a7400b83df0d1a01141f08013001e001432c8ca30a7e15d47c8813b03da3f3427480090e560662004c60f033e109c0048268802f10f4786401592d227c4487821f1461004e041842500262f3c76f8083070a1a8c0498c4d025222b4095847906120fba009d039166a004c20e840d09520f3c00780050cb2005400b82290ce60d6a00bc4a906421c4c018401581ae219a009c30b000a2efc76f840900260f3c2548321070a18f400a82d5026200c435181570236093c15c4015977e12a419083cf0c7a107468d800f0cb200ac14a8379036a28ac13f40139386300c30c82b6801f2efc002800f1dbe15fc338400f800a1a5431b8b730c7e12a432586470ec203b45c680ba800b12f40028637004e182a002c4bd002a00740028013001e0f3c02c867b09521964114833b1482056c36d80dd01ae1854081400f979e31347c1869900aa212c00784a9003e2902009c01d002a41f483c84890026005c20780230d2e1a4c2b189af0e4a116418f4023a0fa12a432c87651b49005e83c907d0912196426c84150d32228a009d07920fa12240ac8005003a005433d84a90cb22efc520840505be191c34986990c6e1d842b181f50209001600e80150cf612a432c802302b200940098a41000a005c0b78076804b008c0ac80150cf60e142548659189a13243518699057e0ae412382330261004e009802320fa00741c28b95209e13541da84d700621a8c0294013804605642548bbf0bf608545ce83e70025005e0478327040a194a007c04503d9001600e80150cf60e1425486591882003c626877d13c61a8c34c83e1000a0afc36f80168047008c00e80150cf60e142548659004a00a4425802d1882003c3518016805b00a40118015004a00744258327202607b404d823104f900a601290130046005433d83850952))) (q (q (ReplayFast.packedGroup 6 0xf418a4009808a1a44002800f0012385a007c025038a02ea004c0050a821a447c88083008a059c01c800f002a1a541be839b0e1201d406486c7038a000c00480e10912005c1e3808d1e71005e1228046802b0e3401e83150e7a08ec03c85a91c061b1a007c38d00721dd400740058d22020c02281670072001410c870913e60ea41be838d1c2e003e2d4807902be0a2436340058d2201140028e168013020c0b385e9001e017a002c6910106059c00b838d1f2200e400a89f303ee15cc0e280bb0336008c3a1873d0e8a1eb43a4870500fa00140e681e0800b025c00186c7008a020c0b3801d000a355c22784531aaa40ec6a84005810617a40228167027e038c1bd800508a200d47a582f510b20024034401d80be007409f879b06f600b2011c039194a027c1cc8094802b1a44022808302ce005c7c88039016e16a40f0807d013a000467f8023001e03cc0fb81f90c220eac68a837d0596187c04f82ef00d61d0c39880150f02301422a40239f2202dc2d481e100fa027467f854b0072008c2468489011610ec0d08d151a16018400a8d0e80473e4405b80390c32008c11c8319003f1d1438280990399005e7c88045007240e41d48a57018602dc0fb801f002e016c050c1e1013316a404e807c80830264020409f80721b9403c405b99fe343c313805b007e3d7c0e640179b9e005c67f86271a1d026e0f08fbd00f1004e00180131c2e1b1c2d482c700f1026604e8042812b00d435a804880df011470b403980de12f2017c039024e00ba037c0451f2201bc08e86910ade0542049c54b0123146c363408f81123cb2037c53f0afa3e4402282170d2201bc04186b50072047c017408d847a16a2003c52f000d022e2ac80068113155c00340878a6e001a042c4b1000d0166349800680773c3c02c838f007500f617b82f50079000e001836c8027000c00940178006005a041c00320ad0206001825880ff000c0cc407d80060f0a03dc003025901e6001829280ef000c7cd407380060532037c003018d01b6001825e80d7000c45c406980062c42033c003147d01960018a6680c7000c518405d80062b1202dc003131901660018a3680af000c4dc405580062772029c00316b1013e0018ac8809b000c58a40498006297a021c00314c1010600189a8807f000c53b403d8006288a01dc00314c500e60018a1c806b000c52d402f80062642015c003137d009e7668ca4803714d4001c01b0006009c25e87b31e1a27f41254027897a000c00d83df184e000c00d804500c60a44782401b8036010c001401b9e0a1acc017801b03e2000c1ff8045004e1ae44618775006a29747da82390492095c79d87470fd21a2c28684bd12923e44041802a80371ae4001801b006a08e40f883ff004e3ed452e89df041229e4795873d0e8e08ec3f4802f16aa1a2c701850d071a1bd44a4401b83e20ffc013801b0fca1cfc35c8a7905ee3f1c4c789df0e3a2d54701838d00dd00d603184bc8053150400f400380061caa013c0450cfe009c1a68e16804f002c00182bd001612f40cf808300c6095c1248027037a068c015817c804f009c01480348057085c062802a806b002c4124029a052067a013c67f069a009c7c88a04804f0d347a64019842e00a2001c16b0032000c01a8595004e017401c807e804f08e4022802f00fe006c3f287a90e7e009a01cc361061640a4002401980fe07c400d87e50f52045c001867f0032074c11c879300b900662e48003897a19fc1bb803500320d84001401987fe01fc00d87e50e7e00d478280190dca1ae4359801114f1006600c83ff061e058201ac0350a2d00de2968006806b01fc08b800b00361f940f983fe8063360c003402783020102012c5fb0a820092001c00313d500960018eaa803f000c426401980320cc477540199e1203e41618f0880272d6453d8a1d168e27845ab85830dca1d0c39682f7047a00640d7401180060a5a003c027000d00361e4882f03b5001e3488b270d660092001c4bd000e020c0088003001a1a7c31c86a10caa196432d8013027e3e7420f801f1e2e102c01b8333041e01e200fc4bd000e003404180311896000c32c84bd000e020c32a825f0272064c2868c33132a31e2009c007097a020c00686550cb2000c00f84d302da004c0ef8079031e02040088657083e1224070803701ee323c619862118f1007e00384bd010600c400f4011800e12f4006841d1e7e000c34f86350d42195432c869d0c76020c01a84d309ee02940c58bab173607940c98010806b001c25e80830062003400186550cb205b400e8c468007003400386570c7218d432a865b190e30b401c8c85000618742e885d3006a09e46288bed188616640c14039800e020c0188c42806f003431c86351fdd00462da8198801b1a84006803110de004400680310016001c31a86a10caa196431d807d006e2a041d180a9119618440c684f4806f0034018800700fa002c4658011001a00c400386a1074602a4308868f031a1b546408ba31782122c01b84df18b9004600680390061003600684bd000e020c6218c47000e195c32a86590cb618ec03c84d3003e41140848a41002100e60418006806b001c32b8659137900360d180070d3e1a842be857501fa18441d1400785060a14003800d0016311c01786550c1e097c625400d844a001c35084e6800f) (ReplayFast.packedGroup 5 0x25ac37b80828003011478480091b9e3c2401c8f1100ba0154000862f0006020c0b38f33062a01a439e8745001e1e74382803f001a180c0f0809318fd000e78482170002000c2f48013097a3e847c884970031004e1ac807f0b0a1b1a000cf09002608e400086710979004e6e7801305ee0bd401f87750069004e02e8f111b9e3c2401c8053062e1cf43ce801300d2003c006803f093a3ffc35580908027126c33386c4801b021c0448f2d18fe0c7400940039e1200e4788805d000601cc01080451b9e01dc0068f2118e100860048f08802f049c00b400d87920c5c79087450f220032007c00f1e11007e0178f0e80132204004401d86d21b1a00bc49b098500560008f088027028404040118dee0002007c7cd0001001e6458000800b3c3c3c5808302e612f2000c039008a1a440418167000a002400b80150042008c000838d003a007c00383a703ee0264015819d004e0252003c691010600140048017002a00840118001071a007400f80870d8e059c01c800f0e7a1d1411d87050f22004401d8db30026021401b8113000d0076363816703c6295c05b801d00da183c04c8d14803f00041c680230d22008400b80150012020c0b38039003e003c3a2870503d23b8c02081cc803f0e341d381f7012a00e400f8ca48003008c3488021002e00540048005010600043ba80250e8a1c1401c8099039a07dc2bd4025843e0252000c0230d22005c00a808302ce00940118021002e005402280090d22001401c80870052010401580b9028a0002015c087006202040d6857880530164363808302ce1b9417b8ad302be1cf40ce807b051208ec018800700ae0214799804b0025009604f873d047602cc03c40238d2201ba010c0051e0500761388775007216a404f80790e7a0a2411d815f181e0e340ce81a51f9e001a00bc00518fd005634881e0801300243488f9103c1002600480051eb1004629f8005007200c40ce8c6b038d002602286911c2e3e440418167007204fc00480150dca329400b80110836018a00bc03900862e640124015808a385c3a287050e7a08ec1c2803900fa00940088059002a01e2004c691010600147c88045027e0e140b38039207227cc5cc81f7003a00843a280090e0a021c0e38071033a000c0038499002d008602280231c2d00760228e170e7a008a004c7c1003a000c0048016803b0acc01082870d8e01b474340178e8a1e440ed8f10802b02cc5e88ee28027019c015804d00660192004c49d1e21001602286910106059c01c8f91000a150400490390752030c1d181f700521a6c44a806f002a02240258013007a01447888f330035005601c809a801f)) (q (ReplayFast.packedGroup 2 0x13a001c0011e12000c35a8015042e002c024879303c2021c008804d1f260012001c0010d6a00543c9830f00423c4478481e1003e16a47e387450e0a1e44001807d0c06004400d8017078e309c25e4011810e023a001c54100060134796854b09060222000c0011e11003611d81a50039000600880008007) (ReplayFast.packedGroup 1 0x6910002001c7844001808a000c70680008007000c00780788007000435a80150f260c3c78481e1003e085c00485a90006003437f86031fee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25352 : (runProg 6 (evenMask 217) (s25352,get4 s25352 0) p25352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h36 h64 h79 h84 h88 h92 h96 h104 h108 h116 h117 h120 h127
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s25352 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4039 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z782 u32 32),(R Z5393 u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1791,(R Z6436 u108 108),Z1791,Z1791⟩,⟨Z2826,(R (R Z7520 u88 88) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u84 Z186 84),Z4596,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5663 u36 36),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1997 7),(R Z6690 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u64 Z3076 64)⟩,⟨⟨Z387,(R Z4841 u36 36),Z387,Z387⟩,⟨(R u121 Z1271 121),Z5800,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,(R (R Z6988 u88 88) u108 108),Z2246,Z2246⟩,Z3454⟩,⟨⟨Z562,(R Z5044 u120 120),Z562,Z562⟩,⟨(R u126 Z1535 126),Z6080,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),(R Z7227 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4221,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z5428 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6506 u88 88),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2888,(R (R Z7641 u88 88) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z269,Z4667,Z269,Z269⟩,⟨(R Z1075 u117 117),(R (R Z5698 u36 36) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2097 57),(R Z6762 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3206 126)⟩,⟨⟨Z453,Z4870,Z453,Z453⟩,⟨Z1339,(R Z5829 u120 120),Z1339,Z1339⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7043 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3505⟩,⟨⟨Z603,Z5220,Z603,Z603⟩,⟨(R u96 Z1635 96),(R Z6152 u104 104),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7264,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4308,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),(R Z5484 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1919,(R (R Z6552 u92 92) u104 104),Z1919,Z1919⟩,⟨(R u121 Z2955 121),(R (R Z7729 u88 88) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4727 u120 120) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u88 88),Z5745,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6893,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3319⟩,⟨⟨Z490,Z4896,Z490,Z490⟩,⟨(R Z1388 u92 92),(R (R Z5859 u117 117) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2388 126),(R Z7107 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3566⟩,⟨⟨Z654,(R Z5288 u117 117),Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z6218 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,(R Z7339 u108 108),Z2635,Z2635⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4416,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5540,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1971 u104 104),(R Z6646 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3021 57),(R (R Z7768 u92 92) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4793,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1174 71),Z5777,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z6922 u92 92),Z2212,Z2212⟩,Z3382⟩,⟨⟨Z543,(R Z4963 u120 120),Z543,Z543⟩,⟨Z1464,(R Z5986 u88 88),Z1464,Z1464⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z7141 u108 108),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3606⟩,⟨⟨Z704,(R Z5312 u127 127),Z704,Z704⟩,⟨Z1753,Z6338,Z1753,Z1753⟩,⟨Z2671,(R Z7444 u92 92),Z2671,Z2671⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4068,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u96 Z796 96),Z5403,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1796,(R Z6452 u88 88),Z1796,Z1796⟩,⟨Z2839,(R Z7530 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4620 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R (R Z5671 u36 36) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z6700 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3091⟩,⟨⟨(R u65 Z415 65),(R (R Z4848 u36 36) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5806 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6993 u92 92),Z2254,Z2254⟩,Z3469⟩,⟨⟨Z573,Z5049,Z573,Z573⟩,⟨(R u126 Z1544 126),Z6100,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),Z7235,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4244 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z5447 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z6514 u88 88) u104 104),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u57 Z2940 57),(R (R Z7650 u92 92) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,Z4703,Z288,Z288⟩,⟨Z1082,(R (R (R Z5702 u36 36) u117 117) u120 120),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R (R Z6844 u92 92) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z470,(R Z4879 u117 117),Z470,Z470⟩,⟨Z1347,(R (R Z5836 u120 120) u127 127),Z1347,Z1347⟩,⟨Z2334,Z7059,Z2334,Z2334⟩,Z3521⟩,⟨⟨Z621,Z5233,Z621,Z621⟩,⟨(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R Z6164 u116 116),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128)⟩,⟨(R Z2608 u116 116),(R (R Z7288 u108 108) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),Z5494,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1923 u117 117),(R (R Z6564 u92 92) u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2959 121),(R Z7742 u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4734,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5752 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u108 108),(R Z6897 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3324⟩,⟨⟨Z503,(R (R Z4902 u120 120) u127 127),Z503,Z503⟩,⟨(R Z1392 u92 92),(R (R Z5863 u117 117) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2394 126),(R Z7122 u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3572⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5300 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1729,Z6240,Z1729,Z1729⟩,⟨Z2656,(R (R Z7343 u88 88) u92 92),Z2656,Z2656⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4488 u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R Z5563 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1975,(R Z6656 u104 104),Z1975,Z1975⟩,⟨(R u57 Z3031 57),(R Z7839 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4798 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5781,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2232,(R Z6936 u92 92),Z2232,Z2232⟩,Z3388⟩,⟨⟨Z547,Z5010,Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6014 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,(R Z7158 u104 104),Z2454,Z2454⟩,Z3632⟩,⟨⟨(R u7 Z714 7),(R Z5339 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R Z6364 u92 92),Z1757,Z1757⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7482 u104 104),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4096,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z800 96),(R Z5409 u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1808,(R Z6476 u104 104),Z1808,Z1808⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7593 u92 92) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4640 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R (R Z5679 u36 36) u127 127),Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R Z6712 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4859,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R Z5814 u120 120),Z1302,Z1302⟩,⟨(R Z2266 u36 36),(R (R Z6997 u92 92) u108 108),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3475⟩,⟨⟨(R Z593 u92 92),(R Z5056 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1574 u32 32),Z6124,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2548 121),(R (R Z7243 u88 88) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4252 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z5462,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z6524 u88 88),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z7684 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R (R Z4712 u117 117) u120 120),Z294,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5707 u36 36) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6885,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3231⟩,⟨⟨Z481,Z4884,Z481,Z481⟩,⟨Z1364,(R Z5842 u127 127),Z1364,Z1364⟩,⟨Z2345,(R Z7072 u92 92),Z2345,Z2345⟩,Z3545⟩,⟨⟨Z644,Z5266,Z644,Z644⟩,⟨(R u1 Z1666 1),Z6180,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7298,Z2613,Z2613⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4356 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R Z5500 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1931,(R Z6614 u108 108),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R (R Z7754 u92 92) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4748 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5760 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u108 108),Z6903,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3352⟩,⟨⟨Z518,Z4929,Z518,Z518⟩,⟨Z1410,(R Z5868 u127 127),Z1410,Z1410⟩,⟨Z2407,(R Z7129 u92 92),Z2407,Z2407⟩,Z3585⟩,⟨⟨Z680,(R Z5304 u120 120),Z680,Z680⟩,⟨Z1741,(R Z6256 u92 92),Z1741,Z1741⟩,⟨(R Z2660 u116 116),(R (R Z7360 u92 92) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4541 u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R Z5580 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),Z6672,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),(R (R Z7848 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4809 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5786 u120 120),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2236 u108 108),Z6953,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3425⟩,⟨⟨Z551,(R Z5020 u127 127),Z551,Z551⟩,⟨Z1487,Z6032,Z1487,Z1487⟩,⟨(R u64 Z2474 64),(R (R Z7168 u108 108) u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),Z5371,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,Z6400,Z1761,Z1761⟩,⟨(R (R Z2741 u54 54) u61 61),Z7506,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4115,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z804 96),(R Z5415 u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1816,(R Z6488 u116 116),Z1816,Z1816⟩,⟨(R (R Z2877 u117 117) u127 127),Z7604,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z262,(R Z4648 u127 127),Z262,Z262⟩,⟨(R Z1071 u117 117),(R Z5693 u36 36),(R Z1071 u117 117),(R Z1071 u117 117)⟩,⟨Z2083,(R Z6744 u108 108),Z2083,Z2083⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z431 65),(R Z4865 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5821,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2313,(R Z7014 u116 116),Z2313,Z2313⟩,Z3498⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5206,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u96 Z1580 96),(R Z6132 u92 92),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2576,(R (R Z7253 u92 92) u108 108),Z2576,Z2576⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4288,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R Z5472 u127 127),Z864,Z864⟩,⟨Z1897,(R Z6542 u92 92),Z1897,Z1897⟩,⟨(R u121 Z2951 121),(R (R (R Z7695 u88 88) u92 92) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,(R Z4721 u120 120),Z298,Z298⟩,⟨(R Z1124 u88 88),Z5738,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2131,Z6889,Z2131,Z2131⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z486,(R Z4891 u120 120),Z486,Z486⟩,⟨Z1384,(R Z5850 u120 120),Z1384,Z1384⟩,⟨(R u126 Z2380 126),(R Z7084 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3550⟩,⟨⟨Z650,Z5275,Z650,Z650⟩,⟨(R u65 Z1694 65),(R Z6196 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z7320,Z2623,Z2623⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,(R (R Z5505 u117 117) u127 127),Z908,Z908⟩,⟨Z1955,(R Z6634 u104 104),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7763 u92 92) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4774,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5772,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z6911,Z2198,Z2198⟩,Z3359⟩,⟨⟨Z529,(R Z4949 u120 120),Z529,Z529⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R Z5872 u120 120) u127 127),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2429,(R (R Z7133 u92 92) u108 108),Z2429,Z2429⟩,Z3593⟩,⟨⟨Z700,(R Z5308 u117 117),Z700,Z700⟩,⟨Z1749,Z6284,Z1749,Z1749⟩,⟨(R Z2664 u116 116),(R (R Z7434 u88 88) u92 92),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨Z182,Z4564,Z182,Z182⟩,⟨(R u84 Z999 84),(R (R Z5585 u120 120) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),(R (R Z6682 u104 104) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),(R Z4823 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5794,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u108 108),(R Z6972 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3443⟩,⟨⟨Z555,(R Z5028 u127 127),Z555,Z555⟩,⟨Z1498,Z6056,Z1498,Z1498⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7186 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3661⟩,⟨⟨Z759,(R Z5381 u127 127),Z759,Z759⟩,⟨(R Z1787 u36 36),Z6424,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2816 126),(R (R Z7512 u88 88) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4048 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z783 u32 32),(R Z5396 u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1792,Z6440,Z1792,Z1792⟩,⟨Z2827,(R Z7522 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u84 Z187 84),(R Z4608 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R Z5665 u36 36),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2016 71),(R Z6692 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 Z3088 64)⟩,⟨⟨(R u1 Z389 1),(R Z4842 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5801 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R (R Z6990 u88 88) u116 116),Z2248,Z2248⟩,Z3455⟩,⟨⟨Z563,Z5045,Z563,Z563⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6082 u104 104),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u57 Z2512 57),Z7229,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4228,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z5429,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6508 u88 88),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u64 Z2896 64),(R Z7643 u92 92),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z270,Z4668,Z270,Z270⟩,⟨Z1076,(R (R Z5699 u36 36) u120 120),Z1076,Z1076⟩,⟨(R u57 Z2099 57),Z6770,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3207 126)⟩,⟨⟨Z456,(R Z4873 u120 120),Z456,Z456⟩,⟨(R Z1340 u92 92),(R (R Z5832 u117 117) u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2323,(R Z7049 u108 108),Z2323,Z2323⟩,Z3506⟩,⟨⟨Z605,Z5226,Z605,Z605⟩,⟨(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R Z6154 u108 108),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128)⟩,⟨Z2592,Z7266,Z2592,Z2592⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4311 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z5486,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1920 u117 117),(R (R Z6554 u92 92) u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),(R Z7738 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4728 u120 120) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1129,(R Z5748 u117 117),Z1129,Z1129⟩,⟨(R (R Z2161 u46 46) u58 58),Z6894,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3320⟩,⟨⟨Z491,(R (R Z4898 u117 117) u120 120),Z491,Z491⟩,⟨(R Z1389 u92 92),(R Z5860 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2390 126),(R Z7108 u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3568⟩,⟨⟨Z657,Z5290,Z657,Z657⟩,⟨(R u65 Z1703 65),Z6224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z7340,Z2651,Z2651⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),Z5549,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1972 u104 104),(R Z6648 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7814 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R Z4795 u117 117),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5778 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2226,Z6923,Z2226,Z2226⟩,Z3384⟩,⟨⟨(R Z544 u79 79),(R Z4965 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5988 u88 88),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u127 127),Z7146,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3611⟩,⟨⟨(R u7 Z707 7),Z5321,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z6348,Z1754,Z1754⟩,⟨Z2677,(R (R Z7449 u92 92) u108 108),Z2677,Z2677⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4084,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z797,(R Z5405 u120 120),Z797,Z797⟩,⟨Z1797,(R Z6456 u92 92),Z1797,Z1797⟩,⟨Z2848,(R (R Z7562 u108 108) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4624,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5673 u36 36),Z1038,Z1038⟩,⟨(R u71 Z2022 71),(R Z6704 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u65 Z418 65),(R Z4855 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5808 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,(R Z6994 u92 92),Z2255,Z2255⟩,Z3471⟩,⟨⟨Z574,(R (R Z5051 u117 117) u120 120),Z574,Z574⟩,⟨(R u126 Z1546 126),Z6104,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z7237,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R Z5451 u36 36) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z6516 u88 88) u104 104),Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7651 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,Z4704,Z289,Z289⟩,⟨Z1088,(R (R (R Z5704 u36 36) u117 117) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R (R Z6846 u92 92) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 Z3217 64)⟩,⟨⟨Z473,(R Z4880 u120 120),Z473,Z473⟩,⟨Z1349,(R Z5837 u127 127),Z1349,Z1349⟩,⟨Z2336,(R Z7064 u108 108),Z2336,Z2336⟩,Z3524⟩,⟨⟨Z624,(R Z5234 u127 127),Z624,Z624⟩,⟨(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),Z6166,(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128)⟩,⟨(R Z2610 u116 116),(R Z7292 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4336,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R Z5496 u120 120),Z897,Z897⟩,⟨Z1924,(R Z6566 u92 92),Z1924,Z1924⟩,⟨(R u121 Z2960 121),(R (R Z7743 u92 92) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4735,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5754,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u108 108),Z6898,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3326⟩,⟨⟨Z514,(R Z4903 u127 127),Z514,Z514⟩,⟨Z1397,(R Z5864 u117 117),Z1397,Z1397⟩,⟨Z2401,(R (R Z7124 u88 88) u108 108),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5301,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1734 u36 36),Z6244,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2657,(R Z7353 u92 92),Z2657,Z2657⟩,Z3818⟩⟩,⟨⟨⟨Z141,(R Z4506 u36 36),Z141,Z141⟩,⟨(R u84 Z947 84),(R Z5571 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1976 u104 104),Z6664,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3032 57),(R Z7842 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4803,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),(R Z5782 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2233,Z6937,Z2233,Z2233⟩,Z3390⟩,⟨⟨Z548,Z5015,Z548,Z548⟩,⟨Z1475,(R Z6022 u116 116),Z1475,Z1475⟩,⟨Z2459,(R Z7159 u108 108),Z2459,Z2459⟩,Z3633⟩,⟨⟨(R u7 Z716 7),(R Z5353 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z6380,Z1758,Z1758⟩,⟨Z2735,(R (R Z7484 u108 108) u116 116),Z2735,Z2735⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z801 96),Z5410,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1813,(R Z6480 u108 108),Z1813,Z1813⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7595 u92 92) u116 116),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4643,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R (R Z5690 u36 36) u120 120),Z1049,Z1049⟩,⟨(R Z2053 u36 36),Z6713,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z427 65),Z4861,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5815 u120 120) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2295,(R (R Z6999 u92 92) u116 116),Z2295,Z2295⟩,Z3488⟩,⟨⟨(R Z594 u108 108),Z5198,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1576 u32 32),(R Z6126 u88 88),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2556 u117 117),(R (R Z7244 u88 88) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3715⟩⟩,⟨⟨⟨Z35,Z4260,Z35,Z35⟩,⟨(R u65 Z854 65),Z5464,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R (R Z6526 u88 88) u116 116),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7688 u88 88) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z295,(R Z4715 u117 117),Z295,Z295⟩,⟨Z1107,(R Z5714 u120 120),Z1107,Z1107⟩,⟨(R u121 Z2123 121),Z6886,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z482,(R Z4886 u120 120),Z482,Z482⟩,⟨Z1365,Z5845,Z1365,Z1365⟩,⟨Z2346,Z7073,Z2346,Z2346⟩,Z3546⟩,⟨⟨(R Z646 u79 79),Z5268,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1672 1),Z6184,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2614,(R Z7303 u108 108),Z2614,Z2614⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4359 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z5501,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,(R Z6622 u116 116),Z1937,Z1937⟩,⟨(R u121 Z2964 121),(R (R Z7757 u92 92) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4749,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5768,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6905,Z2189,Z2189⟩,Z3353⟩,⟨⟨Z519,(R Z4933 u117 117),Z519,Z519⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5869 u117 117) u120 120),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2413,(R Z7130 u92 92),Z2413,Z2413⟩,Z3586⟩,⟨⟨Z689,Z5305,Z689,Z689⟩,⟨Z1743,Z6268,Z1743,Z1743⟩,⟨(R Z2661 u116 116),(R Z7366 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4547,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z958,(R (R Z5581 u117 117) u120 120),Z958,Z958⟩,⟨(R u7 Z1986 7),(R (R Z6674 u104 104) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3047 121),(R (R Z7851 u108 108) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4811,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5787 u120 120) u127 127),Z1235,Z1235⟩,⟨(R Z2237 u108 108),(R Z6954 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3427⟩,⟨⟨Z552,Z5022,Z552,Z552⟩,⟨Z1495,Z6036,Z1495,Z1495⟩,⟨Z2484,(R Z7169 u108 108),Z2484,Z2484⟩,Z3647⟩,⟨⟨(R u7 Z723 7),Z5376,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z6404,Z1762,Z1762⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7507 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z806 u79 79),(R (R Z5416 u120 120) u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1817,Z6492,Z1817,Z1817⟩,⟨Z2884,(R Z7629 u108 108),Z2884,Z2884⟩⟩,⟨⟨Z265,Z4652,Z265,Z265⟩,⟨(R Z1072 u117 117),(R (R Z5695 u36 36) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),Z6747,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3199 126)⟩,⟨⟨Z436,Z4866,Z436,Z436⟩,⟨Z1322,(R Z5822 u127 127),Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7030 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5207 u127 127),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u96 Z1581 96),Z6142,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7255 u92 92) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4303 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z5475,Z873,Z873⟩,⟨Z1898,(R Z6544 u92 92),Z1898,Z1898⟩,⟨(R u121 Z2952 121),(R (R Z7696 u88 88) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4723 u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1125 u88 88),(R Z5740 u120 120),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2136,(R Z6890 u88 88),Z2136,Z2136⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z487,Z4892,Z487,Z487⟩,⟨Z1385,(R (R Z5851 u120 120) u127 127),Z1385,Z1385⟩,⟨(R u126 Z2382 126),(R Z7085 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3551⟩,⟨⟨(R Z651 u79 79),Z5278,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1695 65),Z6208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z7329,Z2626,Z2626⟩,Z3797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4396,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R Z5506 u120 120),Z915,Z915⟩,⟨Z1956,(R Z6636 u104 104),Z1956,Z1956⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7764 u92 92) u108 108) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4775,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5773 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,(R Z6912 u104 104),Z2200,Z2200⟩,Z3372⟩,⟨⟨Z535,Z4950,Z535,Z535⟩,⟨Z1447,Z5956,Z1447,Z1447⟩,⟨Z2432,(R Z7134 u92 92),Z2432,Z2432⟩,Z3594⟩,⟨⟨Z701,(R (R Z5309 u117 117) u127 127),Z701,Z701⟩,⟨Z1750,(R Z6288 u116 116),Z1750,Z1750⟩,⟨Z2665,(R (R Z7439 u88 88) u104 104),Z2665,Z2665⟩,Z3837⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4583,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z5586 u127 127),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u7 Z1993 7),(R (R Z6684 u104 104) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z362 71),Z4824,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),(R Z5795 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,(R Z6978 u108 108),Z2241,Z2241⟩,Z3446⟩,⟨⟨Z556,Z5040,Z556,Z556⟩,⟨Z1499,(R Z6058 u88 88),Z1499,Z1499⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7200 u116 116),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3663⟩,⟨⟨Z771,Z5383,Z771,Z771⟩,⟨(R Z1788 u36 36),Z6428,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2818 126),(R Z7516 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4060,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z784 u32 32),Z5401,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1793,(R Z6444 u116 116),Z1793,Z1793⟩,⟨Z2830,(R (R Z7527 u92 92) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z189,Z4615,Z189,Z189⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R Z5669 u36 36) u120 120),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2018 71),(R (R Z6694 u108 108) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4846 u36 36) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5802,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,(R Z6991 u88 88),Z2249,Z2249⟩,Z3456⟩,⟨⟨Z565,(R Z5046 u127 127),Z565,Z565⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6084 u104 104),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u57 Z2518 57),(R Z7233 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z5430 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6510 u88 88),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2897,(R Z7646 u92 92),Z2897,Z2897⟩⟩,⟨⟨Z284,(R Z4672 u127 127),Z284,Z284⟩,⟨Z1077,(R Z5700 u36 36),Z1077,Z1077⟩,⟨(R u57 Z2100 57),(R Z6775 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3208 126)⟩,⟨⟨Z458,Z4874,Z458,Z458⟩,⟨Z1341,(R (R Z5834 u117 117) u127 127),Z1341,Z1341⟩,⟨Z2325,Z7056,Z2325,Z2325⟩,Z3517⟩,⟨⟨Z609,Z5227,Z609,Z609⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),Z6160,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2596,(R Z7267 u104 104),Z2596,Z2596⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4312 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),(R Z5491 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1921 u117 117),(R Z6560 u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z7739 u92 92) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4731 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1132 7),(R Z5750 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6895,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3321⟩,⟨⟨Z492,(R Z4899 u117 117),Z492,Z492⟩,⟨(R Z1390 u92 92),(R (R Z5861 u120 120) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2391 126),(R Z7114 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨Z663,Z5296,Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z6228 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z7341 u116 116),Z2652,Z2652⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4485 u36 36),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5550 u127 127),Z943,Z943⟩,⟨(R Z1973 u104 104),Z6652,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3029 57),(R Z7817 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4796 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,(R Z5779 u117 117),Z1198,Z1198⟩,⟨Z2228,(R Z6928 u108 108),Z2228,Z2228⟩,Z3385⟩,⟨⟨(R Z545 u79 79),(R Z4978 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6010 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7147 u104 104),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3613⟩,⟨⟨(R u7 Z710 7),(R Z5324 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z6356,Z1755,Z1755⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R Z7451 u92 92) u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4086,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z798 96),Z5406,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1799,Z6468,Z1799,Z1799⟩,⟨Z2850,Z7569,Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4633 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,(R (R Z5677 u36 36) u120 120),Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z6708,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4856 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,Z5809,Z1282,Z1282⟩,⟨Z2258,(R Z6995 u92 92),Z2258,Z2258⟩,Z3472⟩,⟨⟨Z577,(R Z5054 u120 120),Z577,Z577⟩,⟨Z1553,Z6108,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R (R Z7238 u88 88) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z5452 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R (R Z6518 u88 88) u108 108),Z1876,Z1876⟩,⟨(R u57 Z2945 57),Z7659,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R Z4707 u127 127),Z292,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5705 u36 36) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z6883 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3219 64)⟩,⟨⟨Z476,Z4881,Z476,Z476⟩,⟨Z1358,(R Z5840 u120 120),Z1358,Z1358⟩,⟨Z2342,Z7067,Z2342,Z2342⟩,Z3531⟩,⟨⟨Z625,(R Z5256 u36 36),Z625,Z625⟩,⟨Z1659,Z6168,Z1659,Z1659⟩,⟨Z2611,Z7295,Z2611,Z2611⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4340,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R Z5498 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,(R Z6568 u92 92),Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R (R Z7752 u92 92) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4741,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5758 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u108 108),(R Z6899 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3333⟩,⟨⟨Z515,Z4921,Z515,Z515⟩,⟨Z1398,(R Z5866 u120 120),Z1398,Z1398⟩,⟨Z2402,(R Z7127 u88 88),Z2402,Z2402⟩,Z3581⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5302 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1739,Z6248,Z1739,Z1739⟩,⟨Z2658,(R (R Z7358 u92 92) u108 108),Z2658,Z2658⟩,Z3821⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4510 u36 36) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R Z5577 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,(R Z6666 u116 116),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4804,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u32 32),(R (R Z5783 u117 117) u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2234,(R Z6949 u92 92),Z2234,Z2234⟩,Z3422⟩,⟨⟨Z549,(R Z5018 u120 120),Z549,Z549⟩,⟨Z1484,Z6028,Z1484,Z1484⟩,⟨Z2463,(R (R Z7163 u104 104) u108 108),Z2463,Z2463⟩,Z3642⟩,⟨⟨(R u7 Z719 7),(R Z5356 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,(R Z6386 u108 108),Z1759,Z1759⟩,⟨Z2738,(R Z7488 u116 116),Z2738,Z2738⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4111 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z802,(R Z5413 u117 117),Z802,Z802⟩,⟨Z1814,Z6484,Z1814,Z1814⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7596 u92 92),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5691 u36 36),Z1054,Z1054⟩,⟨(R Z2055 u36 36),Z6731,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z428 65),Z4862,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5816 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2308,(R Z7000 u92 92),Z2308,Z2308⟩,Z3489⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5203,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R Z1577 u32 32),(R Z6128 u88 88),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2560,(R Z7247 u88 88),Z2560,Z2560⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5470 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R (R Z6528 u88 88) u116 116),Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R (R (R Z7692 u88 88) u92 92) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R Z4716 u117 117),Z296,Z296⟩,⟨Z1108,Z5715,Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6887,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z484,Z4887,Z484,Z484⟩,⟨Z1378,(R Z5848 u117 117),Z1378,Z1378⟩,⟨Z2347,(R Z7077 u104 104),Z2347,Z2347⟩,Z3547⟩,⟨⟨(R Z647 u79 79),Z5270,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1689 65),Z6188,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z7310 u92 92),Z2619,Z2619⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R Z5502 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6628,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7761 u92 92) u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4750 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5769,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z6906 u88 88),Z2194,Z2194⟩,Z3355⟩,⟨⟨Z522,Z4935,Z522,Z522⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R (R Z5870 u117 117) u120 120) u127 127),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2417,(R Z7131 u92 92),Z2417,Z2417⟩,Z3589⟩,⟨⟨Z691,(R Z5306 u127 127),Z691,Z691⟩,⟨Z1744,Z6272,Z1744,Z1744⟩,⟨(R Z2662 u116 116),(R (R Z7393 u108 108) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4554,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z961,(R (R Z5583 u117 117) u127 127),Z961,Z961⟩,⟨(R u7 Z1987 7),(R (R Z6676 u104 104) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z343 7),(R Z4812 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z5788 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),(R Z6955 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3428⟩,⟨⟨Z553,(R Z5026 u120 120),Z553,Z553⟩,⟨Z1496,Z6040,Z1496,Z1496⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z7176,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R Z5379 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R Z6408 u88 88),Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7508 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4120 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z5417 u127 127),Z811,Z811⟩,⟨Z1848,(R (R Z6494 u88 88) u92 92),Z1848,Z1848⟩,⟨Z2885,(R (R Z7633 u88 88) u92 92),Z2885,Z2885⟩⟩,⟨⟨Z267,(R Z4660 u117 117),Z267,Z267⟩,⟨(R Z1073 u117 117),(R Z5696 u36 36),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2089 57),(R Z6754 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3204 126)⟩,⟨⟨Z440,(R Z4867 u127 127),Z440,Z440⟩,⟨(R Z1336 u92 92),(R Z5827 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7032 u108 108) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3501⟩,⟨⟨Z599,Z5216,Z599,Z599⟩,⟨(R u96 Z1584 96),Z6148,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7256 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4304 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z5476,Z882,Z882⟩,⟨Z1899,(R Z6548 u92 92),Z1899,Z1899⟩,⟨(R u121 Z2953 121),(R (R (R Z7723 u88 88) u104 104) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4724 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u88 88),Z5741,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2151,(R Z6891 u92 92),Z2151,Z2151⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z488,(R Z4893 u127 127),Z488,Z488⟩,⟨Z1386,(R Z5852 u127 127),Z1386,Z1386⟩,⟨(R u126 Z2384 126),(R Z7091 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3563⟩,⟨⟨Z652,(R Z5281 u117 117),Z652,Z652⟩,⟨(R u65 Z1698 65),Z6212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2631,(R Z7333 u92 92),Z2631,Z2631⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4412 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R Z5507 u120 120) u127 127),Z917,Z917⟩,⟨Z1957,(R Z6638 u108 108),Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R (R Z7765 u92 92) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4777,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5774,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2206,(R Z6913 u108 108),Z2206,Z2206⟩,Z3373⟩,⟨⟨(R Z540 u79 79),(R Z4951 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1458,Z5976,Z1458,Z1458⟩,⟨Z2438,(R (R Z7135 u92 92) u116 116),Z2438,Z2438⟩,Z3595⟩,⟨⟨Z702,(R Z5310 u120 120),Z702,Z702⟩,⟨Z1751,Z6292,Z1751,Z1751⟩,⟨Z2667,(R (R Z7442 u88 88) u116 116),Z2667,Z2667⟩,Z3840⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4584,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R Z5656 u36 36),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6686 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z365 71),(R Z4839 u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),Z5796,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,(R Z6980 u116 116),Z2243,Z2243⟩,Z3447⟩,⟨⟨Z560,(R Z5041 u127 127),Z560,Z560⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6060 u88 88),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7203,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3666⟩,⟨⟨(R Z779 u32 32),Z5388,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1789 u36 36),(R Z6432 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7517 u88 88) u104 104),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z795,(R Z5402 u127 127),Z795,Z795⟩,⟨Z1794,Z6448,Z1794,Z1794⟩,⟨Z2836,(R (R Z7529 u92 92) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5670 u36 36),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z6698 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u1 Z398 1),(R Z4847 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5804 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z6992 u92 92),Z2252,Z2252⟩,Z3458⟩,⟨⟨Z566,(R Z5048 u120 120),Z566,Z566⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6094 u116 116),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u57 Z2524 57),(R Z7234 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4240 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z5444 u36 36),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6512 u88 88),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u64 Z2898 64),(R (R Z7648 u92 92) u108 108),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z287,Z4687,Z287,Z287⟩,⟨Z1079,(R (R Z5701 u36 36) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R Z6791 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3209 126)⟩,⟨⟨Z459,(R Z4875 u127 127),Z459,Z459⟩,⟨Z1346,(R Z5835 u120 120),Z1346,Z1346⟩,⟨Z2332,(R Z7058 u92 92),Z2332,Z2332⟩,Z3519⟩,⟨⟨Z615,(R Z5231 u117 117),Z615,Z615⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z6162 u116 116),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R Z2607 u116 116),(R Z7278 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4316,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R Z5493 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1922 u117 117),(R (R Z6562 u92 92) u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2958 121),(R Z7740 u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4732 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z5751 u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z6896 u104 104),Z2171,Z2171⟩,Z3322⟩,⟨⟨Z493,(R Z4901 u120 120),Z493,Z493⟩,⟨(R Z1391 u92 92),(R Z5862 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2393 126),(R (R Z7118 u88 88) u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5297 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,Z6232,Z1712,Z1712⟩,⟨Z2655,Z7342,Z2655,Z2655⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4487 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),Z5557,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1974 u104 104),(R Z6654 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3030 57),(R Z7832 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4797,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5780 u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2230,Z6934,Z2230,Z2230⟩,Z3386⟩,⟨⟨Z546,(R Z5000 u36 36),Z546,Z546⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6012 u104 104),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z7154 u108 108),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3620⟩,⟨⟨(R u7 Z713 7),(R Z5326 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R Z6360 u88 88),Z1756,Z1756⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z7481 u104 104) u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4092,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,(R Z5407 u127 127),Z799,Z799⟩,⟨Z1805,Z6472,Z1805,Z1805⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7590 u92 92),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5678 u36 36),Z1044,Z1044⟩,⟨Z2044,(R Z6710 u116 116),Z2044,Z2044⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨(R u65 Z422 65),Z4857,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5810 u127 127),Z1288,Z1288⟩,⟨Z2261,(R (R Z6996 u92 92) u104 104),Z2261,Z2261⟩,Z3473⟩,⟨⟨Z583,(R (R Z5055 u120 120) u127 127),Z583,Z583⟩,⟨Z1566,Z6116,Z1566,Z1566⟩,⟨(R u121 Z2547 121),(R Z7242 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4249 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z5461 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R (R Z6520 u88 88) u108 108),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R (R Z7683 u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R (R Z4709 u117 117) u120 120),Z293,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5706 u36 36) u120 120) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6884,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3220 64)⟩,⟨⟨Z479,Z4883,Z479,Z479⟩,⟨Z1363,Z5841,Z1363,Z1363⟩,⟨Z2344,Z7070,Z2344,Z2344⟩,Z3534⟩,⟨⟨Z635,(R Z5264 u117 117),Z635,Z635⟩,⟨(R u1 Z1663 1),Z6172,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),(R Z7297 u92 92),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4344,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R Z5499 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,(R Z6610 u104 104),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z7753 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4745,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5759,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z6900,Z2187,Z2187⟩,Z3351⟩,⟨⟨Z517,Z4927,Z517,Z517⟩,⟨Z1404,(R (R Z5867 u120 120) u127 127),Z1404,Z1404⟩,⟨Z2404,(R Z7128 u92 92),Z2404,Z2404⟩,Z3583⟩,⟨⟨Z679,(R Z5303 u117 117),Z679,Z679⟩,⟨Z1740,(R Z6252 u88 88),Z1740,Z1740⟩,⟨Z2659,(R Z7359 u92 92),Z2659,Z2659⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4528,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z5578 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),(R Z6668 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R (R Z7845 u104 104) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4807,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5785 u117 117) u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2235,Z6951,Z2235,Z2235⟩,Z3424⟩,⟨⟨Z550,Z5019,Z550,Z550⟩,⟨Z1485,Z6030,Z1485,Z1485⟩,⟨Z2472,(R Z7166 u104 104),Z2472,Z2472⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R Z5361 u36 36),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R Z6394 u116 116),Z1760,Z1760⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7502 u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4112 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z803 96),(R (R Z5414 u117 117) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1815,(R Z6486 u116 116),Z1815,Z1815⟩,⟨(R (R Z2876 u120 120) u127 127),Z7602,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z247,(R Z4645 u127 127),Z247,Z247⟩,⟨Z1070,(R (R Z5692 u36 36) u127 127),Z1070,Z1070⟩,⟨(R Z2056 u36 36),(R Z6738 u92 92),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z430 65),Z4863,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5817,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2310,(R Z7005 u108 108),Z2310,Z2310⟩,Z3491⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5204 u117 117),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1578 u32 32),(R Z6130 u92 92),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2563,(R (R Z7252 u92 92) u104 104),Z2563,Z2563⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4278,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z5471,Z859,Z859⟩,⟨Z1895,(R Z6532 u88 88),Z1895,Z1895⟩,⟨(R u121 Z2950 121),(R (R (R Z7693 u88 88) u92 92) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z297,(R (R Z4720 u117 117) u127 127),Z297,Z297⟩,⟨(R Z1123 u88 88),Z5730,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u121 Z2128 121),Z6888,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z485,Z4889,Z485,Z485⟩,⟨Z1379,(R (R Z5849 u117 117) u127 127),Z1379,Z1379⟩,⟨(R u126 Z2377 126),Z7083,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3548⟩,⟨⟨(R Z649 u79 79),(R Z5274 u120 120),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1692 65),(R Z6192 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7316 u108 108),Z2620,Z2620⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4368 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R (R Z5503 u117 117) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6632,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7762 u92 92) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4768,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5771 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6909,Z2196,Z2196⟩,Z3357⟩,⟨⟨Z523,Z4946,Z523,Z523⟩,⟨(R (R Z1419 u20 20) u32 32),(R (R Z5871 u117 117) u127 127),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2428,(R (R Z7132 u92 92) u104 104),Z2428,Z2428⟩,Z3591⟩,⟨⟨Z699,(R (R Z5307 u117 117) u120 120),Z699,Z699⟩,⟨Z1746,(R Z6276 u104 104),Z1746,Z1746⟩,⟨(R Z2663 u116 116),(R Z7401 u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4560,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z969,(R Z5584 u120 120),Z969,Z969⟩,⟨(R u7 Z1990 7),(R Z6680 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z344 7),Z4818,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5790,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2239 u108 108),(R Z6957 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3430⟩,⟨⟨Z554,Z5027,Z554,Z554⟩,⟨Z1497,Z6048,Z1497,Z1497⟩,⟨(R (R Z2503 u108 108) u128 128),Z7185,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3651⟩,⟨⟨Z758,Z5380,Z758,Z758⟩,⟨Z1764,(R Z6412 u92 92),Z1764,Z1764⟩,⟨(R u126 Z2815 126),(R Z7510 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4004 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4196,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z5426,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z6496 u88 88) u92 92),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u64 Z2887 64),(R (R Z7639 u88 88) u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z268,(R Z4663 u120 120),Z268,Z268⟩,⟨(R Z1074 u117 117),(R (R Z5697 u36 36) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2095 57),(R Z6760 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3205 126)⟩,⟨⟨Z452,Z4869,Z452,Z452⟩,⟨(R Z1337 u92 92),(R Z5828 u117 117),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7036 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3503⟩,⟨⟨Z602,(R Z5219 u120 120),Z602,Z602⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6150 u104 104),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7262,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4307,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z884,Z5479,Z884,Z884⟩,⟨Z1908,(R (R Z6550 u92 92) u104 104),Z1908,Z1908⟩,⟨(R u121 Z2954 121),(R (R (R Z7728 u88 88) u108 108) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4725 u120 120) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R Z5744 u120 120),Z1127,Z1127⟩,⟨(R (R Z2157 u46 46) u58 58),Z6892,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3318⟩,⟨⟨Z489,(R Z4895 u120 120),Z489,Z489⟩,⟨Z1387,Z5855,Z1387,Z1387⟩,⟨(R u126 Z2386 126),(R Z7097 u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3564⟩,⟨⟨Z653,Z5283,Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z6216 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7334,Z2632,Z2632⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z5508 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1968,(R Z6640 u108 108),Z1968,Z1968⟩,⟨(R u57 Z3020 57),(R Z7767 u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4782,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5776 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6920,Z2207,Z2207⟩,Z3380⟩,⟨⟨(R Z541 u79 79),Z4957,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1461,Z5984,Z1461,Z1461⟩,⟨(R Z2449 u79 79),(R Z7136 u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3596⟩,⟨⟨Z703,(R (R Z5311 u120 120) u127 127),Z703,Z703⟩,⟨Z1752,(R Z6334 u108 108),Z1752,Z1752⟩,⟨Z2668,(R Z7443 u88 88),Z2668,Z2668⟩,Z3841⟩⟩,⟨⟨⟨Z185,(R Z4588 u127 127),Z185,Z185⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5660 u36 36) u120 120),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6688 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z4840 u36 36),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u121 Z1270 121),(R Z5799 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R (R Z6982 u88 88) u92 92),Z2245,Z2245⟩,Z3451⟩,⟨⟨Z561,Z5042,Z561,Z561⟩,⟨(R u126 Z1533 126),(R Z6064 u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2507,(R Z7204 u88 88),Z2507,Z2507⟩,Z3670⟩,⟨⟨(R Z781 u32 32),(R Z5389 u127 127),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1790 u36 36),(R Z6434 u108 108),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2825,(R (R Z7518 u88 88) u108 108),Z2825,Z2825⟩,Z4024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25352 ok25352)
